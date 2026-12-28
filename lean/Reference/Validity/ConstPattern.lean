import Reference.Validity.ConstDispatch
import Reference.Validity.HeadUnification
import Reference.ConstHeadSites

/-! A resolved implementation head includes the receiver followed by the
trait arguments. Its ordinary projection and its const occurrences come
from the same tree. The two traversals have different observations: one
retains ordinary pattern variables, the other retains every const use. -/
namespace Reference.Validity.ConstPattern
open Proverb.GenericHead HeadInstance ConstDispatch

/-- A forest of kinded argument positions. A node's key identifies the
resolved constructor. Array types have an element and a const position.
Logical arguments are opaque at this stage. -/
-- spec: gen.impl.const gen.impl.coherence
inductive Slots where
  | nil
  | param (index : Nat) (rest : Slots)
  | node (key : String) (args rest : Slots)
  | count (use : Use) (rest : Slots)
  | logical (site : Nat) (rest : Slots)

-- spec: gen.impl.const gen.impl.coherence
def ordinary : Slots → List Pattern
  | .nil => []
  | .param i rest => .variable i :: ordinary rest
  | .node k args rest => .node k (ordinary args) :: ordinary rest
  | .count _ rest | .logical _ rest => ordinary rest

-- spec: gen.impl.const
def uses : Slots → List Use
  | .nil => []
  | .param _ rest | .logical _ rest => uses rest
  | .node _ args rest => uses args ++ uses rest
  | .count v rest => v :: uses rest

/-- Simultaneous derivation. A child and its following siblings share a
single ordered sequence of occurrences, even at different nesting depths. -/
-- spec: gen.impl.const gen.impl.coherence
inductive Projects : Slots → List Pattern → List Use → Prop where
  | nil : Projects .nil [] []
  | param : Projects tail ps xs → Projects (.param i tail) (.variable i :: ps) xs
  | node : Projects children qs ys → Projects tail ps xs →
      Projects (.node key children tail) (.node key qs :: ps) (ys ++ xs)
  | count : Projects tail ps xs → Projects (.count u tail) ps (u :: xs)
  | logical : Projects tail ps xs → Projects (.logical v tail) ps xs

-- spec: gen.impl.const gen.impl.coherence
theorem project (s : Slots) : Projects s (ordinary s) (uses s) := by
  induction s with
  | nil => exact .nil
  | param _ _ ih => exact .param ih
  | node _ _ _ inside after => exact .node inside after
  | count _ _ ih => exact .count ih
  | logical _ _ ih => exact .logical ih

-- spec: gen.impl.const gen.impl.coherence
theorem projection (s : Slots) (ps : List Pattern) (xs : List Use) :
    Projects s ps xs ↔ ordinary s = ps ∧ uses s = xs := by
  constructor
  · intro derivation
    induction derivation <;> simp_all [ordinary, uses]
  · rintro ⟨rfl, rfl⟩
    exact project s

/-- The output is the ordinary pattern together with the binder identities
in traversal order. The latter will instantiate the chosen declaration. -/
-- spec: gen.impl.const gen.impl.coherence
def Valid (f : SFile) (owner : Nat) (s : Slots) (out : List Pattern × List Nat) : Prop :=
  ∃ xs, Projects s out.1 xs ∧ Admits f owner xs out.2

-- spec: gen.impl.const gen.impl.coherence
def admit (f : SFile) (owner : Nat) (s : Slots) : Except Unit (List Pattern × List Nat) :=
  (check f owner (uses s)).map fun ids => (ordinary s, ids)

-- spec: gen.impl.const gen.impl.coherence
theorem admit_iff (f : SFile) (owner : Nat) (s : Slots) (out : List Pattern × List Nat) :
    admit f owner s = .ok out ↔ Valid f owner s out := by
  rcases out with ⟨ps,ids⟩
  simp only [Valid, projection, and_assoc, exists_and_left, exists_eq_left', ← check_iff]
  cases hit : check f owner (uses s) <;> simp [admit, hit, Except.map]

-- spec: gen.impl.const gen.impl.coherence
def stage (f : SFile) (owner : Nat) : Stage Slots (List Pattern × List Nat) Unit :=
  Stage.ofDecision (admit f owner) (Valid f owner) (admit_iff f owner)

/-- The earlier freshness steps apply to the distinct-parameter fragment.
The general admission decision preserves repeated identities. -/
-- spec: gen.impl.const
theorem scheduled (f : SFile) (owner : Nat) (s : Slots) (ps : List Pattern) (ids : List Nat) :
    admit f owner s = .ok (ps, ids) ∧ ids.Nodup ↔ ordinary s = ps ∧
      references (binders f owner) (uses s) = some ids ∧
      Steps (Fires ConstHeadSites.applySite)
        (.ok (.pending [] (ids.map ConstHead.Argument.parameter))) (.ok (.done ids.reverse)) := by
  simp only [admit_iff, Valid, projection, ConstHeadSites.accepts_iff, references_iff, owns,
    ConstHead.parameters, Admits, and_assoc, exists_and_left, exists_eq_left']
  simp

/-- Each const or logical occurrence can be replaced independently. This
relation preserves constructor identity, ordinary variables and slot kinds. -/
-- spec: gen.impl.const gen.impl.coherence
inductive Varies : Slots → Slots → Prop where
  | nil : Varies .nil .nil
  | param : Varies a b → Varies (.param i a) (.param i b)
  | node : Varies x y → Varies a b → Varies (.node k x a) (.node k y b)
  | count : Varies a b → Varies (.count u a) (.count v b)
  | logical : Varies a b → Varies (.logical u a) (.logical v b)

-- spec: gen.impl.const gen.impl.coherence
theorem erases {a b : Slots} (change : Varies a b) : ordinary a = ordinary b := by
  induction change <;> simp_all [ordinary]

/-- Even before admission, overlap of two resolved heads uses precisely
the ordinary projections. A rejected head still fails its own gate. -/
-- spec: gen.impl.const gen.impl.coherence
theorem overlap_iff (a b : Slots) :
    overlap (ordinary a) (ordinary b) = true ↔
      ∃ ps qs xs ys, Projects a ps xs ∧ Projects b qs ys ∧ Common ps qs := by
  simp only [HeadUnification.overlap_iff, projection]
  exact ⟨fun common => ⟨_, _, _, _, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, common⟩,
    fun ⟨_, _, _, _, ⟨h,_⟩, ⟨k,_⟩, common⟩ => h.symm ▸ k.symm ▸ common⟩

-- spec: gen.impl.const gen.impl.coherence
theorem overlap_invariant {a b c d : Slots} (left : Varies a b) (right : Varies c d) :
    overlap (ordinary a) (ordinary c) = overlap (ordinary b) (ordinary d) := by
  rw [erases left, erases right]

/-- Each row retains its original declaration identity, including distinct
implementations that project to the same pattern. The caller supplies the
rows for one trait or member name, with any visibility checks already made. -/
-- spec: gen.impl.const
def candidates {D : Type} (head : D → Slots) (ds : List D) (query : Slots) : List D :=
  ds.filter fun d => overlap (ordinary (head d)) (ordinary query)

-- spec: gen.impl.const
theorem unchanged {D : Type} (head : D → Slots) (ds : List D) {q q' : Slots} (change : Varies q q') :
    candidates head ds q = candidates head ds q' := by
  simp only [candidates, erases change]

/-- At a ground use the structural match plus the later equality check
are equivalent to simultaneous ordinary and const substitutions. -/
-- spec: gen.impl.const gen.impl.coherence
theorem match_iff (f : SFile) (owner : Nat) (s q : Slots) (ps : List Pattern) (ids : List Nat)
    (accepted : admit f owner s = .ok (ps, ids)) (target : List Tree)
    (ground : ∀ env, instances env (ordinary q) = target)
    {V : Nat → Type} (args : Values V ids) :
    (overlap (ordinary s) (ordinary q) = true ∧ ∃ env, Matches env args) ↔
      ∃ subst env, instances subst ps = target ∧ Matches env args := by
  obtain ⟨xs, proj, _⟩ := (admit_iff f owner s _).mp accepted
  have shape : ordinary s = ps := ((projection ..).mp proj).1
  rw [shape, HeadUnification.overlap_iff]
  constructor
  · rintro ⟨⟨l, r, same⟩, env, good⟩
    exact ⟨l, env, same.trans (ground r), good⟩
  · rintro ⟨l, env, same, good⟩
    exact ⟨⟨l, fun _ => .node "" [], same.trans (ground _).symm⟩, env, good⟩


/-- All declaration occurrences for one trait in the chosen build graph.
The file and owner give each occurrence its own binder scope. -/
-- spec: gen.impl.const gen.impl.coherence
structure Declaration where
  file : SFile
  owner : Nat
  written : Slots
  head : Slots

/-- The first check guards even an argument dropped by an alias. Only the
expanded head supplies patterns and binders at use sites. -/
-- spec: gen.impl.const
def Admissible (d : Declaration) (row : List Pattern × List Nat) : Prop :=
  (∃ out, Valid d.file d.owner d.written out) ∧ Valid d.file d.owner d.head row

-- spec: gen.impl.const
def prepare (d : Declaration) : Except Unit (List Pattern × List Nat) :=
  match admit d.file d.owner d.written with
  | .error _ => .error ()
  | .ok _ => admit d.file d.owner d.head

-- spec: gen.impl.const
theorem prepare_iff (d : Declaration) (row : List Pattern × List Nat) :
    prepare d = .ok row ↔ Admissible d row := by
  simp only [Admissible, ← admit_iff]
  cases h : admit d.file d.owner d.written <;> simp [prepare, h]

-- spec: gen.impl.const
def preparationStage : Stage Declaration (List Pattern × List Nat) Unit :=
  Stage.ofDecision prepare Admissible prepare_iff

-- spec: gen.impl.const gen.impl.coherence
def Separate (a b : Declaration) : Prop := ¬ Common (ordinary a.head) (ordinary b.head)

-- spec: gen.impl.const gen.impl.coherence
def clear (d : Declaration) (ds : List Declaration) : Bool :=
  !ds.any fun e => overlap (ordinary d.head) (ordinary e.head)

-- spec: gen.impl.const gen.impl.coherence
theorem clear_iff (d : Declaration) (ds : List Declaration) :
    clear d ds = true ↔ ∀ e ∈ ds, Separate d e := by
  simp [clear, Separate, ← HeadUnification.overlap_iff]

/-- A registry retains each declaration's ordinary pattern and binder order,
and no two declarations admit the same ordinary instance. -/
-- spec: gen.impl.const gen.impl.coherence
inductive Registered : List Declaration → List (List Pattern × List Nat) → Prop where
  | nil : Registered [] []
  | cons : Admissible d row → (∀ e ∈ ds, Separate d e) →
      Registered ds rows → Registered (d :: ds) (row :: rows)

-- spec: gen.impl.const gen.impl.coherence
def register : List Declaration → Except Unit (List (List Pattern × List Nat))
  | [] => .ok []
  | d :: ds =>
    match prepare d with
    | .error e => .error e
    | .ok row => if clear d ds then (register ds).map (row :: ·) else .error ()

-- spec: gen.impl.const gen.impl.coherence
theorem register_iff (ds : List Declaration) (rows : List (List Pattern × List Nat)) :
    register ds = .ok rows ↔ Registered ds rows := by
  induction ds generalizing rows with
  | nil =>
    constructor
    · intro h; cases h; exact .nil
    · intro h; cases h; rfl
  | cons d ds ih =>
    constructor
    · intro h
      cases first : prepare d with
      | error => simp [register, first] at h
      | ok row =>
        cases apart : clear d ds with
        | false => simp [register, first, apart] at h
        | true =>
          cases tail : register ds with
          | error => simp [register, first, apart, tail, Except.map] at h
          | ok rs =>
            simp [register, first, apart, tail, Except.map] at h
            subst rows
            exact .cons ((prepare_iff ..).mp first) ((clear_iff ..).mp apart) ((ih _).mp tail)
    · intro h
      cases h with
      | cons valid apart rest =>
        simp [register, (prepare_iff ..).mpr valid, (clear_iff ..).mpr apart, (ih _).mpr rest, Except.map]

-- spec: gen.impl.const gen.impl.coherence
def registryStage : Stage (List Declaration) (List (List Pattern × List Nat)) Unit :=
  Stage.ofDecision register Registered register_iff

/-- A ground use cannot match two declaration occurrences, even if the
registry contains identical rows at different source locations. -/
-- spec: gen.impl.const gen.impl.coherence
theorem at_most_one (ds : List Declaration) (rows : List (List Pattern × List Nat))
    (accepted : register ds = .ok rows) (q : Slots) (target : List Tree)
    (ground : ∀ env, instances env (ordinary q) = target) :
    (candidates Declaration.head ds q).length ≤ 1 := by
  have apart : ds.Pairwise Separate := by
    have valid := (register_iff ..).mp accepted
    clear accepted
    induction valid with
    | nil => exact .nil
    | cons _ disjoint _ ih => exact .cons disjoint ih
  have hits := apart.filter (fun d => overlap (ordinary d.head) (ordinary q))
  have matched (d : Declaration) (h : d ∈ candidates Declaration.head ds q) :
      ∃ σ, instances σ (ordinary d.head) = target := by
    obtain ⟨l, r, eq⟩ := (HeadUnification.overlap_iff ..).mp (List.mem_filter.mp h).2
    exact ⟨l, eq.trans (ground r)⟩
  change List.Pairwise Separate (candidates Declaration.head ds q) at hits
  generalize candidates Declaration.head ds q = found at hits matched ⊢
  match found with
  | [] | [_] => simp
  | a :: b :: rest =>
    obtain ⟨l, hl⟩ := matched a (by simp)
    obtain ⟨r, hr⟩ := matched b (by simp)
    exact ((List.pairwise_cons.mp hits).1 b (by simp) ⟨l,r,hl.trans hr.symm⟩).elim

/-- The three implementation heads in chapter 138. The fourth example
is the function case of ConstDispatch.ordinary_function. -/
-- spec: gen.impl.const
def array (element : String) (size : Use) : Slots :=
  .node "array" (.node element .nil (.count size .nil)) .nil

-- spec: gen.impl.const
theorem examples (f : SFile) (owner n site : Nat) (decl : Declares f owner n) :
    admit f owner (array "u8" (.parameter n)) =
      .ok ([.node "array" [.node "u8" []]], [n]) ∧
    admit f owner (array "u16" (.other site)) = .error () ∧
    admit f owner (.node "Tag" (.count (.other site) .nil) .nil) = .error () := by
  simp [admit, check, array, ordinary, uses, references, owns, decl, Except.map]

/-- At every length, including zero, the two declarations in
impl-every-value.accept.json give exactly the u8 member for a u8 array. -/
-- spec: gen.impl.const
theorem array_query (n m value : Nat) :
    candidates id [array "u8" (.parameter n), array "u16" (.parameter m)]
      (array "u8" (.other value)) = [array "u8" (.parameter n)] := by
  have same : Common [.node "array" [.node "u8" []]] [.node "array" [.node "u8" []]] :=
    ⟨fun _ => .node "" [], fun _ => .node "" [], rfl⟩
  have apart : ¬ Common [.node "array" [.node "u16" []]] [.node "array" [.node "u8" []]] := by
    rintro ⟨_, _, eq⟩
    simp [instances, instanceOf] at eq
  simp [candidates, array, ordinary, List.filter_cons, HeadUnification.overlap_iff, same, apart]

end Reference.Validity.ConstPattern
