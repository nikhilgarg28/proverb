import Reference.Validity.CountSource

/-! Written const slots after resolution, before evaluation. A parameter
carries its declaration token in the current file; all other forms (including associated
constants and closed expressions) retain their source site. Slots are supplied in occurrence order
across both the receiver and the trait arguments. -/
namespace Reference.Validity.ConstDispatch
open Reference.Types

-- spec: gen.impl.const
inductive Use where
  | parameter (decl : Nat)
  | other (site : Nat)

/-- Direct const binders of the item being checked. -/
-- spec: gen.impl.const
def Declares (f : SFile) (owner decl : Nat) : Prop :=
  ∃ g, f.child owner "Generics" = some g ∧ ∃ p ∈ (f.nodes g).toList,
    f.kind p = "ConstParam" ∧ f.child p "Ident" = some decl

-- spec: gen.impl.const
def binders (f : SFile) (owner : Nat) : List Nat :=
  match f.child owner "Generics" with
  | none => []
  | some g => (f.nodes g).toList.filterMap fun p =>
    if f.kind p = "ConstParam" then f.child p "Ident" else none

-- spec: gen.impl.const
theorem owns (f : SFile) (owner d : Nat) : d ∈ binders f owner ↔ Declares f owner d := by
  cases h : f.child owner "Generics" with
  | none => simp [binders, Declares, h]
  | some g =>
    simp only [binders, Declares, h, Option.some.injEq, exists_eq_left', List.mem_filterMap]
    apply exists_congr
    intro p
    by_cases kind : f.kind p = "ConstParam" <;> simp [kind]

-- spec: gen.impl.const
def references (owned : List Nat) : List Use → Option (List Nat)
  | [] => some []
  | .parameter d :: rest =>
    if d ∈ owned then (references owned rest).map (d :: ·) else none
  | .other _ :: _ => none

-- spec: gen.impl.const
theorem references_iff (owned : List Nat) (xs : List Use) (ids : List Nat) :
    references owned xs = some ids ↔
      xs = ids.map Use.parameter ∧ ∀ d ∈ ids, d ∈ owned := by
  induction xs generalizing ids with
  | nil => cases ids <;> simp [references]
  | cons x xs ih =>
    cases x with
    | other _ => cases ids <;> simp [references]
    | parameter d =>
      cases ids with
      | nil => by_cases h : d ∈ owned <;> simp [references, h, Option.map_eq_some_iff]
      | cons k ks =>
        by_cases h : d ∈ owned <;>
          simp [references, h, Option.map_eq_some_iff, ih, List.cons.injEq] <;> grind

-- spec: gen.impl.const
def Admits (f : SFile) (owner : Nat) (xs : List Use) (ids : List Nat) : Prop :=
  xs = ids.map Use.parameter ∧ ∀ d ∈ ids, Declares f owner d

-- spec: gen.impl.const
def check (f : SFile) (owner : Nat) (xs : List Use) : Except Unit (List Nat) :=
  match references (binders f owner) xs with
  | none => .error ()
  | some ids => .ok ids

-- spec: gen.impl.const
theorem check_iff (f : SFile) (owner : Nat) (xs : List Use) (ids : List Nat) :
    check f owner xs = .ok ids ↔ Admits f owner xs ids := by
  have hit := references_iff (binders f owner) xs ids
  simp only [owns] at hit
  unfold Admits check
  rw [← hit]
  cases references (binders f owner) xs <;> simp

-- spec: gen.impl.const
def stage (f : SFile) (owner : Nat) : Stage (List Use) (List Nat) Unit :=
  Stage.ofDecision (check f owner) (Admits f owner) (check_iff f owner)

/-- On distinct heads, the previous freshness check produces the same history. -/
-- spec: gen.impl.const
theorem freshness (f : SFile) (owner : Nat) (xs : List Use) (ids : List Nat) :
    Admits f owner xs ids ∧ ids.Nodup ↔ xs = ids.map Use.parameter ∧ (∀ d ∈ ids, Declares f owner d) ∧
      ConstHead.Valid [] (ids.map ConstHead.Argument.parameter) ids.reverse := by
  simp [Admits, ConstHead.parameters, and_assoc]

/-- Preserve whether a written occurrence names a bare generic declaration.
A qualified constant path cannot become a parameter by evaluating its value. -/
-- spec: gen.impl.const
def occurrence (tf : TFile) (node : Nat) : Use :=
  match countName tf node with
  | some d => .parameter d
  | none => .other node

-- spec: gen.impl.const
theorem occurrence_iff (tf : TFile) (node d : Nat) :
    occurrence tf node = .parameter d ↔ CountSource.Names tf node d := by
  rw [← CountSource.name]
  cases h : countName tf node <;> simp [occurrence, h]

-- spec: gen.impl.const
def Names (tf : TFile) : List Nat → List Nat → Prop
  | [], [] => True
  | n :: ns, d :: ds => CountSource.Names tf n d ∧ Names tf ns ds
  | _, _ => False

-- spec: gen.impl.const
theorem names_in_order (tf : TFile) (nodes ids : List Nat) :
    nodes.map (occurrence tf) = ids.map Use.parameter ↔ Names tf nodes ids := by
  induction nodes generalizing ids with
  | nil => cases ids <;> simp [Names]
  | cons n ns ih => cases ids <;> simp [Names, occurrence_iff, ih]

/-- For an implementation the successful result contains the precise binder
sequence; every other declaration bypasses this particular gate. The caller
supplies the const sites of the head, excluding the body and where-clause. -/
-- spec: gen.impl.const
def sourceCheck (tf : TFile) (owner : Nat) (nodes : List Nat) : Except Unit (Option (List Nat)) :=
  if tf.src.kind owner = "ImplItem" then
    (check tf.src owner (nodes.map (occurrence tf))).map some
  else .ok none

-- spec: gen.impl.const
def SourceValid (tf : TFile) (owner : Nat) (nodes : List Nat) : Option (List Nat) → Prop
  | none => tf.src.kind owner ≠ "ImplItem"
  | some ids => tf.src.kind owner = "ImplItem" ∧ Names tf nodes ids ∧
    ∀ d ∈ ids, Declares tf.src owner d

-- spec: gen.impl.const
theorem source_iff (tf : TFile) (owner : Nat) (nodes : List Nat) (out : Option (List Nat)) :
    sourceCheck tf owner nodes = .ok out ↔ SourceValid tf owner nodes out := by
  by_cases impl : tf.src.kind owner = "ImplItem"
  · have exactNames (ids : List Nat) := check_iff tf.src owner (nodes.map (occurrence tf)) ids
    simp only [Admits, names_in_order] at exactNames
    cases out with
    | none => cases h : check tf.src owner (nodes.map (occurrence tf)) <;> simp [sourceCheck, SourceValid, impl, h, Except.map]
    | some ids =>
      rw [show SourceValid tf owner nodes (some ids) ↔ check tf.src owner (nodes.map (occurrence tf)) = .ok ids
            by simpa [SourceValid, impl] using (exactNames ids).symm]
      cases h : check tf.src owner (nodes.map (occurrence tf)) <;> simp [sourceCheck, impl, h, Except.map]
  · cases out <;> simp [sourceCheck, SourceValid, impl]

-- spec: gen.impl.const
def sourceStage (tf : TFile) (owner : Nat) : Stage (List Nat) (Option (List Nat)) Unit :=
  Stage.ofDecision (sourceCheck tf owner) (SourceValid tf owner) (source_iff tf owner)

-- spec: gen.impl.const
theorem ordinary_function (tf : TFile) (owner : Nat) (nodes : List Nat)
    (ordinary : tf.src.kind owner = "FnItem") : sourceCheck tf owner nodes = .ok none := by
  simp [sourceCheck, ordinary]

/-- Every declared const slot consumes one written argument. Other generic
slots also consume an argument but contribute no const occurrence here. -/
-- spec: gen.impl.const
def NominalSlots : List Generic → List Nat → List Nat → Prop
  | [], [], sites => [] = sites
  | g :: gs, n :: ns, sites =>
    if g.kind == .const then ∃ rest, n :: rest = sites ∧ NominalSlots gs ns rest
    else NominalSlots gs ns sites
  | _, _, _ => False

-- spec: gen.impl.const
private theorem zip_slots (gs : List Generic) (ns sites : List Nat) (arity : gs.length = ns.length) :
    ((gs.zip ns).filterMap fun (g, pos) => if g.kind == .const then some pos else none) = sites ↔
      NominalSlots gs ns sites := by
  induction gs generalizing ns sites with
  | nil => cases ns <;> simp_all [NominalSlots]
  | cons g gs ih =>
    cases ns with
    | nil => simp at arity
    | cons n ns =>
      have same : gs.length = ns.length := by simpa using arity
      by_cases k : g.kind = .const
      · cases sites <;> simp [List.zip_cons_cons, NominalSlots, k, ih _ _ same, and_assoc]
      · simp [List.zip_cons_cons, NominalSlots, k, ih _ _ same]

/-- A resolved nominal path with explicit generic arguments, without a
separate value-index suffix. Its positions and their multiplicity are
determined by the nominal declaration at the same indices. -/
-- spec: gen.impl.const
theorem nominal_slots (w : World) (fi node : Nat) (key : String) (a : Adt) (sites : List Nat)
    (path : w.files[fi]!.src.kind node = "PathType")
    (resolved : (segments w.files[fi]!.src node).1.back?.bind (w.files[fi]!.names[·]?) = some (.item key))
    (plain : w.files[fi]!.src.child node "ValueArgs" = none) (decl : w.adts[key]? = some a)
    (args : Array Nat) (written : (argNodes w.files[fi]!.src (segments w.files[fi]!.src node).2) = args)
    (arity : a.generics.size = args.size) :
    writtenCounts w fi node = sites ↔ NominalSlots a.generics.toList args.toList sites := by
  simpa [writtenCounts, path, resolved, plain, decl, written] using
    zip_slots a.generics.toList args.toList sites (by simpa using arity)

/-- Any non-parameter occurring in the supplied list rejects the declaration.
The proof also applies to qualified associated constants with any value. -/
-- spec: gen.impl.const
theorem nonparameter (tf : TFile) (owner node : Nat) (nodes : List Nat)
    (impl : tf.src.kind owner = "ImplItem") (member : node ∈ nodes)
    (other : ∀ d, ¬ CountSource.Names tf node d) : sourceCheck tf owner nodes = .error () := by
  cases outcome : sourceCheck tf owner nodes with
  | error e => cases e; rfl
  | ok out =>
    have accepted := (source_iff tf owner nodes out).mp outcome
    cases out with
    | none => exact (accepted impl).elim
    | some ids =>
      have same := (names_in_order tf nodes ids).mpr accepted.2.1
      have found := List.mem_map_of_mem (f := occurrence tf) member
      rw [same] at found
      obtain ⟨d, _, hit⟩ := List.mem_map.mp found
      exact (other d ((occurrence_iff tf node d).mp hit.symm)).elim

/-- A path such as `C::BLOCK` or `Self::HALF` has at least two segments.
Its value and the const parameters in its receiver cannot change the verdict. -/
-- spec: gen.impl.const
theorem qualified (tf : TFile) (owner node : Nat) (nodes : List Nat)
    (impl : tf.src.kind owner = "ImplItem") (member : node ∈ nodes)
    (path : 2 ≤ (segments tf.src (soleExpr tf.src node)).1.size) :
    sourceCheck tf owner nodes = .error () := by
  apply nonparameter tf owner node nodes impl member
  rintro d ⟨root, form, _, tok, one, _⟩
  rw [(CountSource.unwrap tf.src node root).mpr form] at path
  have singleton := congrArg List.length one
  simp at singleton
  omega

/-- Every slot from such a nominal path in a receiver or ordinary trait
argument reaches the scoped source decision, at arbitrary nesting depth. -/
-- spec: gen.impl.const
theorem nested_site (w : World) (fi owner root node site : Nat)
    (part : (.type, root) ∈ (writtenConstSites w fi owner).flatMap Prod.snd)
    (inside : root ≤ node ∧ node < w.files[fi]!.src.elems[root]!.next)
    (atNode : site ∈ writtenCounts w fi node) :
    site ∈ headCountSites w fi owner := by
  apply List.mem_flatMap.mpr
  refine ⟨(.type, root), part, List.mem_flatMap.mpr ⟨node - root, List.mem_range.mpr (by omega), ?_⟩⟩
  simpa [show root + (node - root) = node by omega] using atNode

/-- One well-typed value per occurrence. Different binders can have different
value types. Repeated occurrences of one binder have the same value type. -/
-- spec: gen.impl.const
inductive Values (V : Nat → Type) : List Nat → Type where
  | nil : Values V []
  | cons {id ids} (value : V id) (rest : Values V ids) : Values V (id :: ids)

-- spec: gen.impl.const
def Matches {V : Nat → Type} (env : (i : Nat) → Option (V i)) :
    {ids : List Nat} → Values V ids → Prop
  | _, .nil => True
  | _, .cons (id := i) v vs => env i = some v ∧ Matches env vs

-- spec: gen.impl.const
theorem matches_congr {V : Nat → Type} {ids : List Nat} (vs : Values V ids)
    (a b : (i : Nat) → Option (V i)) (agree : ∀ i ∈ ids, a i = b i) :
    Matches a vs ↔ Matches b vs := by
  induction vs with
  | nil => rfl
  | @cons i ids v rest ih =>
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [agree i (by simp), ih (fun k h => agree k (List.mem_cons_of_mem _ h))]

/-- Realize any tuple of well-typed values, retaining all bindings outside the head. -/
-- spec: gen.impl.const
theorem instantiate {V : Nat → Type} {ids : List Nat} (vs : Values V ids) (fresh : ids.Nodup)
    (prior : (i : Nat) → Option (V i)) :
    ∃ env, Matches env vs ∧ ∀ i ∉ ids, env i = prior i := by
  induction vs with
  | nil => exact ⟨prior, trivial, fun _ _ => rfl⟩
  | @cons i ids v rest ih =>
    obtain ⟨unused, distinct⟩ := List.nodup_cons.mp fresh
    obtain ⟨tail, good, keeps⟩ := ih distinct
    let env (k : Nat) : Option (V k) := if h : i = k then h ▸ some v else tail k
    refine ⟨env, ⟨by simp [env], (matches_congr rest tail env ?_).mp good⟩, ?_⟩
    · intro k member
      have ne : i ≠ k := fun eq => unused (eq ▸ member)
      simp [env, ne]
    · intro k absent
      have ne : i ≠ k := fun eq => absent (by simp [eq])
      simpa [env, ne] using keeps _ (fun h => absent (List.mem_cons_of_mem _ h))

/-- A repeated binder imposes equality on the supplied values at application. -/
-- spec: gen.impl.const
theorem repeated {V : Nat → Type} (i : Nat) (a b : V i) :
    (∃ env, Matches env (Values.cons a (.cons b .nil))) ↔ a = b := by
  constructor
  · rintro ⟨_, ha, hb, _⟩
    exact Option.some.inj (ha.symm.trans hb)
  · rintro rfl
    exact ⟨fun k => if h : i = k then h ▸ some a else none, by simp [Matches]⟩

end Reference.Validity.ConstDispatch
