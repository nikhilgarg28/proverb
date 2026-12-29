import Reference.Validity.ProjectionBinding

/-! Declarative paths through supertraits. Reachability has no search order
or recursion budget. -/
namespace Reference.Validity.BoundReach
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

/-- Instantiate one supertrait declaration at the current receiver and
arguments, including the declaring trait's logical arguments. -/
-- spec: core.check.trait core.ty.assoc
def instantiate (recv : Ty) (from_ : Kernel.Bound) (tr : TraitDecl) (decl : Kernel.Bound) : Kernel.Bound :=
  let types := ("Self", recv) :: tr.params.zip from_.args
  let inst := decl.substAt types (paramRenaming types)
  {inst with indices := inst.indices.map (KTm.subst ((tr.indices.map (·.1)).zip from_.indices))}

-- spec: core.check.trait core.ty.assoc
inductive Path (P : Program) (recv : Ty) (root : Kernel.Bound) : Kernel.Bound → Prop where
  | start : Path P recv root root
  | parent : Path P recv root child → tr ∈ P.traits → tr.name = child.trait →
      sup ∈ tr.supers → Path P recv root (instantiate recv child tr sup)

-- spec: core.check.trait core.ty.assoc
theorem parent_path (P : Program) (recv : Ty) (root child : Kernel.Bound) (path : Path P recv root child)
    {sup : Kernel.Bound} (listed : sup ∈ P.superBounds recv child) : Path P recv root sup := by
  unfold Program.superBounds at listed
  cases found : P.traits.find? (·.name == child.trait) with
  | none => simp [found] at listed
  | some tr =>
    simp only [found, List.mem_map] at listed
    obtain ⟨decl, member, rfl⟩ := listed
    have named : (tr.name == child.trait) = true :=
      List.find?_some (p := fun (x : TraitDecl) => x.name == child.trait) found
    exact .parent path (List.mem_of_find?_eq_some found) (beq_iff_eq.mp named) member

/-- Both frontiers and the visited entries carry their paths through every
step, including a duplicate in the middle of a breadth-first layer. -/
-- spec: core.check.trait core.ty.assoc
theorem walk (P : Program) (recv : Ty) (root : Kernel.Bound) (fuel : Nat)
    (todo pending seen : List Kernel.Bound)
    (queued : ∀ b ∈ todo, Path P recv root b) (next : ∀ b ∈ pending, Path P recv root b)
    (visited : ∀ b ∈ seen, Path P recv root b) :
    ∀ b ∈ (walkBounds id (fun _ => false) (P.superBounds recv) fuel todo pending seen).1,
      Path P recv root b := by
  induction fuel generalizing todo pending seen with
  | zero => simpa only [walkBounds, List.mem_reverse] using visited
  | succ k ih =>
    induction todo generalizing pending seen with
    | nil =>
      rw [walkBounds]
      split
      · simpa only [List.mem_reverse] using visited
      · exact ih _ [] seen (fun b m => next b (List.mem_reverse.mp m)) (by simp) visited
    | cons child rest tail =>
      rw [walkBounds]
      simp only [id_eq, Bool.false_eq_true, ↓reduceIte]
      have head := queued child List.mem_cons_self
      have restOk (b) (m : b ∈ rest) := queued b (List.mem_cons_of_mem _ m)
      split
      · exact tail pending seen restOk next visited
      · apply tail _ _ restOk
        · intro b m
          rcases List.mem_reverseAux.mp m with parent | later
          · exact parent_path P recv root child head parent
          · exact next b later
        · intro b m
          rcases List.mem_cons.mp m with rfl | old
          · exact head
          · exact visited b old

-- spec: core.check.trait core.ty.assoc
theorem sound (P : Program) (recv : Ty) (root selected : Kernel.Bound)
    (mem : selected ∈ P.closureAt recv root) : Path P recv root selected :=
  walk P recv root (P.traits.length + 1) [root] [] []
    (fun b m => List.mem_singleton.mp m ▸ Path.start) (by simp) (by simp) selected mem

-- spec: core.check.trait core.ty.assoc
theorem retains (P : Program) (recv : Ty) (fuel : Nat) (todo pending seen : List Kernel.Bound)
    {b : Kernel.Bound} (mem : b ∈ seen) :
    b ∈ (walkBounds id (fun _ => false) (P.superBounds recv) fuel todo pending seen).1 := by
  induction fuel generalizing todo pending seen with
  | zero => simpa only [walkBounds, List.mem_reverse] using mem
  | succ k ih =>
    induction todo generalizing pending seen with
    | nil =>
      rw [walkBounds]
      split
      · simpa only [List.mem_reverse] using mem
      · exact ih _ _ seen mem
    | cons child rest tail =>
      rw [walkBounds]
      simp only [id_eq, Bool.false_eq_true, ↓reduceIte]
      split
      · exact tail _ _ mem
      · exact tail _ _ (List.mem_cons_of_mem _ mem)

-- spec: core.check.trait core.ty.assoc
theorem root_mem (P : Program) (recv : Ty) (root : Kernel.Bound) : root ∈ P.closureAt recv root := by
  rw [Program.closureAt, walkBounds]
  simp only [id_eq, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  exact retains P recv _ _ _ _ List.mem_cons_self

/-- Exact completeness criterion for an inherited-bound lookup. After
soundness and inclusion of the initial bound are proved, it suffices to
check one-step closure of the returned list. This criterion itself does
not assume that every acyclic hierarchy satisfies that check. -/
-- spec: core.check.trait core.ty.assoc
theorem complete_iff (P : Program) (recv : Ty) (root : Kernel.Bound) :
    (∀ b, Path P recv root b ↔ b ∈ P.closureAt recv root) ↔
    (∀ child ∈ P.closureAt recv root, ∀ tr ∈ P.traits, tr.name = child.trait →
      ∀ sup ∈ tr.supers, instantiate recv child tr sup ∈ P.closureAt recv root) := by
  constructor
  · intro all child visited tr declared named sup listed
    exact (all _).mp (.parent ((all child).mpr visited) declared named listed)
  · intro closed b
    refine ⟨fun h => ?_, sound P recv root b⟩
    induction h with
    | start => exact root_mem P recv root
    | parent _ mt named ms ih => exact closed _ ih _ mt named _ ms

/-- All immediate parents of visited entries have already been seen or
are waiting on one of the two frontiers. -/
-- spec: core.check.trait core.ty.assoc
def FrontierClosed (parents : Kernel.Bound → List Kernel.Bound)
    (seen todo pending : List Kernel.Bound) : Prop :=
  ∀ b ∈ seen, ∀ c ∈ parents b, c ∈ seen ∨ c ∈ todo ∨ c ∈ pending

/-- A rank decreasing on declared edges proves the search cannot exhaust
its depth with outstanding parents. The key assumption concerns only the
reachable domain: a skipped duplicate denotes an entry already visited. -/
-- spec: core.check.trait core.ty.assoc
theorem closes (parents : Kernel.Bound → List Kernel.Bound) (domain : Kernel.Bound → Prop)
    (rank : Kernel.Bound → Nat)
    (descend : ∀ b, domain b → ∀ c ∈ parents b, domain c ∧ rank c < rank b)
    (dedup : ∀ (b : Kernel.Bound) (bs : List Kernel.Bound), domain b → (∀ c ∈ bs, domain c) →
      bs.contains b = true → b ∈ bs)
    (fuel : Nat) (todo pending seen : List Kernel.Bound)
    (queued : ∀ b ∈ todo, domain b ∧ rank b < fuel)
    (next : ∀ b ∈ pending, domain b ∧ rank b + 1 < fuel)
    (visited : ∀ b ∈ seen, domain b) (inv : FrontierClosed parents seen todo pending) :
    let output := (walkBounds id (fun _ => false) parents fuel todo pending seen).1
    ∀ b ∈ output, ∀ c ∈ parents b, c ∈ output := by
  dsimp only
  induction fuel generalizing todo pending seen with
  | zero =>
    rw [walkBounds]
    simp only [List.mem_reverse]
    intro b m c h
    rcases inv b m c h with done_ | active | later
    · exact done_
    · exact (Nat.not_lt_zero _ (queued c active).2).elim
    · exact (Nat.not_lt_zero _ (next c later).2).elim
  | succ k ih =>
    induction todo generalizing pending seen with
    | nil =>
      rw [walkBounds]
      split
      · rename_i empty
        have nil_ : pending = [] := List.isEmpty_iff.mp empty
        simp only [List.mem_reverse]
        intro b m c h
        simpa [nil_] using inv b m c h
      · apply ih _ [] seen
        · intro b m
          have ⟨d, lt⟩ := next b (List.mem_reverse.mp m)
          exact ⟨d, by omega⟩
        · simp
        · exact visited
        · intro b m c h
          simpa using inv b m c h
    | cons b rest tail =>
      rw [walkBounds]
      simp only [id_eq, Bool.false_eq_true, ↓reduceIte]
      have atHead := queued b List.mem_cons_self
      have restOk (c) (m : c ∈ rest) := queued c (List.mem_cons_of_mem _ m)
      split
      · rename_i duplicate
        have already := dedup b seen atHead.1 visited duplicate
        apply tail pending seen restOk next visited
        intro old oldMem c h
        rcases inv old oldMem c h with done_ | active | later
        · exact Or.inl done_
        · rcases List.mem_cons.mp active with rfl | m
          · exact Or.inl already
          · exact Or.inr (Or.inl m)
        · exact Or.inr (Or.inr later)
      · apply tail _ _ restOk
        · intro c m
          rcases List.mem_reverseAux.mp m with parent | later
          · have ⟨dc, lt⟩ := descend b atHead.1 c parent
            exact ⟨dc, by have := atHead.2; omega⟩
          · exact next c later
        · intro c m
          rcases List.mem_cons.mp m with rfl | old
          · exact atHead.1
          · exact visited c old
        · intro old m c h
          rcases List.mem_cons.mp m with rfl | prev
          · exact Or.inr (Or.inr (List.mem_reverseAux.mpr (Or.inl h)))
          · rcases inv old prev c h with done_ | active | later
            · exact Or.inl (List.mem_cons_of_mem _ done_)
            · rcases List.mem_cons.mp active with rfl | m
              · exact Or.inl List.mem_cons_self
              · exact Or.inr (Or.inl m)
            · exact Or.inr (Or.inr (List.mem_reverseAux.mpr (Or.inr later)))

/-- Full inherited-bound coverage in a ranked scope. Unique declaration
selection, key equality on reachable applications and an edge-decreasing
rank are stated separately from the work-list algorithm. -/
-- spec: core.check.trait core.ty.assoc
theorem ranked (P : Program) (recv : Ty) (root : Kernel.Bound) (rank : Kernel.Bound → Nat)
    (start : rank root ≤ P.traits.length)
    (decreases : ∀ b, Path P recv root b → ∀ c ∈ P.superBounds recv b, rank c < rank b)
    (dedup : ∀ (b : Kernel.Bound) (bs : List Kernel.Bound), Path P recv root b → (∀ c ∈ bs, Path P recv root c) →
      bs.contains b = true → b ∈ bs)
    (unique : ∀ tr ∈ P.traits, P.traits.find? (·.name == tr.name) = some tr) :
    ∀ b, Path P recv root b ↔ b ∈ P.closureAt recv root := by
  have result := closes (P.superBounds recv) (Path P recv root) rank
    (fun b path c m => ⟨parent_path P recv root b path m, decreases b path c m⟩) dedup
    (P.traits.length + 1) [root] [] []
    (by intro b m; obtain rfl := List.mem_singleton.mp m; exact ⟨.start, by omega⟩)
    (by simp) (by simp) (by simp [FrontierClosed])
  apply (complete_iff P recv root).mpr
  intro child visited tr declared named sup listed
  apply result child visited
  have select : P.traits.find? (·.name == child.trait) = some tr := named ▸ unique tr declared
  simp only [Program.superBounds, select, List.mem_map]
  exact ⟨sup, listed, rfl⟩

-- spec: core.check.trait core.ty.assoc
def Bare (b : Kernel.Bound) : Prop := b.args = [] ∧ b.indices = [] ∧ b.bindings = []

-- spec: core.check.trait core.ty.assoc
theorem bare_path (P : Program) (recv : Ty) (root : Kernel.Bound) (initial : Bare root)
    (decls : ∀ tr ∈ P.traits, ∀ sup ∈ tr.supers, Bare sup)
    {b : Kernel.Bound} (path : Path P recv root b) : Bare b := by
  cases path with
  | start => exact initial
  | parent _ mt _ ms =>
    obtain ⟨args, indices, bindings⟩ := decls _ mt _ ms
    simp [Bare, instantiate, Proverb.CoreSpec.Kernel.Bound.substAt, args, indices, bindings]

-- spec: core.check.trait core.ty.assoc
theorem declared (ts : List TraitDecl) (tr : TraitDecl) (names : (ts.map TraitDecl.name).Nodup)
    (mem : tr ∈ ts) : ts.find? (·.name == tr.name) = some tr := by
  induction ts with
  | nil => cases mem
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons] at names
    rcases List.mem_cons.mp mem with rfl | later
    · simp
    · have diff : t.name ≠ tr.name := fun eq =>
        names.1 (eq ▸ List.mem_map.mpr ⟨tr, later, rfl⟩)
      simp [diff, ih names.2 later]

/-- A ranking on declaration names works for applied bounds too. Only
applications identified by the executable key need to agree. -/
-- spec: core.check.trait core.ty.assoc
theorem ranked_names (P : Program) (recv : Ty) (root : Kernel.Bound)
    (names : (P.traits.map TraitDecl.name).Nodup) (number : String → Nat)
    (start : number root.trait ≤ P.traits.length)
    (order : ∀ tr ∈ P.traits, ∀ sup ∈ tr.supers, number sup.trait < number tr.name)
    (keys : ∀ b c, Path P recv root b → Path P recv root c → (b == c) = true → b = c) :
    ∀ b, Path P recv root b ↔ b ∈ P.closureAt recv root := by
  apply ranked P recv root (fun b => number b.trait) start
  · intro b _ c m
    unfold Program.superBounds at m
    cases sel : P.traits.find? (·.name == b.trait) with
    | none => simp [sel] at m
    | some tr =>
      simp only [sel, List.mem_map] at m
      obtain ⟨sup, listed, rfl⟩ := m
      have named : (tr.name == b.trait) = true :=
        List.find?_some (p := fun (x : TraitDecl) => x.name == b.trait) sel
      change number sup.trait < number b.trait
      rw [← beq_iff_eq.mp named]
      exact order tr (List.mem_of_find?_eq_some sel) sup listed
  · intro b seen pb visited hit
    rw [List.contains_eq_any_beq, List.any_eq_true] at hit
    obtain ⟨c, m, eq⟩ := hit
    exact (keys b c pb (visited c m) eq) ▸ m
  · intro tr m
    exact declared P.traits tr names m

/-- For ordinary unparameterized supertraits, duplicate comparison really
is equality on reached bounds. A topological numbering of the declaration
names proves completeness at every breadth and every number of joins. -/
-- spec: core.check.trait core.ty.assoc
theorem bare_complete (P : Program) (recv : Ty) (root : Kernel.Bound)
    (initial : Bare root) (decls : ∀ tr ∈ P.traits, ∀ sup ∈ tr.supers, Bare sup)
    (names : (P.traits.map TraitDecl.name).Nodup) (number : String → Nat)
    (start : number root.trait ≤ P.traits.length)
    (order : ∀ tr ∈ P.traits, ∀ sup ∈ tr.supers, number sup.trait < number tr.name) :
    ∀ b, Path P recv root b ↔ b ∈ P.closureAt recv root := by
  apply ranked_names P recv root names number start order
  intro b c pb pc eq
  have hb := bare_path P recv root initial decls pb
  have hc := bare_path P recv root initial decls pc
  obtain ⟨bt, ba, bi, bb⟩ := b
  obtain ⟨ct, ca, ci, cb⟩ := c
  obtain ⟨rfl, rfl, rfl⟩ := hb
  obtain ⟨rfl, rfl, rfl⟩ := hc
  change (bt == ct && _) = true at eq
  rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).1]

/-- An equality actually chosen for an abstract associated type has a
witness starting at one of its own parameter's written bounds. -/
-- spec: core.ty.assoc core.check.trait gen.assoc.copy
theorem binding (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty) (value : Ty)
    (found : fixedBy P seen (.param name) trait member args = some value) :
    ∃ q ∈ P.scope, q.name = name ∧ ∃ root ∈ q.bounds, ∃ selected,
      Path P (.param name) root selected ∧
      ProjectionBinding.Matches (normTyIn P seen) trait member args selected value := by
  obtain ⟨selected, h, hit⟩ := ProjectionBinding.first_member
    ((ProjectionBinding.equality P seen name trait member args value).mp found)
  obtain ⟨q, mq, h⟩ := List.mem_flatMap.mp h
  obtain ⟨declared, named⟩ := List.mem_filter.mp mq
  obtain ⟨root, mr, h⟩ := List.mem_flatMap.mp h
  exact ⟨q, declared, beq_iff_eq.mp named, root, mr, selected, sound P _ _ _ h, hit⟩

/-- A witness for a known equality consists of the declared parameter, a
written bound and a path of instantiated declarations to the binding. -/
-- spec: core.check.trait core.ty.assoc gen.assoc.copy
def Witness (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty) (t : Ty) : Prop :=
  ∃ q ∈ P.scope, q.name = name ∧ ∃ root ∈ q.bounds, ∃ b,
    Path P (.param name) root b ∧ ProjectionBinding.Matches (normTyIn P seen) trait member args b t

/-- The certificate refers to the declarations and their paths. None of
its fields assumes an answer from the search. -/
-- spec: core.check.trait core.ty.assoc gen.assoc.copy
structure Scope (P : Program) (name : String) where
  names : (P.traits.map TraitDecl.name).Nodup
  number : String → Nat
  order : ∀ tr ∈ P.traits, ∀ sup ∈ tr.supers, number sup.trait < number tr.name
  height : ∀ q ∈ P.scope, q.name = name → ∀ b ∈ q.bounds, number b.trait ≤ P.traits.length
  keys : ∀ q ∈ P.scope, q.name = name → ∀ root ∈ q.bounds, ∀ b c,
    Path P (.param name) root b → Path P (.param name) root c → (b == c) = true → b = c

-- spec: core.check.trait core.ty.assoc gen.assoc.copy
theorem witnessed (P : Program) (seen : List Ty) (name trait member : String) (args : List Ty)
    (scope : Scope P name) (t : Ty) :
    ProjectionBinding.Established P seen name trait member args t ↔ Witness P seen name trait member args t := by
  constructor
  · rintro ⟨b, m, hit⟩
    obtain ⟨q, mq, bs⟩ := List.mem_flatMap.mp m
    obtain ⟨decl, named⟩ := List.mem_filter.mp mq
    obtain ⟨root, mr, membership⟩ := List.mem_flatMap.mp bs
    exact ⟨q, decl, beq_iff_eq.mp named, root, mr, b, sound P _ _ _ membership, hit⟩
  · rintro ⟨q, decl, named, root, mr, b, path, hit⟩
    have covers := ranked_names P (.param name) root scope.names scope.number
      (scope.height q decl named root mr) scope.order (scope.keys q decl named root mr)
    refine ⟨b, List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨decl, beq_iff_eq.mpr named⟩, ?_⟩, hit⟩
    exact List.mem_flatMap.mpr ⟨root, mr, (covers b).mp path⟩

/-- Both optional results of the real lookup, using paths through written
declarations in its output relation. The agreement condition on a query
is stated for those paths, including for inherited bindings. -/
-- spec: core.check.trait core.ty.assoc gen.assoc.copy
def stage (P : Program) (seen : List Ty) (name trait member : String) (scope : Scope P name) :
    Stage {args : List Ty // ∀ a b, Witness P seen name trait member args a →
      Witness P seen name trait member args b → a = b} (Option Ty) Empty where
  valid i
    | some t => Witness P seen name trait member i.val t
    | none => ¬∃ t, Witness P seen name trait member i.val t
  rejects _ _ := False
  check i := .ok (fixedBy P seen (.param name) trait member i.val)
  accepts i o := by
    have iff_ := witnessed P seen name trait member i.val scope
    have same : ∀ a b, ProjectionBinding.Established P seen name trait member i.val a →
        ProjectionBinding.Established P seen name trait member i.val b → a = b :=
      fun a b ha hb => i.property a b ((iff_ a).mp ha) ((iff_ b).mp hb)
    have old := (ProjectionBinding.stage P seen name trait member).accepts ⟨i.val, same⟩ o
    cases o with
    | some t => exact old.trans (iff_ t)
    | none => exact old.trans (not_congr (exists_congr iff_))
  errors _ e := nomatch e

end Reference.Validity.BoundReach
