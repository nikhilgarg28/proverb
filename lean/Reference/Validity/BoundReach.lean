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

end Reference.Validity.BoundReach
