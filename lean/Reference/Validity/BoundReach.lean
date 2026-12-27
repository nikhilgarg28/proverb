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

/-- Queue entries and previously visited entries carry their paths through
every iteration, including iterations that exhaust the fuel or skip a
duplicate. No uniqueness or acyclicity assumption is needed for soundness. -/
-- spec: core.check.trait core.ty.assoc
theorem walk (P : Program) (recv : Ty) (root : Kernel.Bound) (fuel : Nat)
    (todo seen : List Kernel.Bound)
    (queued : ∀ b ∈ todo, Path P recv root b) (visited : ∀ b ∈ seen, Path P recv root b) :
    ∀ b ∈ Program.closureAt.go P recv fuel todo seen, Path P recv root b := by
  induction fuel generalizing todo seen with
  | zero => exact visited
  | succ _ ih =>
    cases todo with
    | nil => exact visited
    | cons b rest =>
      rw [Program.closureAt.go]
      have head := queued b List.mem_cons_self
      have tail (c) (h : c ∈ rest) := queued c (List.mem_cons_of_mem _ h)
      split
      · exact ih rest seen tail visited
      · apply ih
        · intro c h
          rcases List.mem_append.mp h with hr | hs
          · exact tail c hr
          · cases chosen : P.traits.find? (·.name == b.trait) with
            | none => simp [chosen] at hs
            | some tr =>
              simp only [chosen, List.mem_map] at hs
              obtain ⟨sup, m, rfl⟩ := hs
              have named : (tr.name == b.trait) = true :=
                List.find?_some (p := fun (x : TraitDecl) => x.name == b.trait) chosen
              exact .parent head (List.mem_of_find?_eq_some chosen) (beq_iff_eq.mp named) m
        · intro c h
          rcases List.mem_append.mp h with hv | last
          · exact visited c hv
          · obtain rfl : c = b := List.mem_singleton.mp last
            exact head

-- spec: core.check.trait core.ty.assoc
theorem sound (P : Program) (recv : Ty) (root selected : Kernel.Bound)
    (mem : selected ∈ P.closureAt recv root) : Path P recv root selected := by
  exact walk P recv root (P.traits.length + 1) [root] []
    (fun b m => List.mem_singleton.mp m ▸ Path.start) (by simp) selected mem

-- spec: core.check.trait core.ty.assoc
theorem retains (P : Program) (recv : Ty) (fuel : Nat) (todo seen : List Kernel.Bound)
    {b : Kernel.Bound} (mem : b ∈ seen) : b ∈ Program.closureAt.go P recv fuel todo seen := by
  induction fuel generalizing todo seen with
  | zero => exact mem
  | succ k ih =>
    cases todo with
    | nil => exact mem
    | cons c cs =>
      rw [Program.closureAt.go]
      split
      · exact ih _ _ mem
      · exact ih _ _ (List.mem_append_left _ mem)

-- spec: core.check.trait core.ty.assoc
theorem root_mem (P : Program) (recv : Ty) (root : Kernel.Bound) : root ∈ P.closureAt recv root := by
  unfold Program.closureAt
  rw [Program.closureAt.go]
  simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]
  exact retains P recv _ _ _ List.mem_cons_self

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
