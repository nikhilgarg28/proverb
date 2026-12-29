import Reference.Validity.BorrowPaths

/-! Top-level components for the body and for an explicit group.
Tuple nesting is immaterial. A nonempty Merged component keeps its
own argument and body rules, even though both sides contribute leaves
to omitted lookup. The list index distinguishes equal types. -/
namespace Reference.Validity.BorrowFields
open PermissionType PermissionParts

-- spec: perm.tuple.parts perm.merged
def components : Ty → List Ty
  | .atom (.permission k) => [.atom (.permission k)]
  | .atom (.emptyNeed _) => []
  | .tuple xs => (xs.map components).flatten
  | .merged a b => if parts (.merged a b) = [] then [] else [.merged a b]

-- spec: perm.tuple.parts perm.merged
inductive Components : Ty → List Ty → Prop where
  | atomic : Components (.atom (.permission k)) [.atom (.permission k)]
  | none : Components (.atom (.emptyNeed k)) []
  | tuple {pairs : List (Ty × List Ty)} :
    (∀ p ∈ pairs, Components p.1 p.2) →
    Components (.tuple (pairs.map Prod.fst)) (pairs.flatMap Prod.snd)
  | empty : Empty (.merged a b) → Components (.merged a b) []
  | owner : ¬ Empty (.merged a b) → Components (.merged a b) [.merged a b]

-- spec: perm.tuple.parts perm.merged
theorem visits (t : Ty) : Components t (components t) := by
  induction t using Shape.rec (motive_2 := fun xs => ∀ x ∈ xs, Components x (components x)) with
  | nil _ h => cases h
  | cons _ _ head tail x m =>
    rcases List.mem_cons.mp m with rfl | m
    · exact head
    · exact tail x m
  | atom n => cases n <;> rw [components] <;> constructor
  | merged =>
    rw [components]; split
    · exact .empty ((empty ..).mp (by assumption))
    · exact .owner (mt (empty ..).mpr (by assumption))
  | tuple ts ih =>
    let ps := ts.map (fun t => (t,components t))
    have all : ∀ p ∈ ps, Components p.1 p.2 := by
      intro p m
      obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
      exact ih _ h
    rw [components]
    simpa [ps,Function.comp_def,List.flatMap_def] using Components.tuple all

-- spec: perm.tuple.parts perm.merged
theorem exposed (t : Ty) (ys : List Ty) : components t = ys ↔ Components t ys := by
  constructor
  · rintro rfl; exact visits _
  · intro h
    induction h with
    | atomic | none => rw [components]
    | empty yes => rw [components,ite_eq_left ((empty ..).mpr yes)]
    | owner no => rw [components,ite_eq_right (mt (empty ..).mp no)]
    | tuple _ ih =>
      rw [components,List.map_map,List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun p m => ih p m)

-- spec: perm.tuple.parts
def stage : Stage Ty (List Ty) Unit :=
  Stage.ofDecision (fun t => Except.ok (ε := Unit) (components t)) Components
    (fun t ys => by rw [Except.ok.injEq,exposed])

-- spec: perm.tuple.parts perm.lookup.normalize
def body (d : Definitions) := lookup d stage

-- spec: perm.tuple.parts
theorem nothing (t : Ty) : components t = [] ↔ Empty t := by
  rw [← empty]
  induction t using Shape.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, components x = [] ↔ parts x = []) with
  | nil _ h => cases h
  | cons _ _ head tail x m =>
    rcases List.mem_cons.mp m with rfl | m
    · exact head
    · exact tail x m
  | atom n => cases n <;> simp [components,parts]
  | merged => rw [components]; split <;> simp_all only [List.cons_ne_nil]
  | tuple xs ih =>
    rw [components,parts,List.flatten_eq_nil_iff,List.flatten_eq_nil_iff]
    constructor
    · intro all ys m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact (ih x h).mp (all _ (List.mem_map_of_mem h))
    · intro all ys m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      exact (ih x h).mpr (all _ (List.mem_map_of_mem h))

-- spec: perm.tuple.parts perm.merged
theorem same_parts (t : Ty) : (components t).flatMap parts = parts t := by
  induction t using Shape.rec (motive_2 := fun xs =>
      ∀ x ∈ xs, (components x).flatMap parts = parts x) with
  | nil _ h => cases h
  | cons _ _ head tail x m =>
    rcases List.mem_cons.mp m with rfl | m
    · exact head
    · exact tail x m
  | atom n => cases n <;> simp [components,parts]
  | merged =>
    rw [components]; split
    · exact Eq.symm (by assumption)
    · simp
  | tuple xs ih =>
    rw [components,parts,← List.flatMap_def,List.flatMap_assoc,List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun x m => ih x m)

-- spec: perm.tuple.parts
theorem lookup_order (t : Ty) (i : Nat) (k : UnitOperand.Borrow) :
    (components t).flatMap parts = (BorrowParts.requests i k t).map BorrowParts.Need.key :=
  (same_parts t).trans (BorrowParts.one_entry ..).1.symm

end Reference.Validity.BorrowFields
