import Reference.Validity.JoinValueTruth

/-! Outer none means not visited. A visited side with no jump is a
transfer away from this join, which contributes no equation. -/
namespace Reference.Validity.JoinValueSchedule
open JoinValue JoinValuePlan VersionPath

-- spec: elab.join.value
abbrev Slots := Bool → Option (Option Jump)

variable (i : Input)

-- spec: elab.join.value
def collect : List Bool → Slots
  | [] => fun _ => none
  | side :: later => fun k => if k = side then some (if side then i.yes else i.no) else collect later k

-- spec: elab.join.value
theorem at_side (order : List Bool) (k : Bool) :
    collect i order k = if k ∈ order then some (if k then i.yes else i.no) else none := by
  induction order with
  | nil => simp [collect]
  | cons side later ih =>
    by_cases eq : k = side
    · subst k; simp [collect]
    · simp [collect,ih,eq]

-- spec: elab.join.value
def schedule (ps : List Place) (order : List Bool) : Option (List Equation) := do
  let a ← collect i order true
  let b ← collect i order false
  return emit {i with yes := a, no := b} ps

-- spec: elab.join.value
theorem complete (ps : List Place) (order : List Bool) (es : List Equation) :
    schedule i ps order = some es ↔ true ∈ order ∧ false ∈ order ∧ Emits i ps es := by
  rw [schedule,at_side,at_side,← emitted]
  by_cases t : true ∈ order <;> by_cases f : false ∈ order <;> simp [t,f]

-- spec: elab.join.value
theorem independent (ps : List Place) (xs ys : List Bool)
    (left : ∀ k, k ∈ xs) (right : ∀ k, k ∈ ys) :
    schedule i ps xs = schedule i ps ys := by
  have h := (emitted i ps _).mp rfl
  exact ((complete ..).mpr ⟨left _,left _,h⟩).trans ((complete ..).mpr ⟨right _,right _,h⟩).symm

-- spec: elab.join.value
theorem blocked (ps : List Place) (order : List Bool) :
    schedule i ps order = none ↔ ¬ (true ∈ order ∧ false ∈ order) := by
  rw [schedule,at_side,at_side]
  by_cases t : true ∈ order <;> by_cases f : false ∈ order <;> simp [t,f]

end Reference.Validity.JoinValueSchedule
