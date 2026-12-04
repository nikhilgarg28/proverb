import Lean

namespace Proverb.PropCases

/-- A nonrecursive arm after applying the proposition's parameters. Each
witness extends the context of the subsequent witnesses and condition. -/
inductive Arm : Type 1 where
  | condition (p : Prop)
  | witness (domain : Type) (rest : domain → Arm)

/-- The arm holds exactly when there are witnesses for its condition. -/
def Arm.holds : Arm → Prop
  | .condition p => p
  | .witness domain rest => ∃ x : domain, (rest x).holds

/-- A handler proves the common goal from every witness and its evidence. -/
def Arm.handler (goal : Prop) : Arm → Prop
  | .condition p => p → goal
  | .witness domain rest => ∀ x : domain, (rest x).handler goal

theorem Arm.eliminate (arm : Arm) {goal : Prop} (h : arm.holds)
    (handle : arm.handler goal) : goal := by
  induction arm with
  | condition p => exact handle h
  | witness domain rest ih =>
    obtain ⟨x, px⟩ := h
    exact ih x px (handle x)

/-- The least nonrecursive proposition closed under the declared arms. -/
def holds : List Arm → Prop
  | [] => False
  | first :: rest => first.holds ∨ holds rest

/-- Selects a particular declared arm by position, even when conditions overlap. -/
inductive Select : List Arm → Arm → Type 1 where
  | here : Select (arm :: rest) arm
  | there : Select rest arm → Select (head :: rest) arm

theorem introduce {arms : List Arm} {arm : Arm} (selected : Select arms arm)
    (h : arm.holds) : holds arms := by
  induction selected with
  | here => exact Or.inl h
  | there _ ih => exact Or.inr (ih h)

/-- Matching needs one handler per declared arm. The result is a proposition,
so it may quantify over a witness but the witness cannot escape as a value. -/
def handlers (goal : Prop) : List Arm → Prop
  | [] => True
  | first :: rest => first.handler goal ∧ handlers goal rest

theorem eliminate (arms : List Arm) {goal : Prop} (h : holds arms)
    (handle : handlers goal arms) : goal := by
  induction arms with
  | nil => exact False.elim h
  | cons first rest ih =>
    rcases h with h | h
    · exact first.eliminate h handle.1
    · exact ih h handle.2

end Proverb.PropCases
