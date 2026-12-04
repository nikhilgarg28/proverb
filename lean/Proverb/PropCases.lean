import Lean

namespace Proverb.PropCases

/-- A nonrecursive arm after applying the proposition's parameters. Each
witness extends the context of the subsequent witnesses and condition. -/
inductive Arm : Type 1 where
  | condition (p : Prop)
  | witness (domain : Type) (rest : domain → Arm)
  | evidence (p : Prop) (rest : p → Arm)

/-- The arm holds exactly when there are witnesses for its condition. -/
def Arm.holds : Arm → Prop
  | .condition p => p
  | .witness domain rest => ∃ x : domain, (rest x).holds
  | .evidence p rest => ∃ h : p, (rest h).holds

/-- A handler proves the common goal from every witness and its evidence. -/
def Arm.handler (goal : Prop) : Arm → Prop
  | .condition p => p → goal
  | .witness domain rest => ∀ x : domain, (rest x).handler goal
  | .evidence p rest => ∀ h : p, (rest h).handler goal

theorem Arm.eliminate (arm : Arm) {goal : Prop} (h : arm.holds)
    (handle : arm.handler goal) : goal := by
  induction arm with
  | condition p => exact handle h
  | witness domain rest ih =>
    obtain ⟨x, px⟩ := h
    exact ih x px (handle x)
  | evidence p rest ih =>
    obtain ⟨proof, tail⟩ := h
    exact ih proof tail (handle proof)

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

/-- The compiler can package this representation behind an opaque declaration.
Each curried handler receives the same witness telescope as the semantic model. -/
def curried (goal : Prop) : List Arm → Prop
  | [] => goal
  | first :: rest => first.handler goal → curried goal rest

def encoded (arms : List Arm) : Prop := ∀ goal : Prop, curried goal arms

theorem supply (arms : List Arm) {goal : Prop} (branches : curried goal arms)
    (handle : handlers goal arms) : goal := by
  induction arms with
  | nil => exact branches
  | cons _ _ ih => exact ih (branches handle.1) handle.2

theorem prepare (arms : List Arm) {goal : Prop} (run : handlers goal arms → goal) :
    curried goal arms := by
  induction arms with
  | nil => exact run True.intro
  | cons _ _ ih => exact fun first => ih (fun rest => run ⟨first, rest⟩)

theorem Arm.introHandler (arm : Arm) {goal : Prop} (inject : arm.holds → goal) :
    arm.handler goal := by
  induction arm with
  | condition _ => exact inject
  | witness _ _ ih => exact fun x => ih x (fun h => inject ⟨x, h⟩)
  | evidence _ _ ih => exact fun proof => ih proof (fun h => inject ⟨proof, h⟩)

theorem injectHandlers (arms : List Arm) {goal : Prop} (inject : holds arms → goal) :
    handlers goal arms := by
  induction arms with
  | nil => exact True.intro
  | cons first _ ih =>
    exact ⟨first.introHandler (fun h => inject (.inl h)), ih (fun h => inject (.inr h))⟩

/-- Representation changes preserve exactly the witness alternatives. In
particular, interpreting a value by folding does not add an inhabitant. -/
theorem encoded_iff (arms : List Arm) : encoded arms ↔ holds arms :=
  ⟨fun h => supply arms (h (holds arms)) (injectHandlers arms id),
   fun h _goal => prepare arms (eliminate arms h)⟩

end Proverb.PropCases
