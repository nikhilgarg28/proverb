import Reference.Validity.PeriodChoice

/-! A receiver mode changes neither the logical members nor the permission ordering of a scope interface. Keys already in scope are inputs of During. The fresh key of an ordinary scope is a logical result. Each entry below represents a resolved associated family at its actual key. -/
namespace Reference.Validity.PeriodContract
open AliasKeys PeriodChoice YieldBase

-- spec: ops.using.exclusive ops.using.period ops.using.needs
inductive Role where
  | needs | needsMut | holds | body | held | over | entered
  deriving DecidableEq

-- spec: ops.using.exclusive ops.using.period ops.using.needs
inductive Access where
  | borrow (m : Loan) | byValue | fact
  deriving DecidableEq

-- spec: ops.using.exclusive ops.using.period ops.using.needs
abbrev Slots := List (Role × Access)

-- spec: ops.using.exclusive ops.using.period ops.using.needs
def extras : Slots :=
  [(.needs,.borrow .shared),(.needsMut,.borrow .exclusive),(.holds,.borrow .exclusive)]

-- spec: ops.using.exclusive ops.using.period ops.using.needs
structure Members where
  receiverMode : Loan
  givenKey : Bool
  enterInputs : Slots
  enterResults : Slots
  exitInputs : Slots

-- spec: ops.using.exclusive ops.using.period ops.using.needs
def ordinary (m : Loan) : Members :=
  ⟨m,false,extras,[(.held,.byValue),(.entered,.fact)],(.held,.byValue) :: extras⟩

-- spec: ops.using.exclusive ops.using.period ops.using.needs
def during (m : Loan) : Members :=
  ⟨m,true,(.held,.borrow .shared) :: extras,[(.body,.byValue),(.entered,.fact)],
    [(.body,.byValue),(.over,.fact)] ++ extras⟩

-- spec: ops.using.exclusive ops.using.period ops.using.needs
def members : Component → Members
  | .scope => ordinary .shared
  | .scopeMut => ordinary .exclusive
  | .during _ => during .shared
  | .duringMut _ => during .exclusive

-- spec: ops.using.exclusive ops.using.period ops.using.needs
theorem same (f : Family) :
    members (component .exclusive f) =
      { members (component .shared f) with receiverMode := .exclusive } ∧
    (members (component .shared f)).receiverMode = .shared := by
  cases f <;> exact ⟨rfl,rfl⟩

-- spec: ops.using.exclusive ops.using.period ops.using.needs
theorem protocol (m : Loan) (f : Family) :
    let contract := members (component m f)
    contract.receiverMode = m ∧
    match f with
    | .ordinary => contract.givenKey = false ∧ contract.enterInputs = extras ∧
        contract.enterResults = [(.held,.byValue),(.entered,.fact)] ∧
        contract.exitInputs = (.held,.byValue) :: extras
    | .period _ => contract.givenKey = true ∧
        contract.enterInputs = (.held,.borrow .shared) :: extras ∧
        contract.enterResults = [(.body,.byValue),(.entered,.fact)] ∧
        contract.exitInputs = (.body,.byValue) :: (.over,.fact) :: extras := by
  cases m <;> cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- spec: ops.using.exclusive ops.using.period ops.using.needs
theorem selected (h : Selected c a m x) :
    (members x).receiverMode = receiver x ∧ Provides a (members x).receiverMode := by
  have eq : (members x).receiverMode = receiver x := by cases x <;> rfl
  exact ⟨eq,eq.symm ▸ (rights _ _ _ h).1⟩

-- spec: ops.using.needs ops.using.exclusive ops.using.period
theorem permissions (c : Component) :
    let suffix : Slots :=
      [(.needs,.borrow .shared),(.needsMut,.borrow .exclusive),(.holds,.borrow .exclusive)]
    let m := members c
    (m.enterInputs.drop (if m.givenKey then 1 else 0)) = suffix ∧
    (m.exitInputs.drop (if m.givenKey then 2 else 1)) = suffix := by
  cases c <;> exact ⟨rfl,rfl⟩

end Reference.Validity.PeriodContract
