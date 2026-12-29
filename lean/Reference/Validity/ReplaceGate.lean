import Reference.Validity.Access
import Reference.Validity.Retention

/-! A replacement is checked in the store left by the new operand.
The target type and resolved place are outputs of ordinary place
formation. The conversion test is queried in that same store. -/
namespace Reference.Validity.ReplaceGate
open Proverb.CoreSpec

variable {Tm LT : Type}

-- spec: core.check.replace core.check.hold
structure AccessTest (Tm LT : Type) where
  test : State Tm LT → RPlace Tm → Bool
  writable : State Tm LT → RPlace Tm → Prop
  exactAt : ∀ s p, test s p = true ↔ writable s p

variable (access : AccessTest Tm LT)

-- spec: core.check.replace
abbrev Conversion (Tm LT : Type) := State Tm LT → CTy Tm LT → CTy Tm LT → Bool

-- spec: core.check.replace
structure Source (Tm LT : Type) where
  type : CTy Tm LT
  value : Tm
  after : State Tm LT

-- spec: core.check.replace
structure Target (Tm LT : Type) where
  address : RPlace Tm
  type : CTy Tm LT
  content : Content Tm LT

variable (conv : Conversion Tm LT) (a : Source Tm LT) (b : Target Tm LT)

-- spec: core.check.replace core.check.hold
def Ready (x : Tm) : Prop :=
  b.content = .whole x ∧ b.type.unsized = false ∧ b.type.isLogical = false ∧
  access.writable a.after b.address ∧ conv a.after a.type b.type = true

-- spec: core.check.replace core.check.hold
def requireOld : Except Unit Tm :=
  match b.content with
  | .whole old =>
    if !b.type.unsized && !b.type.isLogical && access.test a.after b.address &&
        conv a.after a.type b.type then .ok old
    else .error ()
  | _ => .error ()

-- spec: core.check.replace core.check.hold
theorem ready (x : Tm) :
    requireOld access conv a b = .ok x ↔ Ready access conv a b x := by
  cases e : b.content <;>
    simp [requireOld,Ready,e,guard_success,access.exactAt,and_assoc,and_left_comm,and_comm]

-- spec: core.check.replace core.check.hold
def stage : Stage (Target Tm LT) Tm Unit :=
  Stage.ofDecision (requireOld access conv a) (Ready access conv a) (ready access conv a)

-- spec: core.check.replace core.check.move
theorem self_move (e : b.content = .moved) : requireOld access conv a b = .error () := by
  simp [requireOld,e]

end Reference.Validity.ReplaceGate
