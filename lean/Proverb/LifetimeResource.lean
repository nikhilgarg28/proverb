/-
A concrete resource for the lifetime capability. The death contribution
is persistent and incompatible with a live contribution at the same key.
This describes the ledger transitions used by End, independently of how
a source scope lowers or a mutable reference is represented.
-/
import Proverb.Ledger

namespace Proverb.LifetimeResource

inductive Piece where
  | empty | live | ended | conflict
  deriving DecidableEq

def combine : Piece → Piece → Piece
  | .empty, b => b
  | a, .empty => a
  | .ended, .ended => .ended
  | _, _ => .conflict

instance lifetimePiece : Resource Piece where
  join := combine
  valid := (· ≠ .conflict)
  empty := .empty
  comm a b := by cases a <;> cases b <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  unit a := by cases a <;> rfl
  valid_part a b hv := by
    cases a <;> cases b <;> simp_all [combine]
  valid_empty := by decide

theorem end_frame (frame : Piece) :
    Resource.valid (combine .live frame) → Resource.valid (combine .ended frame) := by
  cases frame <;> simp [Resource.valid, combine]

/-- Keeping an ended contribution is compatible with another copy of it. -/
theorem duplicate_end : combine .ended .ended = .ended := rfl

/-- The same key cannot have an Alive and an End contribution together. -/
theorem no_live_ended
    {ledger : Resource.Ledger Piece} (valid : Resource.Inv ledger)
    {key : Nat} {rest : List Piece}
    (pair : (ledger key).Perm (.live :: .ended :: rest)) : False :=
  Resource.validate_two valid pair rfl

/-- The token update rule cannot undo End while respecting every frame. -/
theorem cannot_revive :
    ¬ ∀ frame, Resource.valid (combine .ended frame) →
      Resource.valid (combine .live frame) := by
  intro update
  exact update .ended (by simp [Resource.valid, combine]) rfl

/-- End uses an ordinary frame-preserving token update. -/
theorem end_step
    {ledger : Resource.Ledger Piece} {key : Nat} {rest : List Piece}
    (live : (ledger key).Perm (.live :: rest)) :
    Resource.Step ledger (ledger.set key (.ended :: rest)) :=
  Resource.Step.update ledger key .live .ended rest live end_frame

end Proverb.LifetimeResource
