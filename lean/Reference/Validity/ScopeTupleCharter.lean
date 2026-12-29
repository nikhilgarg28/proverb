import Reference.Validity.TupleOperand
import Reference.Validity.ScopeTupleShared

/-! The Charter litmus cases use a dependent result tuple rather than a shared tuple need. This projection checks the two indices of a carried Share and the number named by the supplied proof. The ordinary tuple judgment must still refuse a hole at the permission position. -/
namespace Reference.Validity.ScopeTupleCharter
open TupleReads TupleValues

-- spec: perm.tuple
def share : Field :=
  ⟨.take,.permission,.app (.app (.rigid 12) (.ref ⟨.slot 0,false⟩)) (.ref ⟨.outer 0,false⟩)⟩

-- spec: perm.tuple
def fixed : Field :=
  ⟨.take,.proof,.app (.app (.rigid 5) (.ref ⟨.slot 1,false⟩)) (.rigid 7)⟩

-- spec: perm.tuple
def prior (asset number : Nat) : List Value := [.logical asset,.logical number]

-- spec: perm.tuple
def Carries (w : World) (asset number deed stake proof : Nat) :=
  expected w (prior asset number) share = expected w (prior deed 0) share ∧
  w.initial 0 = stake ∧
  expected w (prior asset number) fixed = expected w (prior 0 proof) fixed ∧ proof = 7

-- spec: perm.tuple
theorem indices (w : World) (asset number deed stake proof : Nat) :
    Carries w asset number deed stake proof ↔
      asset = deed ∧ w.initial 0 = stake ∧ number = proof ∧ proof = 7 := by
  simp [Carries,share,fixed,prior,expected,VersionRead.subst,TupleValues.read,observed]

-- spec: perm.tuple perm.charter
theorem forward (w : World) (a : Nat) : Carries w a 7 a (w.initial 0) 7 :=
  (indices ..).mpr ⟨rfl,rfl,rfl,rfl⟩

-- spec: perm.tuple perm.charter
theorem fabricate (rules : TupleOperand.Rules) (w : World) (a : Nat) :
    let g := TupleOperand.Goal.mk (prior a 7) (expected w (prior a 7) share)
    (TupleOperand.stage rules g).check .hole = .error () := by
  dsimp only
  rw [Stage.errors]
  rintro ⟨v,h⟩
  have bad := ((TupleOperand.obligation ..).mp h).1
  cases bad

-- spec: perm.tuple perm.charter
theorem eight (w : World) (a : Nat) : ¬ Carries w a 8 a (w.initial 0) 7 := by
  rw [indices]
  exact fun h => (by decide : (8 : Nat) ≠ 7) h.2.2.1

-- spec: perm.tuple perm.charter
theorem other (w : World) (different : original ≠ saved) :
    ¬ Carries w original 7 saved (w.initial 0) 7 :=
  fun h => different ((indices ..).mp h).1

end Reference.Validity.ScopeTupleCharter
