import Reference.Validity.IeeeOrder

/-! The two clamp01 examples use the same result contract. Relate each
branch of the evaluated body to the logical operators, then characterize
precisely which inputs violate the contract. -/
namespace Reference.Validity.IeeeClamp
open Reference.Validity.IeeeOrder

-- spec: types.float.model logic.eq.equiv
def zero : Value := some (false,0)

-- spec: types.float.model logic.eq.equiv
def one : Value := some (false,0x3f800000)

-- spec: types.float.model logic.eq.equiv
theorem constants : decode .binary32 0 = zero ∧ decode .binary32 0x3f800000 = one ∧
    decode .binary32 0x7fc00000 = none := ⟨rfl,rfl,rfl⟩

-- spec: types.float.model logic.eq.equiv
def less (x y : Value) := x.isSome && y.isSome && decide (rank x < rank y)

-- spec: types.float.model logic.eq.equiv
theorem test (x y : Value) : less x y = true ↔ truth .lt x y := by
  rw [(operators ..).2.2.2.2.1]
  simp [less,Option.isSome_iff_ne_none,and_assoc]

-- spec: types.float.model logic.eq.equiv gen.std.logical
theorem self (x : Value) : x.isNone = true ↔ truth .different x x := by
  rw [(operators ..).2.1]
  simp [eq]

-- spec: types.float.model logic.eq.equiv
def clamp (handled : Bool) (x : Value) : Value :=
  if less x zero then zero else if less one x then one
  else if handled && x.isNone then zero else x

-- spec: types.float.model logic.eq.equiv
def Branch (handled : Bool) (x y : Value) : Prop :=
  (truth .lt x zero ∧ y = zero) ∨
  (¬ truth .lt x zero ∧ truth .gt x one ∧ y = one) ∨
  (¬ truth .lt x zero ∧ ¬ truth .gt x one ∧
    (((handled = true ∧ truth .different x x) ∧ y = zero) ∨
     (¬ (handled = true ∧ truth .different x x) ∧ y = x)))

-- spec: types.float.model logic.eq.equiv
theorem branches (handled : Bool) (x y : Value) :
    clamp handled x = y ↔ Branch handled x y := by
  have rev : truth .gt x one ↔ truth .lt one x := by
    rw [(operators ..).2.2.2.2.2,(operators ..).2.2.2.2.1]
    exact and_left_comm
  simp only [Branch,rev,← test,← self,clamp,Bool.and_eq_true]
  grind

-- spec: types.float.model logic.eq.equiv
def InRange (x : Value) := truth .le zero x ∧ truth .le x one

-- spec: types.float.model logic.eq.equiv
theorem range (x : Value) :
    InRange x ↔ x ≠ none ∧ 0 ≤ rank x ∧ rank x ≤ 0x3f800000 := by
  rw [InRange,(operators ..).2.2.1,(operators ..).2.2.1]
  simp [le,zero,one,rank,and_assoc]
  grind

-- spec: types.float.model logic.eq.equiv gen.std.logical
theorem contract (handled : Bool) (x : Value) :
    InRange (clamp handled x) ↔ handled = true ∨ x ≠ none := by
  rw [range]
  cases x with
  | none => cases handled <;> simp [clamp,less,zero,one,rank]
  | some a =>
    simp only [clamp,less,zero,one,Option.isSome_some,Bool.true_and,
      Option.isNone_some,Bool.and_false,Bool.false_eq_true,ite_false]
    have lo : rank (some (false,0)) = 0 := rfl
    have hi : rank (some (false,0x3f800000)) = 0x3f800000 := rfl
    simp only [lo,hi,decide_eq_true_eq]
    split
    · simp [lo]
    · split
      · simp [hi]
      · simp; omega

-- spec: types.float.model logic.eq.equiv
def check (i : Bool × Value) : Except Unit Value :=
  let y := clamp i.1 i.2
  if y.isSome && decide (0 ≤ rank y) && decide (rank y ≤ 0x3f800000) then .ok y else .error ()

-- spec: types.float.model logic.eq.equiv
theorem checked (i : Bool × Value) (y : Value) :
    check i = .ok y ↔ Branch i.1 i.2 y ∧ InRange y := by
  rw [← branches,range]
  simp only [check,Bool.and_eq_true,Option.isSome_iff_ne_none,decide_eq_true_eq]
  split <;> simp_all <;> grind

-- spec: types.float.model logic.eq.equiv
theorem fails (i : Bool × Value) :
    check i = .error () ↔ i.1 = false ∧ i.2 = none := by
  have ok := checked i (clamp i.1 i.2)
  rw [← branches,contract] at ok
  cases h : check i with
  | ok y =>
    have yes := (checked ..).mp h
    rw [← branches] at yes
    rw [← yes.1] at yes
    simp [contract] at yes
    grind
  | error err => simp [h] at ok; simpa using ok

-- spec: types.float.model logic.eq.equiv
def stage : Stage (Bool × Value) Value Unit where
  valid i y := Branch i.1 i.2 y ∧ InRange y
  rejects i _ := i.1 = false ∧ i.2 = none
  check := check
  accepts := checked
  errors i _ := fails i

-- spec: types.float.model logic.eq.equiv gen.std.logical
theorem handled (x : Bits .binary32) :
    check (true,decode .binary32 x) = .ok (clamp true (decode .binary32 x)) :=
  (checked ..).mpr ⟨(branches ..).mp rfl,(contract ..).mpr (.inl rfl)⟩

-- spec: types.float.model logic.eq.equiv
theorem forgotten : check (false,decode .binary32 0x7fc00000) = .error () := rfl

end Reference.Validity.IeeeClamp
