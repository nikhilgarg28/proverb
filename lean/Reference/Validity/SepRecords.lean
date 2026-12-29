import Reference.Validity.SepFields
import Reference.Validity.SepCases

/-! Field projections of the linked fixtures. At sites whose
error is elsewhere we show the actual separation result together
with the failing premise or a counterexample to the postcondition.
Field lists below are in declaration order. -/
namespace Reference.Validity.SepRecords
open SepCases SepFields SepPairs
open PermissionPlan (Mode)

-- spec: values.exclusive.fields
def field (i : Nat) (mode : Mode) := project root i [] mode

-- spec: values.exclusive.fields
def separate (xs : List SepPair.Use) := (SepHoles.stage solve).check (pairs xs)

-- spec: values.exclusive.fields
theorem alias : separate [field 0 .write,field 1 .write] = .ok [] := by rfl

-- spec: values.exclusive.fields
theorem deed : separate [field 2 .write,field 1 .read] = .ok [] := by rfl

-- spec: core.check.apart values.exclusive.fields
theorem overlap : separate [⟨root,.write⟩,⟨root,.read⟩] = .error (.inl ()) := by rfl

-- The local is immutable in the third variant. Its sole loan
-- would pass the pair check even though it needs write permission.
-- spec: values.exclusive.fields
theorem immutable :
    separate [⟨root,.write⟩] = .ok [] ∧ Mode.read ≠ .write := by exact ⟨rfl,by decide⟩

-- spec: values.exclusive.fields
theorem exchange (x y : Nat) :
    separate [field 0 .write,field 1 .write] = .ok [] ∧
    (([x,y].set 0 y).set 1 x = [y,x]) ∧
    separate [field 0 .read,field 1 .write,field 0 .read] = .ok [] :=
  ⟨alias,rfl,rfl⟩

-- spec: values.exclusive.fields
theorem changed :
    separate [field 0 .write] = .ok [] ∧
    (([false].set 0 true)[0]? ≠ [false][0]?) := ⟨rfl,by decide⟩

-- spec: values.exclusive.fields
theorem disabled :
    separate [field 0 .write] = .ok [] ∧
    (([false].set 0 false)[0]? ≠ some true) := ⟨rfl,by decide⟩

-- spec: values.exclusive.fields
theorem wrong_source :
    separate [field 0 .write,field 1 .write] = .ok [] ∧
    (let mid := [1,2].set 0 2
     (mid.set 1 (mid[0]?.getD 0)) ≠ [2,1]) := ⟨rfl,by decide⟩

-- Writing n to the second field and observing keep = 7 does
-- not justify n = 7. Here n = 6.
-- spec: values.exclusive.fields
theorem keep :
    separate [field 0 .write,field 1 .write,field 2 .read] = .ok [] ∧
    (let n := 6
     ([0,1,7].set 1 n)[2]? = some 7 ∧ n ≠ 7) := ⟨rfl,by decide⟩

-- spec: values.exclusive.fields
theorem literal :
    separate [field 0 .write,field 1 .write] = .ok [] ∧
    (let n := 6
     ([0,1,9].set 1 7)[1]? = some 7 ∧ n ≠ 7) := ⟨rfl,by decide⟩

-- spec: values.exclusive.fields
theorem fallback :
    separate [field 0 .write,field 2 .read] = .ok [] ∧
    (let x := 9
     x ≠ 1 ∧ x ≠ 7 ∧ ([x,1,9].set 0 11)[0]? ≠ some 42) := ⟨rfl,by decide⟩

-- spec: core.check.apart values.exclusive.fields
theorem snapshot :
    separate [field 0 .write,⟨root,.take⟩] = .error (.inl ()) := by rfl

-- spec: core.check.apart values.exclusive.fields
theorem guard :
    separate [field 0 .write,field 1 .read] = .ok [] ∧
    separate [field 0 .write,field 0 .write] = .error (.inl ()) ∧
    ([3,1].set 0 1 ≠ [3,1]) := ⟨rfl,rfl,by decide⟩

end Reference.Validity.SepRecords
