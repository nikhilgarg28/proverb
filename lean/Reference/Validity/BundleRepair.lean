import Reference.Validity.BundleAgreement
import Reference.Validity.BundleCases
import Reference.Validity.FieldCases

/-! A method may use the whole record immediately after the parts are returned exactly if it can recheck the dependent fields. Otherwise the caller can repair the record first. The examples read the changed length from the returned store. -/
namespace Reference.Validity.BundleRepair
open BundleEnd BundleFields RestFrame TupleValues
variable (p : FieldIndices.Rules) (w : World) (view : Store Value → List FieldFreeze.Cell)

-- spec: values.place.tuple values.alias.dependent
theorem whole_use (xs ys : Store Value) :
    (BundleFields.resume p w view).check xs = .ok ys ↔
      FieldClose.close p w (view xs) = .ok ((view xs).map FieldFreeze.erase) ∧ xs = ys := by
  rw [← resumed,Stage.accepts,Stage.accepts]
  exact ⟨fun ⟨a,b⟩ => ⟨⟨a,rfl⟩,b⟩,fun ⟨⟨a,_⟩,b⟩ => ⟨a,b⟩⟩

-- spec: values.place.tuple values.alias.dependent
theorem immediate (e : BundleBorrow.Env) (m : YieldBase.Loan) (types : RestLaw.Types Value)
    (xs : LoanShape.Rows) (s : LoanShape.Source) (req : RestRelease.Request Value) (ys : Store Value) :
    ((lend e m types xs s).thenDo (BundleFields.resume p w view)).check req = .ok ys ↔
      BundleBorrow.Lends e m xs s (LoanErase.original s) ∧
      RestRelease.Releases types (cut e m (LoanErase.original s)) req ys ∧
      FieldClose.close p w (view ys) = .ok ((view ys).map FieldFreeze.erase) := by
  rw [Stage.accepts]
  constructor
  · rintro ⟨x,a,b⟩
    obtain ⟨h,rfl⟩ := (whole_use ..).mp ((Stage.accepts ..).mpr b)
    exact ⟨((boundary ..).mp ((Stage.accepts ..).mpr a)).1,
      ((boundary ..).mp ((Stage.accepts ..).mpr a)).2,h⟩
  · rintro ⟨a,b,c⟩
    exact ⟨_,(Stage.accepts ..).mp ((boundary ..).mpr ⟨a,b⟩),
      (Stage.accepts ..).mp ((resumed ..).mpr c)⟩

open FieldCases BundleCases

-- spec: values.alias.dependent
theorem opened (n : Nat) :
    (BundleFields.stage world .exclusive 2).check (.intact (ring n)) =
      .ok (.opened (FieldFreeze.freeze world (ring n))) ∧
    (BundleFields.stage world .shared 2).check (.intact (ring n)) = .ok (.intact (ring n)) ∧
    (BundleFields.stage world .exclusive 0).check (.intact (ring n)) = .ok (.intact (ring n)) :=
  ⟨rfl,rfl,rfl⟩

-- spec: values.place.tuple values.alias.dependent
def now : Store Value → Nat
  | (_, .runtime n _) :: _ => n
  | _ => 0

-- spec: values.place.tuple values.alias.dependent
def beforeRepair (xs : Store Value) := changed 2 (now xs)

-- spec: values.place.tuple values.alias.dependent
def afterRepair (xs : Store Value) :=
  (beforeRepair xs).set 3
    ⟨inv,.proof 0,expected world ((ring (now xs)).map Prod.snd) inv⟩

-- spec: values.place.tuple values.alias.dependent
theorem reject_stale :
    ((swap localPlace 2 3).thenDo (BundleFields.resume rules world beforeRepair)).check
      (swapAt (home 0) (home 1) 2 3) = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨_,(Stage.accepts ..).mp (swapped 2 3),?_⟩
  rintro ⟨o,a⟩
  have h := ((whole_use ..).mp ((Stage.accepts ..).mpr a)).1
  change FieldClose.close rules world (changed 2 3) = _ at h
  rw [stale_field] at h
  cases h

-- spec: values.place.tuple values.alias.dependent
theorem accept_repair :
    ((swap localPlace 2 3).thenDo (BundleFields.resume rules world afterRepair)).check
      (swapAt (home 0) (home 1) 2 3) = .ok [(home 0,data 3),(home 1,data 2)] := by
  rw [Stage.accepts]
  exact ⟨_,(Stage.accepts ..).mp (swapped 2 3),
    (Stage.accepts ..).mp ((resumed ..).mpr (repaired 2 3))⟩

end Reference.Validity.BundleRepair
