import Reference.Validity.BundleEnd
import Reference.Validity.RestDependent

/-! A mutable alias opens exactly the ancestors opened by a mutable argument. Repeated access to an already open parent keeps its saved types. At the next whole use the ordinary close judgment checks those types against current sibling values. -/
namespace Reference.Validity.BundleFields
open FieldFreeze FieldOpening YieldBase

-- spec: values.alias.dependent
def action : Loan → Action
  | .exclusive => .exclusive
  | .shared => .shared

-- spec: values.alias.dependent
def bindAt (w : TupleValues.World) (m : Loan) (i : Nat) : Result → Result
  | .opened ys => .opened ys
  | .intact xs => enter w (action m) i xs

-- spec: values.alias.dependent
inductive Binds (w : TupleValues.World) (m : Loan) (i : Nat) : Result → Result → Prop where
  | saved : Binds w m i (.opened ys) (.opened ys)
  | first : FieldFreeze.Valid w (action m) i xs r → Binds w m i (.intact xs) r

-- spec: values.alias.dependent
theorem bound (w : TupleValues.World) (m : Loan) (i : Nat) (s r : Result) :
    bindAt w m i s = r ↔ Binds w m i s r := by
  constructor
  · rintro rfl
    cases s with
    | opened => exact .saved
    | intact => exact .first ((entered ..).mp rfl)
  · intro h
    cases h with
    | saved => rfl
    | first p => exact (entered ..).mpr p

-- spec: values.alias.dependent
def stage (w : TupleValues.World) (m : Loan) (i : Nat) : Stage Result Result Unit where
  valid := Binds w m i
  check r := .ok (bindAt w m i r)
  rejects _ _ := False
  accepts _ _ := by rw [Except.ok.injEq,bound]
  errors _ _ := by simp

-- spec: values.alias.dependent
theorem equivalent (w : TupleValues.World) (i : Nat) (xs : Whole) :
    (stage w .exclusive i).check (.intact xs) = (FieldFreeze.stage w .exclusive i).check xs ∧
    (stage w .exclusive i).check (.intact xs) = (FieldFreeze.stage w .assign i).check xs :=
  ⟨rfl,rfl⟩

-- spec: values.alias.dependent
theorem precise (w : TupleValues.World) (i : Nat) (xs : Whole) :
    (stage w .exclusive i).check (.intact xs) = .ok (.opened (freeze w xs)) ↔
      Mentions (level xs i) := by
  change Except.ok (ε := Unit) (enter w .exclusive i xs) = _ ↔ _
  rw [Except.ok.injEq]
  unfold enter
  rw [← mentioned,required]
  split <;> simp_all

-- spec: values.alias.dependent
theorem fixed (w : TupleValues.World) (xs : Whole) (i : Nat)
    (h : Mentions (level xs i)) (m : Loan) (j : Nat) :
    ((stage w .exclusive i).thenDo (stage w m j)).check (.intact xs) =
      .ok (.opened (freeze w xs)) := by
  rw [Stage.accepts]; exact ⟨_,(Stage.accepts ..).mp ((precise ..).mpr h),.saved⟩

-- spec: values.alias.dependent
theorem ancestor (pre post : List Level) (l : Level) :
    (path (action .exclusive) (pre ++ l :: post))[pre.length]? = some true ↔
    Mentions l := nested ..

open RestFrame RestLaw TupleValues

variable (p : FieldIndices.Rules) (w : World) (view : Store Value → List Cell)

-- spec: values.place.tuple values.alias.dependent
def parent : Parent Value :=
  ⟨0,fun xs => FieldClose.Ready p w (view xs),fun _ => True,fun _ => True⟩

-- spec: values.place.tuple values.alias.dependent
def verify := RestTypes.require (V := RestFrame.Address × Value)
  (fun xs => (FieldClose.report p w (view xs)).isEmpty)

-- spec: values.place.tuple values.alias.dependent
theorem checks (xs : Store Value) :
    (verify p w view).valid xs () ↔ BundleEnd.RestoredAll [parent p w view] xs := by
  change (FieldClose.report p w (view xs)).isEmpty = true ↔ _
  simp [BundleEnd.RestoredAll,Restored,parent,FieldClose.ready]

-- spec: values.place.tuple values.alias.dependent
def resume := BundleEnd.resume [parent p w view] (verify p w view) (checks p w view)

-- spec: values.place.tuple values.alias.dependent
theorem resumed (xs : Store Value) :
    (resume p w view).check xs = .ok xs ↔
      FieldClose.close p w (view xs) = .ok ((view xs).map FieldFreeze.erase) := by
  rw [Stage.accepts,FieldClose.closed]
  change BundleEnd.RestoredAll _ _ ∧ _ ↔ _
  simp [BundleEnd.RestoredAll,Restored,parent]

end Reference.Validity.BundleFields
