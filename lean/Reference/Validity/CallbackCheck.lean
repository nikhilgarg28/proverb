import Reference.Validity.CallbackPass

/-! Discharge a complete, specialized set of obligations. The ordinary
checker of values, proofs, modes and place conflicts is a parameter
on the whole frame. It may return evidence. The pointwise instance
below is useful when place checks have already been discharged. -/
namespace Reference.Validity.CallbackCheck
open CallbackSpecialize
open SignatureValues (Outer Operand)
open CallbackScope (Signature)

variable {A E : Type} (judge : Stage Frame A E) (e : Outer)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def stage (s : Signature) := (CallbackSpecialize.stage e s).thenDo judge

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem checked (s : Signature) (v : Values) (out : A) :
    (stage judge e s).check v = .ok out ↔
      ∃ f, Valid e s v f ∧ judge.valid f out := Stage.accepts ..

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def reversed (s : Signature) (v : Values) : Except (Sum Unit E) A := do
  let f ← (together e s v).mapError Sum.inl
  (judge.check f).mapError Sum.inr

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem identical (h : CallbackScope.Valid c x s) (v : Values) :
    (stage judge e s).check v = reversed judge e s v := by
  simp only [stage,CallbackSpecialize.stage,Stage.thenDo,Stage.ofDecision,reversed,← agree e h]
  cases call e s v with
  | error => rfl
  | ok f =>
    simp only [Except.mapError,bind,Except.bind]
    cases judge.check f <;> rfl

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def pipeline (c : CallbackScope.Context) (v : Values) :=
  (CallbackSpecialize.pipeline e c v).thenDo judge

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem from_source (c : CallbackScope.Context) (v : Values) (x : BarSyntax.Bars) (out : A) :
    (pipeline judge e c v).check x = .ok out ↔
      ∃ f, (∃ s, (CallbackScope.pipeline c).valid x s ∧ Valid e s v f) ∧ judge.valid f out :=
  Stage.accepts ..

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def all (fits : Operand → Bool) (f : Frame) : Except Unit Frame :=
  if f.args.all fits && f.results.all fits then .ok f else .error ()

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem every (fits : Operand → Bool) (f g : Frame) :
    all fits f = .ok g ↔ (∀ a ∈ f.args ++ f.results, fits a = true) ∧ f = g := by
  simp only [all,guard_success,Bool.and_eq_true,List.all_eq_true,
    List.forall_mem_append,Except.ok.injEq]

-- spec: fn.closure.type fn.closure.generic fn.closure.result
def pointwise (fits : Operand → Bool) := Stage.ofDecision (all fits)
  (fun f g => (∀ a ∈ f.args ++ f.results, fits a = true) ∧ f = g) (every fits)

-- spec: fn.closure.type fn.closure.generic fn.closure.result
theorem failed (fits : Operand → Bool) (h : Valid e s v f)
    (m : a ∈ f.args ++ f.results) (bad : fits a = false) :
    (stage (pointwise fits) e s).check v = .error (.inr ()) := by
  rw [Stage.errors]
  refine ⟨f,h,?_⟩
  change ¬ ∃ g, (∀ a ∈ f.args ++ f.results, fits a = true) ∧ f = g
  rintro ⟨_,p,_⟩; cases bad.symm.trans (p _ m)

end Reference.Validity.CallbackCheck
