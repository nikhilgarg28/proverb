import Reference.Validity.CheckedUse
import Reference.Validity.RecursiveCall

/-! Instantiate the totality premise for a component consisting of
one self-recursive definition. Call extraction and projection onto
the invocation semantics are the inputs of the existing call rule. -/
namespace Reference.Validity.CheckedRecursion
open CheckedBody Smaller StructuralCalls CallTree CallMeasure RecursiveCall

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
structure Problem (X V : Type) (n : Nat) where
  arg : X → Fin n → V
  run : Invokes X
  header : Header n
  first : Call n
  rest : List (Call n)
  method : Method arg run

variable {B X V : Type} {n : Nat}

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
def verify (q : Problem X V n) : Except Unit Unit :=
  match decideCalls q.header q.first q.rest q.method with
  | .ok _ => .ok ()
  | .error _ => .error ()

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
def Total (q : Problem X V n) :=
  ∃ basis, Permitted q.header (q.first :: q.rest) q.method basis

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
theorem verified (q : Problem X V n) : verify q = .ok () ↔ Total q := by
  simp only [verify,Total,← decided]
  cases decideCalls q.header q.first q.rest q.method <;> simp

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
def stage (calls : Declaration → Problem X V n) : Stage Declaration Unit Unit :=
  Stage.ofDecision (fun d => verify (calls d)) (fun d _ => Total (calls d))
    (fun d _ => verified (calls d))

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
theorem required (p : Rules) (calls : Declaration → Problem X V n)
    (d : Declaration) (no : ¬ Total (calls d)) :
    release {p with totality := stage calls} d = .error () := by
  apply (denied ..).mpr
  rintro ⟨_,_,_,ok,_⟩
  exact no ok

-- spec: logic.unfold.checked logic.fn.total core.check.generic-logic
theorem terminating (p : Rules) (calls : Declaration → Problem X V n)
    (c : OpeningAccess.Caller) (i : CheckedUse.Input) (o : OpeningRecord.Receipt)
    (ok : CheckedUse.openAt {p with totality := stage calls} c i = .ok o)
    (projection : let q := calls i.declaration
                  q.method = .inferred →
                    ∃ tree : X → Fin n → Tree B, Projects q.header (q.first :: q.rest) q.run tree) :
    let q := calls i.declaration
    WellFounded (Next (q.first :: q.rest) q.run) := by
  obtain ⟨_,_,_,_,checks,_⟩ := CheckedUse.generated _ _ _ _ ok
  have yes : Total (calls i.declaration) := checks.2.1
  obtain ⟨basis,valid⟩ := yes
  exact RecursiveCall.founded _ _ _ _ basis ((decided ..).mpr valid) projection

end Reference.Validity.CheckedRecursion
