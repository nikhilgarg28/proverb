import Reference.Validity.LawReview
import Reference.Validity.CheckedRecursion
import Reference.Validity.NestedCases
import Reference.Validity.CheckedCases

/-! Substitute the existing self-recursion judgment at the declaration
boundary. A default remains a job if it has no client. Runtime reachability
cannot discharge a missing termination proof. -/
namespace Reference.Validity.LawRecursion
open LawTarget LawGraph LawAdmission LawReview
open CheckedRecursion (Problem verify Total)
open CallTree

variable {B X V : Type} {n : Nat}

-- spec: core.check.generic-logic logic.fn.total
def stage (calls : Nat → Problem X V n) : Stage Nat Unit Unit :=
  Stage.ofDecision (fun d => verify (calls d)) (fun d _ => Total (calls d))
    (fun d _ => CheckedRecursion.verified (calls d))

-- spec: core.check.generic-logic logic.fn.total
theorem terminating (kernel : Stage Nat Unit Unit) (calls : Nat → Problem X V n)
    (q : Plan) (k : Key) (member : k ∈ q.keys)
    (ok : review ⟨kernel,stage calls⟩ q = .ok true)
    (project : let c := calls k.decl
               c.method = .inferred →
                 ∃ tree : X → Fin n → Tree B, Projects c.header (c.first :: c.rest) c.run tree) :
    let c := calls k.decl
    WellFounded (Next (c.first :: c.rest) c.run) := by
  have yes : Total (calls k.decl) := (untouched _ _ _ member ok).2
  obtain ⟨basis,valid⟩ := yes
  exact RecursiveCall.founded _ _ _ _ basis ((RecursiveCall.decided ..).mpr valid) project

-- spec: core.check.generic-logic logic.fn.total
def single : Plan :=
  ⟨⟨fun _ _ => none,fun _ _ => .parameter⟩,[⟨7,[0]⟩],fun _ => [.recursive]⟩

-- spec: core.check.generic-logic logic.fn.total
def problem (path : List Smaller.Step) : Problem (List Nat) (List Nat) 1 :=
  ⟨fun x _ => x,fun site a b => site = 0 ∧
    (if path.isEmpty then a = b else ∃ h, a = h :: b),NestedCases.lists 1,
    NestedCases.one path,[],.inferred⟩

-- spec: core.check.generic-logic logic.fn.total
def test (path : List Smaller.Step) : Checks :=
  ⟨CheckedCases.gate fun _ => true,stage fun _ => problem path⟩

-- spec: core.check.generic-logic logic.fn.total
theorem unchanged :
    review (test []) single = .ok false ∧
    review (test [NestedCases.tail]) single = .ok true := ⟨rfl,rfl⟩

-- spec: core.check.generic-logic
theorem finite :
    let runtimeInstances : List Nat := []
    (∀ i ∈ runtimeInstances, (test []).totality.valid i ()) ∧
    review (test []) single = .ok false := ⟨by simp,rfl⟩

end Reference.Validity.LawRecursion
