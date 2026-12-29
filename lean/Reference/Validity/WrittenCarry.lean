import Reference.Validity.WrittenBridge
import Reference.Validity.CarryGate

/-! The ordinary fact is queried on the control tree. The kept
bindings are checked on the incoming stores, even on a query with
no back edges. Neither result can discharge the other obligation. -/
namespace Reference.Validity.WrittenCarry
open WrittenStatus CarryParameter CarryGate JoinFactFresh LoopExitBindings

variable {K V : Type} (p : K → Fact)

-- spec: elab.loop.writes logic.kept.loop
def inspect (z : Query × Input K V) : Except Error (Status × List K) := do
  let keys ← select p z.2
  return (assess z.1,keys)

-- spec: elab.loop.writes logic.kept.loop
def Accepted (z : Query × Input K V) (out : Status × List K) :=
  Valid z.1 out.1 ∧ Entry p z.2 ∧ Back p z.2 ∧ out.2 = required z.2

-- spec: elab.loop.writes logic.kept.loop
theorem accepted (z : Query × Input K V) (out : Status × List K) :
    inspect p z = .ok out ↔ Accepted p z out := by
  rcases out with ⟨s,ks⟩
  simp only [Accepted,← assessed,← selected,inspect]
  cases select p z.2 <;> simp [bind,Except.bind,pure,Except.pure]

-- spec: elab.loop.writes logic.kept.loop
theorem rejected_at (z : Query × Input K V) (e : Error) :
    inspect p z = .error e ↔ Rejected p z.2 e := by
  rw [← rejected,inspect]
  cases select p z.2 <;> simp [bind,Except.bind,pure,Except.pure]

-- spec: elab.loop.writes logic.kept.loop
def stage : Stage (Query × Input K V) (Status × List K) Error :=
  ⟨Accepted p,fun z => Rejected p z.2,inspect p,accepted p,rejected_at p⟩

-- spec: elab.loop.writes logic.kept.loop
theorem always (q : Query) (i : Input K V) (k : K) (m : k ∈ i.bindings)
    (edge : a ∈ i.edges) (write : a.assigns k = true) (bad : ¬ Fits p k i.entry) :
    inspect p (q,i) = .error .entryMismatch :=
  (rejected_at ..).mpr (fun h => bad (h k m ⟨a,edge,write⟩))

end Reference.Validity.WrittenCarry
