import Reference.Validity.DetermineSignature
import Reference.Validity.PermissionPlan

/-! Compose determination with implicit lookup. The translation to
requests normalizes the specialized types and retains the call's
explicit places. Any such translation works. Neither the expected
result nor the lookup inventory is an input to specialization. -/
namespace Reference.Validity.DeterminePlan
open DetermineTree DetermineInputs DetermineAgreement DetermineSignature PermissionPlan

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find
structure Site where
  call : Call
  expected : Option (Term Nat)
  context : Context
  prior : List Use

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find
structure Planned where
  signature : Output
  uses : List Use

variable (proof : Holes) (lower : Call → Output → List Entry)

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find
def Valid (s : Site) (o : Planned) :=
  DetermineSignature.Valid proof s.call o.signature ∧
  let es := lower s.call o.signature
  Fills s.context (reserved es ++ s.prior) es o.uses

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find
def run (s : Site) : Except (Sum Unit Unit) Planned := do
  let o ← (DetermineSignature.run proof s.call).mapError Sum.inl
  let es := lower s.call o
  let us ← (PermissionPlan.fill s.context (reserved es ++ s.prior) es).mapError Sum.inr
  return ⟨o,us⟩

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find
theorem ran (s : Site) (o : Planned) : run proof lower s = .ok o ↔ Valid proof lower s o := by
  cases o
  simp only [run,bind_ok,observed_ok,DetermineSignature.ran,PermissionPlan.filled,
    pure,Except.pure,Except.ok.injEq,Planned.mk.injEq,Valid]
  constructor
  · rintro ⟨_,a,_,b,rfl,rfl⟩; exact ⟨a,b⟩
  · exact fun ⟨a,b⟩ => ⟨_,a,_,b,rfl,rfl⟩

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find
def stage := Stage.ofDecision (run proof lower) (Valid proof lower) (ran proof lower)

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find perm.find
theorem independent {s t : Site} {a b : Planned} {other : Holes}
    (inputs : s.call = t.call) (l : Valid proof lower s a) (r : Valid other lower t b) :
    a.signature = b.signature ∧ lower s.call a.signature = lower t.call b.signature := by
  have first := l.1
  rw [inputs] at first
  have eq := DetermineSignature.unique first r.1
  exact ⟨eq,by rw [eq,inputs]⟩

-- spec: fn.contract.determined fn.contract.determined.gives fn.contract.find perm.find
theorem before_search (s : Site) (bad : ¬ ∃ out, DetermineSignature.Valid proof s.call out) :
    run proof lower s = .error (.inl ()) := by
  unfold run
  cases h : DetermineSignature.run proof s.call with
  | error => rfl
  | ok o => exact (bad ⟨o,(DetermineSignature.ran ..).mp h⟩).elim

-- spec: fn.contract.determined fn.contract.determined.gives
theorem expected (s : Site) (t : Option (Term Nat)) :
    run proof lower { s with expected := t } = run proof lower s := rfl

end Reference.Validity.DeterminePlan
