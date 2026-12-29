import Reference.Validity.SepHoles

/-! An inhabited instance for examples with known facts. A
term code denotes evidence at the corresponding true goal in
one valuation. This is a model of the interface, not a proof
search procedure for open source programs. -/
namespace Reference.Validity.SepEvidence
open SepPath SepFootprint

variable (v : Valuation) (key : Goal → Nat)

-- spec: core.check.apart values.exclusive.elements
def truth (g : Goal) : Decidable (Holds v g) := by
  cases g <;> unfold Holds <;> infer_instance

-- spec: core.check.apart values.exclusive.elements
def discharge (g : Goal) : Except Unit Nat :=
  letI := truth v g
  if Holds v g then .ok (key g) else .error ()

-- spec: core.check.apart values.exclusive.elements
theorem discharged (g : Goal) (t : Nat) :
    discharge v key g = .ok t ↔ Holds v g ∧ key g = t := by
  unfold discharge
  split <;> simp_all

-- spec: core.check.apart values.exclusive.elements
def solver := Stage.ofDecision (discharge v key)
  (fun g t => Holds v g ∧ key g = t) (discharged v key)

-- spec: core.check.apart values.exclusive.elements
def verify (p : Goal × Nat) : Except Unit Unit :=
  letI := truth v p.1
  if Holds v p.1 ∧ key p.1 = p.2
    then .ok () else .error ()

-- spec: core.check.apart values.exclusive.elements
theorem verified (p : Goal × Nat) (u : Unit) :
    verify v key p = .ok u ↔ Holds v p.1 ∧ key p.1 = p.2 := by
  cases u
  unfold verify
  split <;> simp_all

-- spec: core.check.apart values.exclusive.elements
def kernel := Stage.ofDecision (verify v key)
  (fun p _ => Holds v p.1 ∧ key p.1 = p.2) (verified v key)

-- spec: core.check.apart values.exclusive.elements
theorem sound : SepProof.Correct (kernel v key) v := fun _ _ h => h.1

-- spec: core.check.apart values.exclusive.elements
theorem rechecks : SepHoles.Rechecks (solver v key) (kernel v key) :=
  fun _ _ h => h

end Reference.Validity.SepEvidence
