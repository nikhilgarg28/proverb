import Reference.Validity.EvidencePrior
import Reference.Validity.GenericAccess

/-! Body availability in a checked component. The ordinary typing
and logical totality judgments are parameters on the actual resolved
declaration. Only the source definition supplies a right side. A
checked declaration's identity is also its dependency-graph key. -/
namespace Reference.Validity.CheckedBody
open NameGrant (Body)

-- spec: logic.unfold.checked
inductive Form where
  | logical (body : Body)
  | runtime
  | permission
  | trustedSignature
  | incomplete

-- spec: logic.unfold.checked
structure Declaration where
  key : Nat
  form : Form

-- spec: logic.unfold.checked core.check.generic-logic
structure Rules where
  typing : Stage Declaration Unit Unit
  totality : Stage Declaration Unit Unit
  prior : Stage Nat Unit Unit
  edges : List StrategyCycle.Edge

-- spec: logic.unfold.checked core.check.generic-logic
def Checks (p : Rules) (d : Declaration) :=
  p.typing.valid d () ∧ p.totality.valid d () ∧ EvidencePrior.Ready p.prior p.edges d.key

-- spec: logic.unfold.checked core.check.generic-logic
def passed (p : Rules) (d : Declaration) :=
  (p.typing.check d).toOption.isSome && (p.totality.check d).toOption.isSome &&
    EvidencePrior.complete p.prior p.edges d.key

-- spec: logic.unfold.checked core.check.generic-logic
theorem checks (p : Rules) (d : Declaration) : passed p d = true ↔ Checks p d := by
  have one (s : Stage Declaration Unit Unit) :
      (s.check d).toOption.isSome = true ↔ s.valid d () := by
    rw [← s.accepts]
    cases s.check d with
    | error => simp [Except.toOption]
    | ok a => cases a; exact iff_of_true rfl rfl
  simp only [passed,Checks,Bool.and_eq_true,one,EvidencePrior.ready,and_assoc]

-- spec: logic.unfold.checked
def release (p : Rules) (d : Declaration) : Except Unit Body :=
  match d.form with
  | .logical b => if passed p d then .ok b else .error ()
  | _ => .error ()

-- spec: logic.unfold.checked
def Valid (p : Rules) (d : Declaration) (b : Body) := d.form = .logical b ∧ Checks p d

-- spec: logic.unfold.checked
theorem accepted (p : Rules) (d : Declaration) (b : Body) :
    release p d = .ok b ↔ Valid p d b := by
  rw [release,Valid,← checks]
  cases d.form <;> cases passed p d <;> simp

-- spec: logic.unfold.checked
theorem denied (p : Rules) (d : Declaration) (u : Unit) :
    release p d = .error u ↔ ¬ ∃ b, Valid p d b := by
  cases u
  simp only [← accepted]
  cases release p d <;> simp

-- spec: logic.unfold.checked
def stage (p : Rules) : Stage Declaration Body Unit :=
  ⟨Valid p,fun d _ => ¬ ∃ b, Valid p d b,release p,accepted p,denied p⟩

-- spec: logic.unfold.checked core.check.generic-logic
theorem prior (p : Rules) (d : Declaration) (b : Body) (ok : release p d = .ok b) :
    p.typing.check d = .ok () ∧ p.totality.check d = .ok () ∧
    ¬ EvidencePrior.Requires p.edges d.key d.key ∧
    ∀ i, EvidencePrior.Requires p.edges d.key i →
      p.prior.check i = .ok () ∧ ¬ EvidenceOrder.Path p.edges i d.key := by
  obtain ⟨_,typed,total,ready⟩ := (accepted ..).mp ok
  exact ⟨(p.typing.accepts ..).mpr typed,(p.totality.accepts ..).mpr total,
    EvidencePrior.safe _ _ _ ((EvidencePrior.ready ..).mpr ready)⟩

-- spec: logic.unfold.checked core.check.generic-logic
theorem blocked (p : Rules) (d : Declaration) (i : Nat)
    (need : EvidencePrior.Requires p.edges d.key i) (fail : p.prior.rejects i ()) :
    release p d = .error () := by
  apply (denied ..).mpr
  rintro ⟨_,_,_,_,_,checked⟩
  exact p.prior.exclusive (checked _ need) fail

-- spec: logic.unfold.checked
theorem nonsources (p : Rules) (k : Nat) :
    release p ⟨k,.runtime⟩ = .error () ∧ release p ⟨k,.permission⟩ = .error () ∧
    release p ⟨k,.trustedSignature⟩ = .error () ∧ release p ⟨k,.incomplete⟩ = .error () :=
  ⟨rfl,rfl,rfl,rfl⟩

end Reference.Validity.CheckedBody
