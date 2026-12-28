import Reference.Validity.GeneratedRun
import Reference.Validity.DecisionEquation

/-! The public interface is checked against the generated body.
The body equation requires separate opening authority. The public
call theorem needs only the signature and the caller's evidence. -/
namespace Reference.Validity.GeneratedExport
open GeneratedBody GeneratedPlan GeneratedRun DecisionCall DecisionHeader DecisionFact
open CallTree RecursiveCall

variable {n k : Nat} {X V B : Type} {arg : X → Fin n → V} {edge : Invokes X}
    {s : Source n} (m : Model s edge)
    (input : {method : Method arg edge // Projection s B method})
    (out : Output arg edge × Answer m)

-- spec: logic.decide.fn
theorem published (ok : generate m input = .ok out) (e : Facts) (code : Code) :
    select e (some out.1.signature) = .ok code ↔
      CanCall s.owner e ∧ code = .generated s.owner.name :=
  public_call _ _ _ ((GeneratedPlan.checked ..).mpr ((generated ..).mp ok).1) e code

-- spec: logic.decide.fn logic.decide.decider
theorem instantiate (ok : generate m input = .ok out) (env : Meaning X)
    (premise : env.facts = m.facts) (claim : env.claim s.owner.name = m.claim)
    (definition : ∀ x a, env.value (.generated s.owner.name) x = out.2 x a) :
    Correct env out.1.signature := by
  obtain ⟨plan,law⟩ := (generated ..).mp ok
  rw [plan.2.1]
  intro x yes
  change env.value (.generated s.owner.name) x = true ↔ env.claim s.owner.name x
  have valid : Allowed m x := by
    unfold Allowed
    rw [← premise]
    exact ⟨yes.1,yes.2.1⟩
  rw [definition x valid,claim,law x valid]

-- spec: logic.decide.fn logic.decide.known
theorem open_once (ok : generate m input = .ok out) (x : X) (a : Allowed m x) :
    ∃ checked : DecisionInput.Checked (context s) [] s.body,
      out.2 x a = (DecisionRun.run (m.operands x a
        (fun y _ b => ⟨out.2 y b,((generated ..).mp ok).2 y b⟩)) checked).result := by
  unfold generate at ok
  split at ok
  · contradiction
  · rename_i p h
    cases ok
    exact ⟨_,equation m ((DecisionInput.checked ..).mpr ⟨_,GeneratedPlan.selected _ _ _ h⟩)
      (terminates _ _ _ h input.property) x a⟩

-- spec: logic.decide.fn logic.decide.computes
def register (g : DeciderReach.Graph k) (root : Fin k) :
    Except (Sum (DeciderSignature.Problem k) GeneratedPlan.Error)
      (Output arg edge × Answer m) :=
  match DeciderSignature.admit (DeciderSignature.summarize g root) with
  | .error fault => .error (.inl fault)
  | .ok () => (generate m input).mapError Sum.inr

-- spec: logic.decide.fn logic.decide.computes
theorem safe (g : DeciderReach.Graph k) (root : Fin k) :
    register m input g root = .ok out ↔
    (¬ DeciderReach.Reaches g .classical root ∧ ¬ DeciderReach.Reaches g .choose root) ∧
      GeneratedRun.Valid m input out := by
  rw [← DeciderSignature.safe,← generated,register]
  cases DeciderSignature.admit (DeciderSignature.summarize g root) <;>
    cases generate m input <;> simp [Except.mapError]

-- spec: logic.decide.fn logic.decide.computes
def Rejected (g : DeciderReach.Graph k) (root : Fin k) :
    Sum (DeciderSignature.Problem k) GeneratedPlan.Error → Prop
  | .inl fault =>
    let summary := DeciderSignature.summarize g root
    (fault.cause = .classical ∧ summary.classical = some fault.chain) ∨
      (fault.cause = .choose ∧ summary.classical = none ∧ summary.choose = some fault.chain)
  | .inr err =>
    (¬ DeciderReach.Reaches g .classical root ∧ ¬ DeciderReach.Reaches g .choose root) ∧
      Denied input.val s err

-- spec: logic.decide.fn logic.decide.computes
theorem rejected (g : DeciderReach.Graph k) (root : Fin k)
    (e : Sum (DeciderSignature.Problem k) GeneratedPlan.Error) :
    register m input g root = .error e ↔ Rejected input g root e := by
  cases e with
  | inl fault =>
    simp only [register,Rejected,← DeciderSignature.errors]
    cases DeciderSignature.admit (DeciderSignature.summarize g root) <;>
      cases generate m input <;> simp [Except.mapError]
  | inr err =>
    rw [register,Rejected,← DeciderSignature.safe,← GeneratedRun.denied m]
    cases DeciderSignature.admit (DeciderSignature.summarize g root) <;>
      cases generate m input <;> simp [Except.mapError]

-- spec: logic.decide.fn logic.decide.computes
def stage (g : DeciderReach.Graph k) :
    Stage (Fin k) (Output arg edge × Answer m)
      (Sum (DeciderSignature.Problem k) GeneratedPlan.Error) :=
  ⟨fun root o =>
    (¬ DeciderReach.Reaches g .classical root ∧ ¬ DeciderReach.Reaches g .choose root) ∧
      GeneratedRun.Valid m input o,
    Rejected input g,register m input g,fun root o => safe m input o g root,rejected m input g⟩

end Reference.Validity.GeneratedExport
