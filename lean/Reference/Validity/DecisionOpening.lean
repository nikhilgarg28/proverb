import Reference.Validity.GeneratedExport
import Reference.Validity.NamedDecision

/-! One occurrence after ordinary access and application checks.
The instance key includes type arguments and captured argument versions.
A strategy supplies one permitted name. An explicit opening already
has permission for the specified application. The returned body is
the immediate decision plan, with recursive calls still present. -/
namespace Reference.Validity.DecisionOpening
open DecisionHeader DecisionScan DecisionForm DecisionCall DecisionInput DecisionFact

-- spec: logic.decide.known logic.strategy.equation
inductive Recursion where
  | direct
  | structural (knownConstructor : Bool)
  | measured

-- spec: logic.decide.known logic.decide.fn
structure Application where
  signature : Signature
  instanceKey : Nat
  recursion : Recursion
  resolve : Resolve
  scope : Scope
  body : Form

-- spec: logic.decide.known logic.strategy.equation
inductive Access where
  | closed
  | written (owner key : Nat)
  | name (owner : Nat)

-- spec: logic.decide.known logic.strategy.equation
def eligible (a : Application) : Access → Bool
  | .closed => false
  | .written f key => decide (f = a.signature.owner ∧ key = a.instanceKey)
  | .name f => decide (f = a.signature.owner) && match a.recursion with
    | .structural known => known
    | _ => true

-- spec: logic.decide.known logic.strategy.equation
def Gives (a : Application) : Access → Prop
  | .closed => False
  | .written f key => f = a.signature.owner ∧ key = a.instanceKey
  | .name f => f = a.signature.owner ∧ a.recursion ≠ .structural false

-- spec: logic.decide.known logic.strategy.equation
theorem permission (a : Application) (access : Access) :
    eligible a access = true ↔ Gives a access := by
  cases access with
  | name =>
    cases h : a.recursion with
    | structural b => cases b <;> simp [eligible,Gives,h]
    | _ => simp [eligible,Gives,h]
  | _ => simp [eligible,Gives]

-- spec: logic.decide.known logic.decide.fn
structure Output where
  signature : Signature
  instanceKey : Nat
  expansion : Option Program

-- spec: logic.decide.known logic.decide.fn logic.strategy.steps
def rewrite (a : Application) (access : Access) : Output :=
  let expansion := if eligible a access then (compile a.resolve a.scope a.body).toOption else none
  ⟨a.signature,a.instanceKey,expansion⟩

-- spec: logic.decide.known logic.decide.fn logic.strategy.steps
def Valid (a : Application) (access : Access) (out : Output) :=
  out.signature = a.signature ∧ out.instanceKey = a.instanceKey ∧
    match out.expansion with
    | some p => Gives a access ∧ p.source = a.body ∧
        Plan a.resolve (requests a.scope a.body) p.decisions
    | none => ¬ (Gives a access ∧ Checked a.resolve a.scope a.body)

-- spec: logic.decide.known logic.decide.fn logic.strategy.steps
theorem rewritten (a : Application) (access : Access) (out : Output) :
    rewrite a access = out ↔ Valid a access out := by
  rcases out with ⟨s,i,p⟩
  cases p <;> simp only [rewrite,Valid,← permission,← compiled,DecisionInput.checked,Output.mk.injEq]
  all_goals
    cases eligible a access <;> cases compile a.resolve a.scope a.body <;>
      simp [Except.toOption,eq_comm]

-- spec: logic.decide.known logic.decide.fn logic.strategy.steps
def stage (a : Application) : Stage Access Output Empty :=
  ⟨Valid a,fun _ _ => False,fun access => .ok (rewrite a access),
    fun access out => by simp only [Except.ok.injEq,rewritten],fun _ err => nomatch err⟩

-- spec: logic.decide.known logic.decide.fn
theorem hidden (a : Application) : rewrite a .closed = ⟨a.signature,a.instanceKey,none⟩ := rfl

-- spec: logic.decide.known logic.decide.fn.proof
theorem unavailable (a : Application) (access : Access)
    (missing : ¬ Checked a.resolve a.scope a.body) :
    rewrite a access = ⟨a.signature,a.instanceKey,none⟩ :=
  (rewritten ..).mpr ⟨rfl,rfl,fun h => missing h.2⟩

-- spec: logic.decide.known logic.decide.fn logic.decide.fn.proof
theorem law {X : Type} (m : Meaning X) (a : Application)
    (certified : Correct m a.signature) (x : X) (code : Code)
    (call : select (m.facts x) (some a.signature) = .ok code)
    (P : Prop) (term : Term a.resolve a.scope a.body P)
    (opens : m.claim a.signature.owner x ↔ P)
    (access : Access) (p : Program) (eq : (rewrite a access).expansion = some p) :
    ∃ ok : Checked a.resolve a.scope a.body,
      m.value code x = (DecisionRun.run term ok).result := by
  have valid := ((rewritten a access _).mp rfl).2.2
  rw [eq] at valid
  let checked := (DecisionInput.checked ..).mpr ⟨p,(compiled ..).mpr valid.2⟩
  exact ⟨checked,NamedDecision.opening m ⟨a.signature,certified⟩ x code call P opens
    (DecisionRun.run term checked)⟩

-- spec: logic.decide.known logic.strategy.equation
def mode {n : Nat} (plan : DecisionRecursion.Plan n) (known : Bool) : Recursion :=
  match plan.basis with
  | none => .direct
  | some .measure => .measured
  | some (.positions _) => .structural known

-- spec: logic.decide.known logic.decide.fn logic.strategy.equation
theorem generated {n : Nat} {X V : Type} {arg : X → Fin n → V} {edge : CallTree.Invokes X}
    (s : GeneratedBody.Source n) (method : RecursiveCall.Method arg edge)
    (out : GeneratedPlan.Output arg edge) (accepted : GeneratedPlan.check method s = .ok out)
    (key : Nat) (known : Bool) (access : Access) :
    let a : Application :=
      ⟨out.signature,key,mode out.recursion known,GeneratedBody.context s,[],s.body⟩
    (rewrite a access).expansion = some out.program ↔ Gives a access := by
  intro a
  have plan : compile a.resolve a.scope a.body = .ok out.program :=
    GeneratedPlan.selected _ _ _ accepted
  rw [rewrite,← permission]
  cases eligible a access <;> simp [plan,Except.toOption]

end Reference.Validity.DecisionOpening
