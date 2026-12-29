import Reference.Validity.GeneratedBody

/-! Check the written definition before synthesizing the boolean body.
A failure of the source decrease proof is P0312. A cycle introduced
separately by decision lookup belongs to the P0326 check. -/
namespace Reference.Validity.GeneratedPlan
open GeneratedBody DecisionHeader DecisionRecursion CallTree RecursiveCall
variable {n : Nat} {X V B : Type} {arg : X → Fin n → V} {edge : Invokes X}

-- spec: logic.decide.fn
structure Output (arg : X → Fin n → V) (edge : Invokes X) where
  signature : Signature
  method : Method arg edge
  recursion : Plan n
  program : DecisionScan.Program

-- spec: logic.decide.fn
inductive Error where
  | placement
  | P0312
  | body (err : DecisionScan.Error)

variable (method : Method arg edge) (s : Source n)

-- spec: logic.decide.fn
def check : Except Error (Output arg edge) :=
  if permitted s.owner then
    match schedule s.parameters .body method (calls s) with
    | .error _ => .error .P0312
    | .ok plan =>
      match DecisionScan.compile (context s) [] s.body with
      | .error e => .error (.body e)
      | .ok program => .ok ⟨publish s.owner,method,plan,program⟩
  else .error .placement

-- spec: logic.decide.fn
def Valid (out : Output arg edge) :=
  Eligible s.owner ∧
  out.signature = ⟨s.owner.name,s.owner.parameters,s.owner.needs,s.owner.bounds,
    .generated s.owner.name,[]⟩ ∧
  out.method = method ∧
  DecisionRecursion.Valid s.parameters .body method (calls s) out.recursion ∧
  out.program.source = s.body ∧
  DecisionScan.Plan (context s) (DecisionForm.requests [] s.body) out.program.decisions

-- spec: logic.decide.fn
theorem checked (out : Output arg edge) :
    check method s = .ok out ↔ Valid method s out := by
  cases out
  simp only [check,Valid,← placement,← scheduled,← DecisionScan.compiled]
  split
  · rename_i yes
    rw [yes]
    cases schedule s.parameters .body method (calls s) <;>
      cases DecisionScan.compile (context s) [] s.body <;> simp [publish,project,eq_comm]
  · rename_i no; simp [no]

-- spec: logic.decide.fn
def Denied : Error → Prop
  | .placement => ¬ Eligible s.owner
  | .P0312 => Eligible s.owner ∧ Circular s.parameters .body method (calls s)
  | .body e => Eligible s.owner ∧
      (∃ p, DecisionRecursion.Valid s.parameters .body method (calls s) p) ∧
      DecisionScan.Rejects (context s) (DecisionForm.requests [] s.body) e

-- spec: logic.decide.fn
theorem denied (e : Error) : check method s = .error e ↔ Denied method s e := by
  cases e <;> simp only [check,Denied,← placement,← circular,← scheduled,← DecisionScan.diagnostic]
  all_goals
    cases p : permitted s.owner <;>
      cases schedule s.parameters .body method (calls s) with
      | error err => cases err; simp
      | ok => cases DecisionScan.compile (context s) [] s.body <;> simp

-- spec: logic.decide.fn
def stage : Stage (Source n) (Output arg edge) Error :=
  ⟨Valid method,Denied method,check method,checked method,denied method⟩

variable (out : Output arg edge)

-- spec: logic.decide.fn logic.fn.total
theorem inherited (ok : check method s = .ok out) :
    out.recursion.calls = calls s ∧ out.method = method ∧ out.recursion.target = .body := by
  obtain ⟨_,_,m,recursion,_⟩ := (checked ..).mp ok
  cases h : calls s with
  | nil => rw [h,DecisionRecursion.Valid] at recursion; simp [recursion,m]
  | cons c cs =>
    rw [h,DecisionRecursion.Valid] at recursion
    obtain ⟨_,_,eq⟩ := recursion
    simp [eq,m]

-- spec: logic.decide.fn logic.fn.total logic.decide.itself
theorem terminates (ok : check method s = .ok out)
    (model : method = .inferred →
      ∃ tree : X → Fin n → Tree B, Projects (header s.parameters .body) (calls s) edge tree) :
    WellFounded (Next (calls s) edge) := by
  have recOK := ((checked ..).mp ok).2.2.2.1
  cases h : calls s with
  | nil =>
    exact ⟨fun _ => .intro _ fun _ step => by obtain ⟨_,mem,_⟩ := step; contradiction⟩
  | cons c cs =>
    rw [h,DecisionRecursion.Valid] at recOK
    obtain ⟨basis,permitted,_⟩ := recOK
    rw [h] at model
    exact RecursiveCall.founded _ c cs method basis ((decided ..).mpr permitted) model

-- spec: logic.decide.fn logic.decide.forms
theorem selected (ok : check method s = .ok out) :
    DecisionScan.compile (context s) [] s.body = .ok out.program :=
  (DecisionScan.compiled ..).mpr ((checked ..).mp ok).2.2.2.2

-- spec: logic.decide.fn
theorem public_call (ok : check method s = .ok out) (e : DecisionCall.Facts) (k : Code) :
    DecisionCall.select e (some out.signature) = .ok k ↔
      DecisionCall.CanCall s.owner e ∧ k = .generated s.owner.name := by
  rw [((checked ..).mp ok).2.1]
  exact DecisionCall.generated_call ..

end Reference.Validity.GeneratedPlan
