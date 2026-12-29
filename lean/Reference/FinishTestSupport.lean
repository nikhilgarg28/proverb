import Reference.FinishCore
import Reference.FinishFixtures
namespace Reference.Shared.Sample

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

abbrev task (p : Input) := program logic search p

def File : List Input → Prop
  | [] => True
  | p::ps => (task p).Ready ∧ File ps

def verdict (ps : List Input) : Status :=
  ps.findSome? fun p => status (task p).result

def Verdict (ps : List Input) (r : Status) := File ps ∧ verdict ps = r

-- Use kernel reduction for long chains of continuations. Generate only
-- introductions and reflexivity here. The kernel checks those terms,
-- and coreSteps still has to construct the entire chapter 13 derivation.
open Lean Meta Elab Tactic in
elab "nextEvidence" : tactic => withMainContext do
  let g ← getMainGoal
  let type ← instantiateMVars (← g.getType)
  if type.isAppOf ``Proverb.CoreSpec.FnChecks then failure
  let .ok t := Kernel.whnf (← getEnv) (← getLCtx) type | throwError "cannot reduce rule evidence"
  if let some (_,lhs,rhs) := t.eq? then
    let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs
      | throwError "hole evidence does not check"
    g.assign (← mkEqRefl lhs)
    replaceMainGoal []
  else if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    replaceMainGoal []
  else
    unless t.isAppOfArity ``And 2 do throwError "unexpected obligation {t.getAppFn}"
    let a := t.appFn!.appArg!
    let b := t.appArg!
    let x ← mkFreshExprSyntheticOpaqueMVar a
    let y ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b x y)
    replaceMainGoal [x.mvarId!,y.mvarId!]

macro "deriveFile" : tactic => `(tactic| (
  apply And.intro
  · repeat' first | nextEvidence | coreSteps
  · decide +kernel))

structure Case where
  name : String
  inputs : List Input
  status : Status
  checked : Verdict inputs status

macro "witness " name:ident " from " ps:term " expect " v:term : command => do
  let input := Lean.mkIdent (name.getId ++ `inputs)
  let label := Lean.Syntax.mkStrLit name.getId.toString
  `(section
    def $input := $ps
    def $name : Case := ⟨$label, $input, $v, by deriveFile⟩
    end)


theorem File.ready {p : Input} {ps : List Input} (h : File ps) (m : p ∈ ps) :
    (task p).Ready := by
  induction ps with
  | nil => cases m
  | cons a as ih =>
    rw [File] at h
    rcases List.mem_cons.mp m with rfl | t
    · exact h.1
    · exact ih h.2 t

theorem Case.derivation (c : Case) (m : p ∈ c.inputs) :
    Pipeline logic search allRules p (task p).result :=
  Work.derive (File.ready c.checked.1 m) allRules

theorem Case.traceKnockout (c : Case) (m : p ∈ c.inputs) (hit : tag ∈ (task p).used) :
    ∃ n, n.rule = tag ∧ Work.Walk (withoutRule tag) (task p) (.unspecified n (.disabled tag)) ∧
      ∀ r, Work.Walk (withoutRule tag) (task p) r → r = .unspecified n (.disabled tag) := by
  obtain ⟨n,eq,w⟩ := Work.remove_one (File.ready c.checked.1 m) hit
  exact ⟨n,eq,w,fun _ q => Work.unique q w⟩

end Reference.Shared.Sample
