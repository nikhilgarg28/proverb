import Reference.FinishCore
import Reference.FinishFixtures
import Reference.FinishImport
namespace Reference.Shared.Sample

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

abbrev task (p : Input) := program logic search p

def File : List Input → Prop
  | [] => True
  | p::ps => (task p).Ready ∧ File ps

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

open Lean Meta Elab Tactic in
partial def proveFile : TacticM Unit := do
  unless (← getGoals).isEmpty do
    let goal ← getMainGoal
    let rest := (← getGoals).drop 1
    setGoals [goal]
    let type ← instantiateMVars (← goal.getType)
    let trace ← IO.getEnv "PROVERB_TRACE_CERTIFICATE"
    if let some path := trace then
      let out ← IO.FS.Handle.mk path .append
      out.putStrLn s!"evidence: {type.getAppFn.constName?}"
      out.flush
    if type.isAppOf ``Proverb.CoreSpec.FnChecks then
      evalTactic (← `(tactic| coreSteps))
    else
      evalTactic (← `(tactic| nextEvidence))
    setGoals ((← getGoals) ++ rest)
    proveFile

open Lean Elab Tactic in
elab "deriveFile" : tactic => do
  -- Generated constructor applications have no source locations of their
  -- own. Retain the outer tactic's info without saving every intermediate goal.
  let enabled := (← getInfoState).enabled
  modifyInfoState fun s => {s with enabled := false}
  try proveFile
  finally modifyInfoState fun s => {s with enabled}

open Lean in
elab "compilerFixture% " path:str index:num : term => do
  let input ← Elab.Term.elabTerm (← `(include_str $path)) none
  let .lit (.strVal text) := input | throwError "expected compiler trees"
  let parsed := do
    let j ← Json.parse text
    let kinds ← j.getObjValAs? (Array String) "kinds"
    let tokens ← j.getObjValAs? (Array Bool) "tokens"
    let cases ← (← j.getObjVal? "cases").getArr?
    let some chosen := cases[index.getNat]? | throw "missing case"
    JsonInput.isolated kinds tokens chosen
  match parsed with
  | .ok inputs => return toExpr inputs
  | .error why => throwError "{path.getString}, case {index.getNat}: {why}"

def AcceptedFile : List Input → Prop
  | [] => True
  | p :: ps =>
    (match (task p).result with
    | .accept _ => True
    | _ => False) ∧ AcceptedFile ps

macro "agreementWitness " name:ident " from " ps:term : command =>
  `(theorem $name : AcceptedFile $ps ∧ File $ps := by deriveFile)

structure Case where
  name : String
  inputs : List Input
  status : Status
  checked : File inputs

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
  Work.derive (File.ready c.checked m) allRules

theorem Case.traceKnockout (c : Case) (m : p ∈ c.inputs) (hit : tag ∈ (task p).used) :
    ∃ n, n.rule = tag ∧ Work.Walk (withoutRule tag) (task p) (.unspecified n (.disabled tag)) ∧
      ∀ r, Work.Walk (withoutRule tag) (task p) r → r = .unspecified n (.disabled tag) := by
  obtain ⟨n,eq,w⟩ := Work.remove_one (File.ready c.checked m) hit
  exact ⟨n,eq,w,fun _ q => Work.unique q w⟩

end Reference.Shared.Sample
