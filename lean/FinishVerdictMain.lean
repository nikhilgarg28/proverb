import Reference.FinishGenerated

/-! Run shared-stage verdicts on compiler trees without importing the
certificate tactics or their corpus modules. The Core verdict calls the
unproved executable Core checker with the fragment logic oracle. -/
namespace Reference.Shared.VerdictTool
open Lean

inductive Phase where
  | typing | typingValid | source | lower | core | experiment | breakPlan | contradictionPlan

def phaseOf : String → Option Phase
  | "typing" => some .typing
  | "typing-valid" => some .typingValid
  | "source" => some .source
  | "lower" => some .lower
  | "core" => some .core
  | "experiment" => some .experiment
  | "break-plan" => some .breakPlan
  | "contradiction-plan" => some .contradictionPlan
  | _ => none

structure Result where
  status : Status
  used : List String
  checks : List CheckResult
  gapRule : Option String

def collect (w : Work α) (s : Status := status w.result) : Result :=
  let gapRule := match s with
    | some (.gap _) => match w.result with
      | .unspecified n _ => some n.rule
      | _ => none
    | _ => none
  ⟨s,w.used,w.checked,gapRule⟩

open Sample in
def runPhase (phase : Phase) (p : Input) : Result :=
  match phase with
  | .typing => collect ((typing p).run allRules Work.done)
  | .typingValid =>
    let check := Build.stage (TypingCandidate.propose p) (TypingCandidate.check p ·)
    collect (check.run allRules Work.done)
  | .source => collect ((do
      let t ← typing p
      source (logicFor t.world) (sourceRules (logicFor t.world)) t : Build _).run allRules Work.done)
  | .lower => collect (program (logicFor p.world) search p)
  | .core | .experiment | .breakPlan | .contradictionPlan =>
    let w := program (logicFor p.world) search p
    collect w (checkedCore p w)

def verdictJson : Status → String × List String
  | none => ("accept", [])
  | some (.reject r) => ("reject",[r])
  | some (.rejectMany rs) => ("reject",rs)
  | some (.invalidCandidate site why) => ("invalid-candidate",[site,why])
  | some (.gap g) => ("gap",[g])
  | some (.modelError e) => ("model-error",[e])
  | some (.silent part) => ("silent",[part])
  | some (.conflict part a b) => ("conflict",[part,a,b])

def resultFor (phase : Phase) (kinds : Array String) (tokens : Array Bool) (j : Json) :
    Except String Json := do
  let name ← j.getObjValAs? String "name"
  match JsonInput.verdictInput kinds tokens j with
  | .error why =>
    if let .ok ds := JsonInput.logicalProgram kinds tokens j then
      let r := collect ((LogicFunctions.check ds).run allRules Work.done)
      let (verdict,detail) := verdictJson r.status
      return Json.mkObj [("name",toJson name),("verdict",toJson verdict),("detail",toJson detail),
        ("rules",toJson r.used),("gapRules",toJson r.gapRule.toList),("checks",toJson ([] : List Json))]
    let gap := why.startsWith "gap: "
    return Json.mkObj [("name",toJson name),("verdict",toJson (if gap then "gap" else "unsupported")),
      ("detail",toJson [if gap then (why.drop 5).toString else why])]
  | .ok (.inl logical) =>
    let r := collect (logical.check.run allRules Work.done)
    let (verdict,detail) := verdictJson r.status
    return Json.mkObj [("name",toJson name),("verdict",toJson verdict),("detail",toJson detail),
      ("rules",toJson r.used),("gapRules",toJson r.gapRule.toList),("checks",toJson ([] : List Json))]
  | .ok (.inr inputs) =>
    if let .breakPlan := phase then
      return Json.mkObj [("name",toJson name),("split",toJson (inputs.any Sample.hasSplitBreak))]
    if let .contradictionPlan := phase then
      let rejected := inputs.filterMap fun p =>
        match (program Sample.logic Sample.search p).result with
        | .reject node => some (Sample.contradictoryHole p node)
        | _ => none
      return Json.mkObj [("name",toJson name),
        ("contradictory",toJson (!rejected.isEmpty && rejected.all id))]
    if let .experiment := phase then
      let variants := inputs.flatMap Sample.admissionVariants |>.map fun (label, v) =>
        (label,verdictJson (Sample.checkedStatus v))
      let alternates := inputs.flatMap Sample.alternateChecks
      return Json.mkObj [("name",toJson name),("verdict",toJson "experiment"),
        ("detail",toJson (variants,alternates))]
    let results := inputs.map (runPhase phase)
    let statuses := results.filterMap (·.status)
    let errors := statuses.find? fun
      | .modelError _ | .silent _ | .conflict .. => true
      | _ => false
    let rejections := (statuses.flatMap fun
      | .reject rule => [rule]
      | .rejectMany rules => rules
      | _ => []).eraseDups
    let invalid := statuses.find? fun | .invalidCandidate .. => true | _ => false
    let outcome := errors <|> invalid <|> if rejections.isEmpty then statuses.head? else some (.rejectMany rejections)
    let (verdict,detail) := verdictJson outcome
    let checks := results.zipIdx.flatMap fun (r,n) => r.checks.map fun c =>
      Json.mkObj [("function",toJson n),("rule",toJson c.rule),("part",toJson c.part),
        ("passed",toJson c.passed)]
    return Json.mkObj [("name",toJson name),("verdict",toJson verdict),("detail",toJson detail),
      ("gapRules",toJson (results.filterMap (·.gapRule))),
      ("rules",toJson (results.flatMap (·.used)).eraseDups),("checks",toJson checks)]

def ruleChecks (phase : Phase) : List (String × String) :=
  let checks := fun {I A : Type} (rs : List (Rule I A)) =>
    rs.flatMap fun r => r.checkParts.map (r.id, ·)
  checks typingRules ++
    (match phase with
    | .typing | .typingValid => []
    | _ => checks (sourceRules Sample.logic)) ++
    (match phase with
    | .lower | .core => checks (lowerRules Sample.logic)
    | _ => [])

def run (phase : Phase) (j : Json) : Except String Json := do
  let kinds ← j.getObjValAs? (Array String) "kinds"
  let tokens ← j.getObjValAs? (Array Bool) "tokens"
  let cases ← (← j.getObjVal? "cases").getArr?
  let res ← cases.mapM (resultFor phase kinds tokens)
  return Json.mkObj [("cases",Json.arr res),("checkParts",toJson (ruleChecks phase))]

end Reference.Shared.VerdictTool

def main (args : List String) : IO UInt32 := do
  let [name,input,output] := args | do
    IO.eprintln "usage: FinishVerdictMain typing|typing-valid|source|lower|core|experiment|break-plan|contradiction-plan input.json output.json"
    return 2
  let some phase := Reference.Shared.VerdictTool.phaseOf name | do
    IO.eprintln s!"unknown phase {name}"
    return 2
  match Lean.Json.parse (← IO.FS.readFile input) >>= Reference.Shared.VerdictTool.run phase with
  | .ok result => IO.FS.writeFile output result.compress; return 0
  | .error why => IO.eprintln why; return 1
