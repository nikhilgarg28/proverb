import Reference.FinishImport

/-! Run shared-stage verdicts on compiler trees without importing the
certificate tactics or their corpus modules. The Core verdict calls the
unproved executable Core checker with the fragment logic oracle. -/
namespace Reference.Shared.VerdictTool
open Lean

inductive Phase where
  | typing | typingValid | source | lower | core

def phaseOf : String → Option Phase
  | "typing" => some .typing
  | "typing-valid" => some .typingValid
  | "source" => some .source
  | "lower" => some .lower
  | "core" => some .core
  | _ => none

structure Result where
  status : Status
  used : List String
  checks : List CheckResult

def collect (w : Work α) (s : Status := status w.result) : Result :=
  ⟨s,w.used,w.checked⟩

open Sample in
def runPhase (phase : Phase) (p : Input) : Result :=
  match phase with
  | .typing => collect ((typing p).run allRules Work.done)
  | .typingValid =>
    let check := Build.stage (TypingCandidate.propose p) (TypingCandidate.check p ·)
    collect (check.run allRules Work.done)
  | .source => collect ((do
      let t ← typing p
      source logic (sourceRules logic) t : Build _).run allRules Work.done)
  | .lower => collect (program logic search p)
  | .core =>
    let w := program logic search p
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

def isolated (kinds : Array String) (tokens : Array Bool) (j : Json) : Except String (List Input) := do
  let #[pkg] ← (← j.getObjVal? "packages").getArr? | throw "multiple packages or no package"
  let files ← (← pkg.getObjVal? "files").getArr?
  unless files.size == 1 do throw "multiple source files or no source"
  if (← files[0]!.getObjValAs? Nat "syntaxErrors") != 0 then throw "compiler syntax error"
  let p ← Reference.packageOfJson kinds tokens pkg
  let #[f] := p.files | throw "multiple source files or no source"
  if f.block.isSome then throw "split module"
  if f.elems.any (fun e => e.kind == "Error") then throw "compiler syntax error"
  JsonInput.convert f

def resultFor (phase : Phase) (kinds : Array String) (tokens : Array Bool) (j : Json) :
    Except String Json := do
  let name ← j.getObjValAs? String "name"
  match isolated kinds tokens j with
  | .error why =>
    let gap := why.startsWith "gap: "
    return Json.mkObj [("name",toJson name),("verdict",toJson (if gap then "gap" else "unsupported")),
      ("detail",toJson [if gap then (why.drop 5).toString else why])]
  | .ok inputs =>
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
    IO.eprintln "usage: FinishVerdictMain typing|typing-valid|source|lower|core input.json output.json"
    return 2
  let some phase := Reference.Shared.VerdictTool.phaseOf name | do
    IO.eprintln s!"unknown phase {name}"
    return 2
  match Lean.Json.parse (← IO.FS.readFile input) >>= Reference.Shared.VerdictTool.run phase with
  | .ok result => IO.FS.writeFile output result.compress; return 0
  | .error why => IO.eprintln why; return 1
