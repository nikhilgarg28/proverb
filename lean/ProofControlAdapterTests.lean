import Reference.ProofControl
import Export

namespace ProofControlAdapterTests
open Lean Proverb

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def checked {α : Type} (x : Except String α) : IO α :=
  match x with | .ok value => pure value | .error why => throw (IO.userError why)
private def event (path : List Nat) (phase : String) (kind : String) (fields : List (String × Json)) : Json :=
  Json.mkObj [("boundary",Json.mkObj [("path",toJson path),("phase",.str phase)]),
    ("event",Json.mkObj (("kind",.str kind) :: fields))]
private def site (path : List Nat) (phase : String) (id : Nat) : Json := event path phase "site" [("id",toJson id)]

def run : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let identity := TypedPostconditionLitmus.identity
  let f ← checked (Json.parse (Export.fnDecl identity))
  let p ← checked (Json.parse (Export.program {fns := [identity]}))
  let ret ← checked (Json.parse (Export.stmt (.ret (.copy (.loc "n")) [])))
  let rawBody := Json.mkObj [("Block",toJson [Json.mkObj [("Block",toJson ([] : List Json))],
    Json.mkObj [("Block",toJson [Json.str "Skip"])],ret])]
  let events := [
    event [] "before" "enter" [("parent",toJson (0 : Nat)),("scope",toJson (1 : Nat))],
    event [0] "before" "enter" [("parent",toJson (1 : Nat)),("scope",toJson (2 : Nat))],
    event [0] "after" "leave" [("scope",toJson (2 : Nat))],
    site [0] "after" 1,site [1] "before" 2,site [1,0] "before" 3,site [2] "before" 4]
  let request := Json.mkObj [("program",p),("function",f.setObjVal! "body" rawBody),
    ("parameters",toJson ([] : List Json)),("bounds",toJson ([] : List Json)),("events",toJson events)]
  let result ← checked (Reference.ProofControl.compare env request)
  let points ← checked (result.getObjValAs? (Array Json) "points")
  require "raw empty/singleton wrappers preserve all requested source sites" (points.size == 4)
  let scopes ← checked (points[0]!.getObjValAs? (List Nat) "scopes")
  require "empty block end executes its source Leave event" (scopes == [0,1])
  require "singleton wrapper and its child have identical exact state"
    ((points[1]!.getObjVal? "state").toOption == (points[2]!.getObjVal? "state").toOption)
  let ended := Reference.ProofControl.response env (request.setObjVal! "events" (toJson [site [2] "after" 5]))
  require "return has no invented after boundary" ((ended.getObjValAs? Bool "ok").toOption == some false)
  let missing := Reference.ProofControl.response env (request.setObjVal! "events" (toJson [site [99] "before" 5]))
  require "invalid raw address cannot silently select a nearby statement"
    ((missing.getObjValAs? String "kind").toOption == some "invalid")
  let unknown := Reference.ProofControl.response env (request.setObjVal! "future_scopes" (.bool true))
  require "unknown control metadata is unsupported" ((unknown.getObjValAs? String "kind").toOption == some "unsupported")

  let branchBody := Json.mkObj [("Ite",toJson [Json.mkObj [("Bool",.bool true)],ret,ret])]
  let branch := request.setObjVal! "function" (f.setObjVal! "body" branchBody) |>.setObjVal! "events" (toJson [site [0] "before" 10,site [1] "before" 20])
  let branchResult ← checked (Reference.ProofControl.compare env branch)
  let branchPoints ← checked (branchResult.getObjValAs? (Array Json) "points")
  require "Ite raw arm indices address independent branch contexts" (branchPoints.size == 2)
  let leftFacts ← checked (branchPoints[0]!.getObjValAs? (Array Json) "facts")
  let rightFacts ← checked (branchPoints[1]!.getObjValAs? (Array Json) "facts")
  require "opposite branch guards remain distinct" (leftFacts.size == 1 && rightFacts.size == 1 && leftFacts != rightFacts)
  let loopBody := Json.mkObj [("Loop",toJson [Json.str "L",Json.mkObj [("Cont",Json.str "L")]])]
  let loopRequest := request.setObjVal! "function" (f.setObjVal! "body" loopBody) |>.setObjVal! "events" (toJson [site [0] "before" 1])
  let loopResult := Reference.ProofControl.response env loopRequest
  require "parsed loop metadata still reports unimplemented certificates explicitly"
    ((loopResult.getObjValAs? String "kind").toOption == some "unsupported")
  let declaration ← checked (Json.parse (Export.stmt (.var "answer" (.int 32))))
  let assign ← checked (Json.parse (Export.stmt (.assign (.loc "answer") (.use (.copy (.loc "n"))))))
  let returned ← checked (Json.parse (Export.stmt (.ret (.copy (.loc "answer")) [])))
  let commonBody := Json.mkObj [("Block",toJson [declaration,
    Json.mkObj [("Ite",toJson [Json.mkObj [("Bool",.bool true)],assign,assign])],returned])]
  let commonRequest := request.setObjVal! "function" (f.setObjVal! "body" commonBody)
    |>.setObjVal! "events" (toJson [site [2] "before" 30]) |>.setObjVal! "join_mode" (.str "common")
  let commonResult ← checked (Reference.ProofControl.compare env commonRequest)
  let commonPoints ← checked (commonResult.getObjValAs? (Array Json) "points")
  require "common join mode returns one source site" (commonPoints.size == 1)
  let incoming ← checked (commonPoints[0]!.getObjValAs? (Array Json) "predecessors")
  require "common join mode returns both checked telescope substitutions" (incoming.size == 2)
  let seven ← checked (Json.parse (Export.stmt (.assign (.loc "answer") (.use (.nat 7)))))
  let nine ← checked (Json.parse (Export.stmt (.assign (.loc "answer") (.use (.nat 9)))))
  let eleven ← checked (Json.parse (Export.stmt (.assign (.loc "answer") (.use (.nat 11)))))
  let persistentBody := Json.mkObj [("Block",toJson [declaration,
    Json.mkObj [("Ite",toJson [Json.mkObj [("Bool",.bool true)],seven,nine])],.str "Skip",eleven,returned])]
  let persistentRequest := request.setObjVal! "function" (f.setObjVal! "body" persistentBody)
    |>.setObjVal! "events" (toJson [site [2] "before" 40,site [4] "before" 41])
    |>.setObjVal! "join_mode" (.str "persistent")
  let persistentResult ← checked (Reference.ProofControl.compare env persistentRequest)
  let persistentPoints ← checked (persistentResult.getObjValAs? (Array Json) "points")
  require "persistent mode keeps one source context through a later overwrite" (persistentPoints.size == 2)
  let facts ← checked (persistentPoints[0]!.getObjValAs? (Array Json) "facts")
  let fact := facts[0]!
  let withBinding := persistentRequest.setObjVal! "events" (toJson [site [2] "before" 40,
    event [2] "before" "boundProof" [("id",toJson (400 : Nat)),
      ("type",← checked (fact.getObjVal? "type")),("proof",← checked (fact.getObjVal? "proof"))],
    site [4] "before" 41])
  let boundResult ← checked (Reference.ProofControl.compare env withBinding)
  let boundPoints ← checked (boundResult.getObjValAs? (Array Json) "points")
  let retained ← checked (boundPoints[1]!.getObjValAs? (Array Json) "facts")
  require "persistent wire proof events are checked in the merged context once"
    (retained.size == 2 && (retained[1]!.getObjVal? "type").toOption == (fact.getObjVal? "type").toOption)
  let unknownMode := Reference.ProofControl.response env (request.setObjVal! "join_mode" (.str "guess"))
  require "unknown join modes never fall back to per-predecessor proof checking"
    ((unknownMode.getObjValAs? Bool "ok").toOption == some false)
  IO.FS.writeFile "/tmp/proverb-proof-control-sample.jsonl" (branch.compress ++ "\n")
  IO.FS.writeFile "/tmp/proverb-proof-control-common-sample.jsonl" (commonRequest.compress ++ "\n")
  IO.FS.writeFile "/tmp/proverb-proof-control-persistent-sample.jsonl" (withBinding.compress ++ "\n")
  IO.println "proof-control JSON: nested/empty/singleton boundaries, branch paths and unsupported controls passed"

#eval run
end ProofControlAdapterTests
