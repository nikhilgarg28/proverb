import Reference.ProofPlan
import Export

/-! Protocol tests use the public core writer, independently specified expected
point contexts, and malformed/unsupported request controls. No Rust algorithms
or Rust-produced expected terms are used. -/
namespace ProofPlanAdapterTests
open Lean Proverb

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def checked {α : Type} (x : Except String α) : IO α :=
  match x with | .ok x => pure x | .error e => throw (IO.userError e)
private def c (name : String) : ProofKernel.Term := .constant name []

def run : IO Unit := do
  let identity := TypedPostconditionLitmus.identity
  let caller := {identity with name := "caller",body := some (blk [
    .var "answer" (.int 32),.assign (.loc "answer") (.call "identity" [.val (.move (.loc "n"))] [] []),
    .var "later" (.int 32),.assign (.loc "later") (.use (.nat 7)),.ret (.move (.loc "answer")) []])}
  let declarations : Program := {fns := [identity,caller]}
  let borrowArgs := [Arg.shr (.field "record" "slot")]
  let permissions := [LArg.shr "alive"]
  let target := CallTarget.function "view" [.param "T"] [.var "key"]
  for statement in [Stmt.holdCall "alias" "view" borrowArgs permissions ["fact"],
                    Stmt.holdCallInstance "alias" target borrowArgs permissions ["fact"],
                    Stmt.step "view" permissions ["fact"],
                    Stmt.stepInstance target permissions ["fact"]] do
    let source := {caller with body := some statement}
    let encoded ← checked (Json.parse (Export.program {fns := [source]}))
    let decoded ← checked (Reference.ProofPlan.decodeProgram encoded)
    require "statement retains its target, arguments, permissions and result bindings"
      ((decoded.fns.head? >>= (·.body)).map Export.stmt == some (Export.stmt statement))
  for bits in [32, 64] do
    let size := Ty.targetInt bits false
    let length : FnDecl := {name := "length", params := [], ret := size, body := some (blk [
      .var "xs" (.array (.int 32) 2), .assign (.loc "xs") (.array [.nat 7,.nat 42]),
      .hold "second" .shr (.elem (.loc "xs") (.lit 1)), .release "second",
      .hold "tail" .shr (.range (.loc "xs") (.lit 1) (.lit 2)),
      .var "n" size, .assign (.loc "n") (.len (.loc "tail")), .release "tail",
      .ret (.move (.loc "n")) []])}
    let encoded ← checked (Json.parse (Export.program {fns := [length], pointerBits := some bits}))
    let parsed ← checked (Reference.ProofPlan.decodeProgram encoded)
    require "the program retains its target width" (parsed.pointerBits == some bits)
    checked (checkProgram parsed)
  let fnJson ← checked (Json.parse (Export.fnDecl caller))
  let pJson ← checked (Json.parse (Export.program declarations))
  let request := Json.mkObj [("program",pJson),("function",fnJson),("parameters",toJson ([] : List Json)),
    ("bounds",toJson ([] : List Json)),("boundaries",toJson ([2,0,4] : List Nat))]
  let result ← checked (Reference.ProofPlan.compare request)
  require "successful comparison is a metadata response" ((result.getObjValAs? Bool "ok").toOption == some true)
  let entry ← checked (result.getObjValAs? (List ProofKernel.Term) "entry_domains")
  require "entry domains exclude future result and guarantee" (entry == [c "Nat"])
  let points ← checked (result.getObjValAs? (Array Json) "points")
  require "requested order is retained" ((points.toList.map (fun j => (j.getObjValAs? Nat "boundary").toOption)) == [some 2,some 0,some 4])
  let domains ← checked (points[0]!.getObjValAs? (List ProofKernel.Term) "domains")
  require "post-call telescope has the exact additional pair" (domains.length == 3 && domains[1]! == c "Nat")
  let locals ← checked (points[0]!.getObjValAs? (List Json) "locals")
  require "local output is deterministic by name" ((locals.map (fun j => (j.getObjValAs? String "name").toOption)) == [some "answer",some "n"])
  require "move consumes readability without losing the immutable captured symbol"
    ((locals[1]!.getObjValAs? Bool "readable").toOption == some false &&
      (locals[1]!.getObjValAs? ProofKernel.Term "value").toOption == some (.bound 2))
  require "call result is below its guarantee"
    ((locals[0]!.getObjValAs? ProofKernel.Term "value").toOption == some (.bound 1))
  let invalid := Reference.ProofPlan.response (request.setObjVal! "boundaries" (toJson ([5] : List Nat)))
  require "out-of-range boundary is not approximated" ((invalid.getObjValAs? String "kind").toOption == some "invalid")
  let nestedBody := Json.mkObj [("Block",toJson [Json.mkObj [("Block",toJson [Json.str "Skip"])],
    Json.mkObj [("Ret",toJson [Json.mkObj [("Nat",toJson (0 : Nat))],toJson ([] : List Json)])]])]
  let nested := Reference.ProofPlan.response (request.setObjVal! "function" (fnJson.setObjVal! "body" nestedBody))
  require "nested source scopes remain an explicit coverage boundary"
    ((nested.getObjValAs? String "kind").toOption == some "unsupported")
  let needs := Reference.ProofPlan.response (request.setObjVal! "function"
    (fnJson.setObjVal! "needs_p" (toJson [Json.mkObj [("Bool",Json.bool false)]])))
  require "nonempty requirements cannot disappear in parsing"
    ((needs.getObjValAs? String "kind").toOption == some "unsupported")
  let future := Reference.ProofPlan.response (request.setObjVal! "function"
    (fnJson.setObjVal! "future_contract" (Json.bool true)))
  require "unknown semantic metadata is reported" ((future.getObjValAs? String "kind").toOption == some "unsupported")
  let floats : Program := {structs := [{name := "FloatStorage",fields := [("x",.float 32),("y",.float 64)]}]}
  let floatsJson ← checked (Json.parse (Export.program floats))
  let decoded ← checked (Reference.ProofPlan.decodeProgram floatsJson)
  require "floating storage types retain their widths in the independent decoder"
    (decoded.structs.head?.map (·.fields) == some [("x",.float 32),("y",.float 64)])
  require "decoding float storage does not invent a logical model"
    (!(RuntimeModel.type floats [] (.float 32)).isOk)
  let retained : ModelOrigin := {name := "Source",arguments := [.constant "Int" []]}
  let aggregateProgram : Program := {structs := [{name := "$layout",modelOrigin := some retained,fields := [("n",.sint 128)]}]}
  let aggregateJson ← checked (Json.parse (Export.program aggregateProgram))
  let decoded ← checked (Reference.ProofPlan.decodeProgram aggregateJson)
  let [decoded] := decoded.structs | throw (IO.userError "aggregate declaration was omitted")
  let some origin := decoded.modelOrigin | throw (IO.userError "model origin was omitted")
  require "aggregate export and independent decoding retain source model identity"
    (origin.name == retained.name && origin.arguments == retained.arguments && decoded.fields == [("n",.sint 128)])
  let enumProgram : Program := {enums := [{name := "$enumLayout",modelOrigin := some retained,variants := [("Some",[.sint 128])]}]}
  let enumJson ← checked (Json.parse (Export.program enumProgram))
  let decoded ← checked (Reference.ProofPlan.decodeProgram enumJson)
  let [decoded] := decoded.enums | throw (IO.userError "enum declaration was omitted")
  let some origin := decoded.modelOrigin | throw (IO.userError "enum origin was omitted")
  require "enum export and independent decoding retain source model identity"
    (origin.name == retained.name && origin.arguments == retained.arguments && decoded.variants == [("Some",[.sint 128])])
  let genericEnums : Program := {genericEnums := [{
    parameters := [{name := "T"}],linear := true
    definition := {name := "Maybe",variants := [("None",[]),("Some",[.param "T"])]}}]}
  let genericEnumJson ← checked (Json.parse (Export.program genericEnums))
  let decoded ← checked (Reference.ProofPlan.decodeProgram genericEnumJson)
  let [decoded] := decoded.genericEnums | throw (IO.userError "generic enum declaration was omitted")
  require "generic enum linearity and fields survive the independent decoder"
    (decoded.linear && decoded.parameters.map (·.name) == ["T"] &&
      decoded.definition.variants == [("None",[]),("Some",[.param "T"])])
  let aggregate := Reference.ProofPlan.response (request.setObjVal! "program"
    (pJson.setObjVal! "type_exports" (toJson [Json.mkObj [("name",Json.str "NotYetRepresented")]])))
  require "unrepresented declaration collections are never silently omitted"
    ((aggregate.getObjValAs? String "kind").toOption == some "unsupported")
  let badTarget := Reference.ProofPlan.response (request.setObjVal! "program"
    (pJson.setObjVal! "target" (Json.mkObj [("pointer_width",Json.str "W128"),("endian",Json.str "Little")])) )
  require "unknown target metadata is invalid" ((badTarget.getObjValAs? String "kind").toOption == some "invalid")
  let unitType : ProofKernel.Term := .constant "PUnit" [1]
  let unit : FnDecl := {name := "unit",ret := .unit,body := some (.ret .unit []),typedPostcondition := some {
    condition := .lam unitType (c "True"),proof := c "True.intro"}}
  let unitJson ← checked (Json.parse (Export.fnDecl unit))
  let unitRequest := request.setObjVal! "function" unitJson |>.setObjVal! "boundaries" (toJson ([0] : List Nat))
  let unitResult ← checked (Reference.ProofPlan.compare unitRequest)
  let goal ← checked (unitResult.getObjValAs? ProofKernel.Term "goal")
  require "non-block unit return uses boundary zero and real unit"
    (goal == .app (.lam unitType (c "True")) (.constant "PUnit.unit" [1]))
  IO.println "Proof-plan JSON boundaries, exact captures and unsupported-metadata controls passed"

#eval run
end ProofPlanAdapterTests
