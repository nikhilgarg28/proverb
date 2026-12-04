import Reference.SourceFactScope

namespace SourceFactScopeAdapterTests
open Lean

private def obj (name : String) (value : Json) : Json := Json.mkObj [(name,value)]
private def arr (values : List Json) : Json := toJson values
private def cp : Json := obj "Copy" (obj "Loc" (.str "c"))
private def capturedCondition : Json := obj "Var" (.str "c")
private def ret : Json := obj "Ret" (arr [.str "Unit",arr []])
private def prove : Json := obj "Let" (arr [.str "proof",capturedCondition])
private def assertion : Json := obj "Assert" cp
private def leaf (statement : Json) : Json := obj "Leaf" statement
private def seq (left right : Json) : Json := obj "Seq" (arr [left,right])
private def scope (id : Nat) (body : Json) : Json := obj "Scope" (arr [toJson id,body])
private def rawBlock (statements : List Json) : Json := obj "Block" (arr statements)
private def request (body overlay : Json) : Json :=
  let function := Json.mkObj [
    ("name",.str "test"),("params",arr [Json.mkObj [("name",.str "c"),("ty",.str "Bool")]]),
    ("ret",.str "Unit"),("body",body)]
  Json.mkObj [("program",Json.mkObj [("fns",arr [function])]),("function",.str "test"),("code",overlay)]
private def result (request : Json) : Json := Reference.SourceFactScope.response request
private def flag (response : Json) (name : String) : Bool :=
  (response.getObjValAs? Bool name).toOption == some true
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)

def run : IO Unit := do
  let body := rawBlock [assertion,prove,ret]
  let inner := seq (scope 1 assertion) (seq (leaf prove) (leaf ret))
  let response := result (request body inner)
  require "ordinary core accepts the scoped assertion's mathematical fact" (flag response "core")
  require "source policy rejects the exited assertion fact" (!flag response "accepted" && flag response "ok")
  let coreProve := obj "Prove" capturedCondition
  let coreProofRequest := request (rawBlock [assertion,coreProve,ret])
    (seq (scope 1 assertion) (seq (leaf coreProve) (leaf ret)))
  require "serialized Prove preserves the same scoped proof obligation"
    (flag (result coreProofRequest) "core" && !flag (result coreProofRequest) "accepted")
  let outer := seq assertion (seq (scope 1 (leaf prove)) (leaf ret))
  require "outer assertion fact survives an inner source proof" (flag (result (request body outer)) "accepted")
  let branch := obj "Case" (arr [cp,arr [
    Json.mkObj [("variant",.str "true"),("binds",arr []),("body",leaf (.str "Skip"))],
    Json.mkObj [("variant",.str "false"),("binds",arr []),("body",leaf (.str "Abort"))]]])
  let relabel := result (request body (seq (scope 1 branch) (seq (leaf prove) (leaf ret))))
  require "an assertion cannot be relabelled a surviving flow guard" (!flag relabel "ok")
  let rawBranch := obj "Ite" (arr [cp,.str "Skip",.str "Abort"])
  require "real control flow retains its symbolic guard"
    (flag (result (request (rawBlock [rawBranch,prove,ret])
      (seq (scope 1 branch) (seq (leaf prove) (leaf ret))))) "accepted")
  require "a flow branch cannot silently become assertion metadata"
    (!flag (result (request (rawBlock [rawBranch,prove,ret]) inner)) "ok")
  require "leaves cannot conceal assertions"
    (!flag (result (request (rawBlock [assertion,ret]) (seq (leaf assertion) (leaf ret)))) "ok")
  let mismatch := result (request ret (leaf (.str "Abort")))
  require "matching names do not bypass exact erasure"
    (flag mismatch "ok" && !flag mismatch "accepted")
  let ambiguous := (request ret (leaf ret)).setObjVal! "function" (.str "missing")
  require "unknown function identity is invalid" (!flag (result ambiguous) "ok")
  let unknown := (request ret (leaf ret)).setObjVal! "future_scope" (.bool true)
  require "unknown semantic metadata fails closed" (!flag (result unknown) "ok")
  let duplicate := result (request ret (scope 1 (scope 1 (leaf ret))))
  require "active scope duplication is rejected" (flag duplicate "ok" && !flag duplicate "accepted")
  let hidden := result (request body (leaf body))
  require "hidden nested control is rejected" (flag hidden "core" && !flag hidden "accepted")
  let malformed := result (request ret (obj "Scope" (arr [toJson (1 : Nat)])))
  require "malformed scope arity is invalid" (!flag malformed "ok")
  let location := fun n body => obj "Located" (arr [toJson (n : Nat),body])
  let located := result (request body (seq (scope 1 assertion) (seq (location 73 (leaf prove)) (leaf ret))))
  require "diagnostic locations preserve scope rejection"
    (flag located "ok" && !flag located "accepted" &&
      ((located.getObjValAs? String "error").toOption.getD "").startsWith "source site 73:")
  require "diagnostic locations preserve acceptance"
    (flag (result (request ret (location 9 (leaf ret)))) "accepted")
  IO.println "Source fact scope JSON: 16 provenance, identity and malformed-metadata controls passed"

#eval run
end SourceFactScopeAdapterTests
