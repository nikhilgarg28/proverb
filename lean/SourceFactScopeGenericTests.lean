import Reference.SourceFactScope
import Export

namespace SourceFactScopeGenericTests
open Lean Proverb Proverb.SourceFactScope

private def cp (name : String) : Operand := .copy (.loc name)
private def eq (a b : Proverb.Term) : Proverb.Term := Proverb.Term.mk2 "eq" a b
private def block : List Code → Code
  | [] => .leaf .skip
  | [x] => x
  | x :: xs => .seq x (block xs)
private def returns (name : String) : Code := .leaf (.ret (cp name) [])
private def ret : Code := .leaf (.ret .unit [])
private def accepts {α : Type} : Except String α → Bool
  | .ok _ => true | .error _ => false
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def checked {α : Type} : Except String α → IO α
  | .ok value => pure value | .error why => throw (IO.userError why)
private def param (name : String) (copy : Bool := true) : TypeParameter := {name,copy}
private def copyFn : GenericFnDecl := {
  parameters := [param "T"]
  definition := {
    name := "copy",params := [⟨"x",.shr,.param "T"⟩],ret := .param "T"
    body := some (returns "x").erase}}

private def copiedMember (parent : String) : Code := block [
  .leaf (.var "tmp" (.param parent)),
  .leaf (.assign (.loc "tmp") (.use (cp "x"))),
  .leaf (.drop (.loc "tmp")),returns "y"]
private def member (parent : String) : GenericFnDecl := {
  parameters := [param "U"]
  definition := {
    name := "choose",params := [⟨"x",.shr,.param parent⟩,⟨"y",.shr,.param "U"⟩]
    ret := .param "U",body := some (copiedMember parent).erase}}
private def trait : TraitDecl := {name := "Choice",parameters := [param "A"],members := [member "A"]}
private def implementation : ImplDecl := {
  name := "ArrayChoice",parameters := [param "T"]
  application := {name := "Choice",receiver := .array (.param "T") 1,types := [.param "T"]}
  members := [member "T"]}

private def learner : TraitDecl := {name := "Learn",members := [{definition := {
  name := "learn",params := [⟨"n",.val,.int 32⟩],ret := .int 32
  givesP := [eq (.var "result") (.var "n")]}}]}
private def application (receiver : Ty) : TraitApplication := {name := "Learn",receiver}
private def learning (receiver : Ty) (privateCall : Bool) : Code :=
  let call := Code.leaf (.assign (.loc "x")
    (.instance (.member (application receiver) "learn" [] []) [.val (cp "n")] [] []))
  block [.leaf (.var "x" (.int 32)),if privateCall then .scope 1 call else call,
    .leaf (.let_ "proof" (eq (.var "x") (.var "n"))),ret]
private def learnFn (privateCall : Bool) : GenericFnDecl := {
  parameters := [{name := "T"}],bounds := [application (.param "T")]
  definition := {
    name := "caller",params := [⟨"n",.val,.int 32⟩]
    body := some (learning (.param "T") privateCall).erase}}

private partial def wire (code : Code) : IO Json := do
  let obj := fun name value => Json.mkObj [(name,value)]
  match code with
  | .leaf statement => return obj "Leaf" (← checked (Json.parse (Export.stmt statement)))
  | .seq left right => return obj "Seq" (toJson [← wire left,← wire right])
  | .scope id body => return obj "Scope" (toJson [toJson id,← wire body])
  | _ => throw (IO.userError "this generic protocol fixture uses only leaves, sequences and scopes")
private def request (program : Program) (target : Json) (code : Code) : IO Json := do
  return Json.mkObj [
    ("program",← checked (Json.parse (Export.program program))),
    ("target",target),("code",← wire code)]
private def fnTarget (index : Nat) : Json := Json.mkObj [("kind",.str "function"),("index",toJson index)]
private def memberTarget (kind : String) (declaration member : Nat) : Json :=
  Json.mkObj [("kind",.str kind),("declaration",toJson declaration),("member",toJson member)]
private def isAccepted (request : Json) : Bool :=
  ((Reference.SourceFactScope.response request).getObjValAs? Bool "accepted").toOption == some true

def run : IO Unit := do
  let copied := Code.scope 1 (returns "x")
  let p : Program := {genericFns := [copyFn]}
  require "generic source checking retains declared Copy evidence"
    (accepts (checkTarget p (.function 0) copied))
  let noCopy := {copyFn with parameters := [param "T" false]}
  require "missing Copy is not supplied by source metadata"
    (!accepts (checkTarget {genericFns := [noCopy]} (.function 0) copied))
  let discards := block [.leaf (.drop (.loc "x")),ret]
  let discarder : GenericFnDecl := {
    parameters := [{name := "T"}]
    definition := {name := "discard",params := [⟨"x",.val,.param "T"⟩],body := some discards.erase}}
  require "generic source checking retains declared Discard evidence"
    (accepts (checkTarget {genericFns := [discarder]} (.function 0) (.scope 1 discards)))
  require "question Discard is not promoted to declared evidence"
    (!accepts (checkTarget {genericFns := [{discarder with parameters := [{name := "T",discard := false}]}]}
      (.function 0) (.scope 1 discards)))
  let parents : Program := {traits := [trait],impls := [implementation]}
  require "trait target combines parent and member binders"
    (accepts (checkTarget parents (.traitMember 0 0) (.scope 1 (copiedMember "A"))))
  require "implementation target combines its own parent and member binders"
    (accepts (checkTarget parents (.implMember 0 0) (.scope 1 (copiedMember "T"))))
  require "same-spelled members cannot exchange their declaration bodies"
    (!accepts (checkTarget parents (.implMember 0 0) (.scope 1 (copiedMember "A"))))
  for privateCall in [false,true] do
    let function := learnFn privateCall
    let p : Program := {traits := [learner],genericFns := [function]}
    require "abstract declared trait evidence is retained, anonymous facts still expire"
      (accepts (checkTarget p (.function 0) (learning (.param "T") privateCall)) == !privateCall)
    require "missing trait evidence cannot be manufactured by the scope overlay"
      (!accepts (checkTarget {p with genericFns := [{function with bounds := []}]}
        (.function 0) (learning (.param "T") privateCall)))
  let inherited : TraitDecl := {
    name := "Inherited",bounds := [application (.param "Self")]
    members := [{definition := {
      name := "caller",params := [⟨"n",.val,.int 32⟩]
      body := some (learning (.param "Self") false).erase}}]}
  require "trait member target retains parent supertrait evidence"
    (accepts (checkTarget {traits := [learner,inherited]} (.traitMember 1 0) (learning (.param "Self") false)))
  require "logical templates are not runtime source targets"
    (!accepts (select {genericFns := [{copyFn with logical := true}]} (.function 0)))
  Lean.initSearchPath (← Lean.findSysroot)
  let kernel ← Lean.importModules #[{module := `Init}] {}
  let typed : FnDecl := {
    name := "typed",body := some ret.erase
    typedPostcondition := some {
      condition := .lam (.constant "PUnit" [1]) (.constant "True" [])
      proof := .constant "True.intro" []}}
  let typedProgram : Program := {genericFns := [{definition := typed}]}
  require "typed-target rejection is isolated from kernel admission"
    (accepts (Proverb.checkProgram typedProgram (some kernel)))
  require "a core-valid typed template still uses its separate source policy"
    (!accepts (checkTarget typedProgram (.function 0) ret (some kernel)))
  require "declaration index cannot select an absent member"
    (!accepts (checkTarget parents (.traitMember 0 1) ret))
  let bad : FnDecl := {name := "bad",body := some (.ret (.nat 1) [])}
  require "a valid selected body cannot bypass another invalid core declaration"
    (!accepts (checkTarget {p with fns := [bad]} (.function 0) copied))
  let genericRequest ← request p (fnTarget 0) copied
  require "generic function identity round-trips through the adapter" (isAccepted genericRequest)
  let mixedRequest ← request {p with fns := [typed]} (fnTarget 0) copied
  require "whole-program kernel admission permits unrelated checked typed declarations"
    (((Reference.SourceFactScope.response mixedRequest (some kernel)).getObjValAs? Bool "accepted").toOption == some true)
  require "trait member identity round-trips through the adapter"
    (isAccepted (← request parents (memberTarget "traitMember" 0 0) (.scope 1 (copiedMember "A"))))
  require "implementation member identity round-trips through the adapter"
    (isAccepted (← request parents (memberTarget "implMember" 0 0) (.scope 1 (copiedMember "T"))))
  require "invalid index cannot fall back to a function of the same name"
    (!isAccepted (genericRequest.setObjVal! "target" (fnTarget 1)))
  require "ordinary-name and declaration-index selections are mutually exclusive"
    (!isAccepted (genericRequest.setObjVal! "function" (.str "copy")))
  require "unknown target metadata is rejected"
    (!isAccepted (genericRequest.setObjVal! "target" ((fnTarget 0).setObjVal! "fallback" (.str "copy"))))
  IO.println "Source fact scope generic declaration identity, class evidence and parent scopes passed"

#eval run
end SourceFactScopeGenericTests
