import Proverb.EnumBranch
open Proverb

private def require (message : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError message)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let p : Program := {genericEnums := [{
    parameters := [{name := "T"}]
    definition := {name := "Choice",variants := [("None",[]),("One",[.param "T"]),("Two",[.param "T",.bool])]}}]}
  let ty := Ty.apply "Choice" [.param "T"] []
  let models := [("T",ProofKernel.Term.bound 1)]
  let arms := Arms.cons "Two" ["a","b"] (.ret (.move (.loc "a")) [])
    (.cons "None" [] (.ret .unit []) (.cons "One" ["a"] (.ret (.move (.loc "a")) []) .nil))
  let .ok branches := EnumBranch.derive p models ty (.bound 0) arms |
    throw (IO.userError "complete enum match did not derive")
  require "canonical declaration order" (branches.map (·.tag) == ["None","One","Two"])
  let .ok model := RuntimeModel.type p [("T",.bound 0)] ty |
    throw (IO.userError "enum model did not derive")
  for branch in branches do
    let proposition := branch.domains.foldr ProofKernel.Term.pi branch.equation
    require "payload telescope and equality are a proposition" (ProofKernel.check env {
      term := .lam (.sort 1) (.lam model proposition)
      type := .pi (.sort 1) (.pi model (.sort 0))}).isOk
    require "payload names and types have exact arity" (branch.names.length == branch.types.length)
  let borrowedArms := Arms.cons "One" [] (.ret .unit [])
    (.cons "Two" [] (.ret .unit []) (.cons "None" [] (.ret .unit []) .nil))
  let .ok borrowed := EnumBranch.derive p models ty (.bound 0) borrowedArms (some .shr) |
    throw (IO.userError "borrowed branches did not derive")
  for (branch,owned) in borrowed.zip branches do
    require "borrowed branch introduces no runtime payload binding" (branch.names.isEmpty && branch.values.isEmpty)
    require "hidden field domains and constructor equation match the owned branch"
      (branch.domains == owned.domains && branch.equation == owned.equation)
  require "tag inspection cannot bind a runtime payload" (!(EnumBranch.derive p models ty (.bound 0) arms (some .shr)).isOk)
  require "owned case cannot omit its payload bindings" (!(EnumBranch.derive p models ty (.bound 0) borrowedArms).isOk)
  for malformed in [Arms.nil,
      .cons "None" [] (.ret .unit []) (.cons "None" [] (.ret .unit []) (.cons "Two" ["a","b"] (.ret .unit []) .nil)),
      .cons "None" [] (.ret .unit []) (.cons "One" [] (.ret .unit []) (.cons "Two" ["a","b"] (.ret .unit []) .nil)),
      .cons "None" [] (.ret .unit []) (.cons "One" ["a"] (.ret .unit []) (.cons "Two" ["a","a"] (.ret .unit []) .nil))] do
    require "malformed arms reject" (!(EnumBranch.derive p models ty (.bound 0) malformed).isOk)
  IO.println "enum branch telescopes: generic payload scopes and malformed coverage passed"
