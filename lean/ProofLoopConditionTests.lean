import Proverb.ProofLoopCondition
open Proverb
private def c (s : String) : ProofKernel.Term := .constant s []
private def isFalse (v : ProofKernel.Term) : ProofKernel.Term :=
  [c "Bool",v,c "Bool.false"].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def point : ProofControl.SourcePoint := {
  id := 10,boundary := {path := [],phase := .before}
  kernel := {
    telescope := [{origin := .sourceJoinValue 10 "running",domain := c "Bool"}]
    models := [],evidence := [],entryInputs := []
    locals := [{name := "running",ty := .bool,value := some (.bound 0)}],readable := ["running"]}
  source := {scopes := [0,1]}}
private def flow : ProofJoin.FlowState := {
  joined := {point,edges := [
    {domains := [c "Bool",isFalse (.bound 0)],arguments := [.bound 1]},
    {domains := [c "Nat",c "Bool",isFalse (.bound 0)],arguments := [.bound 1]}]}
  predecessors := []}
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let facts := [some (isFalse (.bound 1),.bound 0),some (isFalse (.bound 1),.bound 0)]
  let .ok next := ProofLoopCondition.retain env [] flow facts
    | throw (IO.userError "failed-condition exits did not export their checked fact")
  require "condition names the current value and its enclosing lexical scope"
    (next.joined.point.source.facts[0]!.type == isFalse (.bound 1) &&
      next.joined.point.source.facts[0]!.owner == 1 &&
      (next.joined.point.kernel.capture "running").toOption == some (.bound 1))
  require "every actual exit receives the witness argument"
    (next.joined.edges.all fun edge => edge.arguments == [.bound 1,.bound 0])
  let .ok stopped := ProofLoopCondition.retain env [] flow [facts[0]!,none]
    | throw (IO.userError "an explicit break is a valid exit without a condition fact")
  require "an explicit break prevents exporting the failed condition"
    stopped.joined.point.source.facts.isEmpty
  require "one predecessor cannot stand for every exit"
    (!(ProofLoopCondition.retain env [] flow (facts.take 1)).isOk)
  require "a missing or forged witness on one path rejects"
    (!(ProofLoopCondition.retain env [] flow [facts[0]!,some (isFalse (.bound 1),c "True.intro")]).isOk)
  require "an iteration-private value is not the current exit value"
    (!(ProofLoopCondition.retain env [] flow [facts[0]!,some (isFalse (.bound 2),.bound 0)]).isOk)
  require "a value cannot masquerade as an exit proposition"
    (!(ProofLoopCondition.retain env [] flow [some (c "Bool",.bound 1),some (c "Bool",.bound 1)]).isOk)
  IO.println "proof-loop-condition: common failed-condition evidence and rejection controls passed"
