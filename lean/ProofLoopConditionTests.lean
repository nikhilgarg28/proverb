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
  let either (a b : ProofKernel.Term) := .app (.app (c "Or") (isFalse a)) (isFalse b)
  let bothPoint : ProofControl.SourcePoint := {
    id := 11,boundary := {path := [],phase := .before}
    kernel := {
      telescope := [
        {origin := .sourceJoinValue 11 "a",domain := c "Bool"},
        {origin := .sourceJoinValue 11 "b",domain := c "Bool"}]
      models := [],evidence := [],entryInputs := []
      locals := [{name := "a",ty := .bool,value := some (.bound 1)},
        {name := "b",ty := .bool,value := some (.bound 0)}],readable := ["a","b"]}
    source := {scopes := [0,1]}}
  let bothFlow : ProofJoin.FlowState := {
    joined := {point := bothPoint,edges := [
      {domains := [c "Bool",c "Bool",isFalse (.bound 1)],arguments := [.bound 2,.bound 1]},
      {domains := [c "Bool",c "Bool",isFalse (.bound 0)],arguments := [.bound 2,.bound 1]}]}
    predecessors := []}
  let witness (left : Bool) := [isFalse (.bound 2),isFalse (.bound 1),.bound 0].foldl
    ProofKernel.Term.app (c (if left then "Or.inl" else "Or.inr"))
  let alternatives := [some (either (.bound 2) (.bound 1),witness true),
    some (either (.bound 2) (.bound 1),witness false)]
  let .ok compound := ProofLoopCondition.retain env [] bothFlow alternatives
    | throw (IO.userError "short-circuit failure witnesses could not join")
  require "either failing operand exports the same checked disjunction over current values"
    (compound.joined.point.source.facts[0]!.type == either (.bound 2) (.bound 1) &&
      (compound.joined.point.kernel.capture "a").toOption == some (.bound 2) &&
      (compound.joined.point.kernel.capture "b").toOption == some (.bound 1))
  require "a proof of the first failing operand cannot replace the second operand's witness"
    (!(ProofLoopCondition.retain env [] bothFlow [alternatives[0]!,
      some (either (.bound 2) (.bound 1),witness true)]).isOk)
  require "one failed operand does not imply both operands failed"
    (!(ProofLoopCondition.retain env [] bothFlow [
      some (.app (.app (c "And") (isFalse (.bound 2))) (isFalse (.bound 1)),witness true),
      some (.app (.app (c "And") (isFalse (.bound 2))) (isFalse (.bound 1)),witness false)]).isOk)
  IO.println "proof-loop-condition: common failed-condition evidence and rejection controls passed"
