import Proverb.ProofLoopHead
open Proverb

private def c (name : String) : ProofKernel.Term := .constant name []
private def eq (a b : ProofKernel.Term) : ProofKernel.Term :=
  [c "Nat",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def refl (a : ProofKernel.Term) : ProofKernel.Term :=
  [c "Nat",a].foldl ProofKernel.Term.app (.constant "Eq.refl" [1])
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
private def outer : ProofControl.SourcePoint := {
  id := 1,boundary := {path := [],phase := .before}
  kernel := {
    telescope := [],models := [],evidence := [],entryInputs := []
    locals := [{name := "x",ty := .int 32,value := some (.nat "7")},
      {name := "readOnly",ty := .int 32,value := some (.nat "5")}]
    readable := ["x","readOnly"]}
  source := {scopes := [0,1],facts := [
    {origin := .named 8,owner := 1,type := eq (.nat "7") (.nat "7"),proof := refl (.nat "7")}]}}

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let .ok kept := ProofLoop.keptInvariant env [] [] (.pi (c "Nat") (.sort 0))
    [{id := 8,family := .lam (c "Nat") (eq (.bound 0) (.nat "7"))}]
    | throw (IO.userError "kept family failed")
  let actuals := [
    {outer with kernel := {outer.kernel with telescope := [{origin := .sourceJoinValue 9 "private",domain := c "Nat"}]}},
    {outer with kernel := {outer.kernel with telescope := [{origin := .sourceJoinValue 8 "private",domain := c "Bool"},
      {origin := .sourceJoinValue 9 "private",domain := c "Nat"}]}}]
  let entry : ProofJoin.FlowState := {
    joined := {point := outer,edges := actuals.map fun p => {domains := p.kernel.telescope.map (·.domain),arguments := []}}
    predecessors := actuals}
  let heads := actuals.map fun p => {p with
    id := 2,boundary := {path := [.loopBody],phase := .before}
    kernel := {p.kernel with
      telescope := p.kernel.telescope ++ [
        {origin := .sourceJoinValue 2 "x",domain := c "Nat"},
        {origin := .sourceJoinFact 2 0,domain := .app kept.predicate (.bound 0)}]
      locals := p.kernel.locals.map fun l => if l.name == "x" then {l with value := some (.bound 1)} else l}}
  let .ok flow := ProofLoopHead.derive env [] entry heads ["x"] kept
    | throw (IO.userError "shared loop head did not derive")
  require "private entry telescopes do not become source loop-head parameters"
    (flow.joined.point.kernel.telescope.length == 2 &&
      (flow.joined.point.kernel.capture "x").toOption == some (.bound 1) &&
      (flow.joined.point.kernel.capture "readOnly").toOption == some (.nat "5"))
  let fact := flow.joined.point.source.facts[0]!
  require "projected templates have their source proposition shape" (fact.type == eq (.bound 1) (.nat "7"))
  require "kept evidence describes the current generic head value"
    (ProofKernel.check env {
      term := (flow.joined.point.kernel.telescope.map (·.domain)).foldr ProofKernel.Term.lam fact.proof
      type := (flow.joined.point.kernel.telescope.map (·.domain)).foldr ProofKernel.Term.pi (eq (.bound 1) (.nat "7"))}).isOk
  require "head arguments target each actual fresh value and premise"
    (flow.joined.edges.all fun e => e.arguments == [.bound 1,.bound 0])
  let stale := heads.modify 1 fun p => {p with kernel := {p.kernel with
    locals := p.kernel.locals.map fun l => if l.name == "x" then {l with value := some (.nat "7")} else l}}
  require "a carried place cannot retain its entry value at the generic head"
    (!(ProofLoopHead.derive env [] entry stale ["x"] kept).isOk)
  let retargeted := heads.modify 1 fun p => {p with kernel := {p.kernel with
    locals := p.kernel.locals.map fun l => if l.name == "readOnly" then {l with value := some (.bound 1)} else l}}
  require "a read-only place cannot be replaced by a fresh head variable"
    (!(ProofLoopHead.derive env [] entry retargeted ["x"] kept).isOk)
  let forged := heads.modify 1 fun p => {p with kernel := {p.kernel with
    telescope := p.kernel.telescope.modify (p.kernel.telescope.length-1) fun b => {b with domain := c "True"}}}
  require "a private premise cannot replace the selected invariant"
    (!(ProofLoopHead.derive env [] entry forged ["x"] kept).isOk)
  require "all actual entry paths need a corresponding head"
    (!(ProofLoopHead.derive env [] entry (heads.take 1) ["x"] kept).isOk)
  let missing := {entry with joined := {entry.joined with point := {entry.joined.point with
    source := {entry.joined.point.source with facts := []}}}}
  require "head projection cannot invent an undeclared source proof binding"
    (!(ProofLoopHead.derive env [] missing heads ["x"] kept).isOk)
  IO.println "proof-loop-head: shared predecessor transport and current kept evidence passed"
