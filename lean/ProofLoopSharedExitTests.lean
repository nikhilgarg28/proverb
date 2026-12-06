import Proverb.ProofLoopSharedExit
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
    telescope := [],models := [],evidence := {},entryInputs := []
    locals := [{name := "x",ty := .int 32,value := some (.nat "7")},{name := "readOnly",ty := .int 32,value := some (.nat "5")}]
    readable := ["x","readOnly"]}
  source := {scopes := [0,1],facts := [
    {origin := .named 8,owner := 1,type := eq (.nat "7") (.nat "7"),proof := refl (.nat "7")}]}}
private def point (path : TypedPostcondition.StatementPath) : ProofControl.SourcePoint := {
  id := 2,boundary := {path := [.seqRight],phase := .before}
  kernel := {outer.kernel with
    telescope := [{origin := .callResult path "old" (.int 32),domain := c "Nat"},
      {origin := .callGuarantee path,domain := eq (.bound 0) (.nat "7")}]
    locals := [{name := "x",ty := .int 32,value := some (.nat "0")},{name := "readOnly",ty := .int 32,value := some (.nat "5")}]}
  source := {scopes := [0,1],facts := [
    {origin := .named 8,owner := 1,type := eq (.bound 1) (.nat "7"),proof := .bound 0},
    {origin := .runtime (.callGuarantee path),owner := 1,type := eq (.nat "0") (.nat "0"),proof := refl (.nat "0")}]}}

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let points := [point [.seqLeft],point [.seqRight]]
  let .ok flow := ProofLoopSharedExit.derive env [] outer points [[],[]] ["x"] [8]
    | throw (IO.userError "historical shared exit did not derive")
  let joined := flow.joined
  require "exit context contains only current value, historical value and stored evidence"
    (joined.point.kernel.telescope.length == 3 && joined.point.source.facts.length == 1 &&
      (joined.point.kernel.capture "x").toOption == some (.bound 2) &&
      (joined.point.kernel.capture "readOnly").toOption == some (.nat "5") &&
      joined.point.source.facts[0]!.type == eq (.bound 1) (.nat "7"))
  let source : ProofJoin.SourceLemma := {
    domains := joined.point.kernel.telescope.map (·.domain)
    goal := joined.point.source.facts[0]!.type,proof := joined.point.source.facts[0]!.proof}
  let edges ← joined.edges.mapM fun edge => do
    let .ok goal := ProofJoin.substitute edge.arguments source.goal | throw (IO.userError "exit image missing")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : ProofJoin.Predecessor)
  require "one shared source lemma transports the old proof into every break"
    (ProofJoin.instantiate env [] source edges).isOk
  require "shared exit cannot use private current contents even when all breaks happen to agree"
    (!(ProofJoin.instantiate env [] {source with goal := eq (.bound 2) (.nat "0"),proof := refl (.nat "0")} edges).isOk)
  require "an old proof does not describe current contents at exit"
    (!(ProofJoin.instantiate env [] {source with goal := eq (.bound 2) (.nat "7")} edges).isOk)
  let kept : ProofLoop.KeptTemplate := {id := 8,family := .lam (c "Nat") (eq (.bound 0) (.nat "0"))}
  let refreshed := points.map fun point =>
    {point with source := {point.source with facts := [{
      origin := .named 8,owner := 1,type := eq (.nat "0") (.nat "0"),proof := refl (.nat "0")}]}}
  let .ok exit := ProofLoopSharedExit.derive env [] outer refreshed [[],[]] ["x"] [8] [kept]
    | throw (IO.userError "the refreshed exit proof did not derive")
  let .ok explicit := exit.joined.point.kernel.capture "x"
    | throw (IO.userError "the current exit value was lost")
  let fact := exit.joined.point.source.facts[0]!
  require "the written kept relation retains its constant side"
    (ProofKernel.check env {
      definitions := []
      term := (exit.joined.point.kernel.telescope.map (·.domain)).foldr ProofKernel.Term.lam fact.proof
      type := (exit.joined.point.kernel.telescope.map (·.domain)).foldr ProofKernel.Term.pi (eq explicit (.nat "0"))
    }).isOk
  let .ok stillHistorical := ProofLoopSharedExit.derive env [] outer points [[],[]] ["x"] [8] [kept]
    | throw (IO.userError "an old proof should remain available at its historical type")
  require "template checking cannot retarget an old witness to the current model"
    (stillHistorical.joined.point.source.facts[0]!.type == joined.point.source.facts[0]!.type)
  require "a changed proof cannot silently retain its pre-loop proposition"
    (!(ProofLoopSharedExit.derive env [] outer points [[],[]] ["x"] []).isOk)
  require "omitted changed-place metadata cannot preserve the pre-loop value"
    (!(ProofLoopSharedExit.derive env [] outer points [[],[]] [] [8]).isOk)
  let changedReadonly := points.modify 1 fun p => {p with kernel := {p.kernel with
    locals := p.kernel.locals.map fun l => if l.name == "readOnly" then {l with value := some (.nat "6")} else l}}
  require "read-only captures must retain the exact outer identity on every break"
    (!(ProofLoopSharedExit.derive env [] outer changedReadonly [[],[]] ["x"] [8]).isOk)
  let missing := points.modify 1 fun p => {p with source := {p.source with facts := []}}
  require "every break must supply each requested stored proof"
    (!(ProofLoopSharedExit.derive env [] outer missing [[],[]] ["x"] [8]).isOk)
  let innerScope := points.modify 1 fun p => {p with source := {p.source with scopes := [0,1,2]}}
  require "loop body scopes must be cleaned up before the shared exit"
    (!(ProofLoopSharedExit.derive env [] outer innerScope [[],[]] ["x"] [8]).isOk)
  require "duplicated current-value slots reject"
    (!(ProofLoopSharedExit.derive env [] outer points [[],[]] ["x","x"] [8]).isOk)
  require "duplicate requested proof declarations reject"
    (!(ProofLoopSharedExit.derive env [] outer points [[],[]] ["x"] [8,8]).isOk)
  require "every continuing predecessor needs its outer substitution"
    (!(ProofLoopSharedExit.derive env [] outer points [[]] ["x"] [8]).isOk)
  let actuals := points.map fun p => {p with
    kernel := {p.kernel with telescope := p.kernel.telescope ++ [
      {origin := .sourceJoinValue 90 "unrelated",domain := c "Bool"}]}
    source := {p.source with facts := p.source.facts.map fun fact => {fact with
      type := ProofLoop.shift 1 fact.type,proof := ProofLoop.shift 1 fact.proof}}}
  let arms := (points.zip actuals).map fun (p,actual) => ({
    joined := {point := p,edges := [{domains := actual.kernel.telescope.map (·.domain),arguments := [.bound 2,.bound 1]}]}
    predecessors := [actual]} : ProofJoin.FlowState)
  let .ok composed := ProofJoin.composeContinuations env [] joined arms actuals
    | throw (IO.userError "shared exit transport composition failed")
  require "source break arguments compose into every actual runtime telescope"
    (composed.joined.edges.all fun edge => edge.arguments == [.nat "0",.bound 2,.bound 1])
  require "a supplied source cutpoint cannot omit one source arm"
    (!(ProofJoin.composeContinuations env [] {joined with edges := joined.edges.take 1} arms actuals).isOk)
  require "composition cannot omit an actual runtime predecessor"
    (!(ProofJoin.composeContinuations env [] joined arms (actuals.take 1)).isOk)
  IO.println "proof-loop-shared-exit: historical evidence, fresh current values and rejection controls passed"
