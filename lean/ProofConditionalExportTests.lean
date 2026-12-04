import Proverb.ProofJoin
import Proverb.TypedPostconditionLitmus
open Proverb Proverb.TypedPostcondition Proverb.ProofControl Proverb.ProofJoin
private def c (name : String) : ProofKernel.Term := .constant name []
private def eq (a b : ProofKernel.Term) : ProofKernel.Term :=
  [c "Nat",a,b].foldl ProofKernel.Term.app (.constant "Eq" [1])
private def event (path : StatementPath) (kind : EventKind) : Event :=
  {boundary := {path,phase := .before},kind}
private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError name)
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let identity := TypedPostconditionLitmus.identity
  let post : Proverb.TypedPostcondition := {
    condition := .lam (c "Bool") (.lam (c "Nat") (.lam (c "Nat") (eq (.bound 0) (.bound 1))))
    proof := c "True.intro"}
  let arm := .seq (.assign (.loc "value") (.call "identity" [.val (.copy (.loc "n"))] [] [])) .skip
  let f : FnDecl := {
    name := "conditionalExport"
    params := [{name := "flag",mode := .val,ty := .bool},{name := "n",mode := .val,ty := .int 32}]
    ret := .int 32,typedPostcondition := some post
    body := some (blk [.var "value" (.int 32),
      .caseE (.copy (.loc "flag")) (.cons "true" [] arm (.cons "false" [] arm .nil)),
      .ret (.copy (.loc "value")) []])}
  let branch : StatementPath := [.seqRight,.seqLeft]
  let events := [event [] (.enter 0 1)] ++ ([true,false].flatMap fun tag =>
    let path := branch ++ [.arm (if tag then "true" else "false")]
    let scope := if tag then 2 else 3
    [event path (.enter 1 scope),
     event (path ++ [.seqRight]) (.exportProof 1 88 (eq (.bound 1) (.bound 3)) (.bound 0)),
     event (path ++ [.seqRight]) (.leave scope)]) ++
    [event [.seqRight,.seqRight] (.proofSite 20)]
  let .ok raw := derive env [identity,f] f post events [] [] {} [] true
    | throw (IO.userError "conditional export plan failed")
  let points := raw.points.filter (·.id == 20)
  require "both continuing branches reach the declared export" (points.length == 2)
  let .ok joined := mergeNamed env [] points | throw (IO.userError "conditional exports did not join")
  let some fact := joined.point.source.facts.find? (·.origin == .named 88)
    | throw (IO.userError "conditional result was not retained")
  let .ok value := joined.point.kernel.capture "value" | throw (IO.userError "result capture missing")
  let .ok input := joined.point.kernel.capture "n" | throw (IO.userError "input capture missing")
  require "conditional proof retains the useful result/input equation" (fact.type == eq value input)
  let lemma : SourceLemma := {
    domains := joined.point.kernel.telescope.map (·.domain),goal := fact.type,proof := fact.proof}
  let edges ← joined.edges.mapM fun edge => do
    let .ok goal := substitute edge.arguments fact.type | throw (IO.userError "missing image")
    pure ({domains := edge.domains,arguments := edge.arguments,goal} : Predecessor)
  require "conditional witness transports to every actual branch" (instantiate env [] lemma edges).isOk
  let missing := events.filter fun e => !(e.boundary.path == branch ++ [.arm "false",.seqRight] &&
    match e.kind with | .exportProof .. => true | _ => false)
  let .ok missingRaw := derive env [identity,f] f post missing [] [] {} [] true
    | throw (IO.userError "missing export plan failed")
  let .ok missingJoin := mergeNamed env [] (missingRaw.points.filter (·.id == 20))
    | throw (IO.userError "missing export join failed")
  require "one branch cannot supply the other branch's proof"
    (!missingJoin.point.source.facts.any (·.origin == .named 88))
  for tag in [true,false] do
    let bad := events.map fun e =>
      if e.boundary.path == branch ++ [.arm (if tag then "true" else "false"),.seqRight] then
        match e.kind with
        | .exportProof target id type _ => {e with kind := .exportProof target id type (c "True.intro")}
        | _ => e
      else e
    require "even unused conditional witnesses must check in each branch"
      (!(derive env [identity,f] f post bad [] [] {} [] true).isOk)
  IO.println "conditional-export: checked branch results, all-predecessor transport and missing/forged controls passed"
