import Proverb.ProofJoin

open Proverb
private abbrev PTerm := ProofKernel.Term
private def c (name : String) : PTerm := .constant name []
private def apps (f : PTerm) (xs : List PTerm) := xs.foldl ProofKernel.Term.app f
private def eq (m a b : PTerm) := apps (.constant "Eq" [1]) [m,a,b]
private def require (message : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError message)
private def get {α} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

private def points (env : Lean.Environment) (fault : Nat) : IO (List ProofControl.SourcePoint) := do
  let ty := Ty.named "Choice"
  let p : Program := {enums := [{
    name := "Choice",copy := true,plain := true,
    variants := [("Empty",[]),("One",[.int 32]),("Other",[.int 32])]}]}
  let model ← get (RuntimeModel.type p [] ty)
  let arm (tag : String) (hasPayload : Bool) :=
    .seq (.assign (.loc "result") (.enum "Choice"
      (if fault == 1 && tag == "One" then "Other" else tag)
      (if hasPayload then [if fault == 2 && tag == "One" then .nat 7 else .copy (.loc "n")] else [])))
      (if hasPayload then .end_ "n" else .skip)
  let branch := Stmt.caseE (.copy (.loc "x")) (.cons "Other" ["n"] (arm "Other" true)
    (.cons "Empty" [] (arm "Empty" false) (.cons "One" ["n"] (arm "One" true) .nil)))
  let post : Proverb.TypedPostcondition := {condition := .lam model (.lam model (c "True")),proof := c "True.intro"}
  let f : FnDecl := {
    name := "restore",params := [{name := "x",ty,mode := .val}],ret := ty,
    typedPostcondition := some post,
    body := some (.seq (.var "result" ty) (.seq branch (.ret (.copy (.loc "result")) [])))}
  let plan ← get (ProofControl.derive env [f] f post [
    {boundary := {path := [.seqRight,.seqRight],phase := .before},kind := .proofSite 7}] [] [] p [] true)
  pure plan.points

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for fault in [0,1,2] do
    let incoming ← points env fault
    require "every actual continuing variant is represented" (incoming.length == 3)
    let joined ← get (ProofJoin.mergeConditional env [] incoming)
    let result ← get (joined.point.kernel.capture "result")
    let input ← get (joined.point.kernel.capture "x")
    let model ← get (RuntimeModel.captured env [] (joined.point.kernel.telescope.map (·.domain))
      joined.point.kernel.models (.named "Choice") (some result))
    let expected := eq model result input
    let facts := joined.point.source.facts.filter (·.type == expected)
    require "only actual reconstruction preserves equality to the scrutinee" (!facts.isEmpty == (fault == 0))
    for (edge,point) in joined.edges.zip incoming do
      let actual ← get (point.kernel.capture "result")
      require "fresh current value maps to the actual incoming value"
        ((ProofJoin.substitute edge.arguments result).toOption == some actual)
      for fact in facts do
        let witness ← get (ProofJoin.substitute edge.arguments fact.proof)
        let target ← get (ProofJoin.substitute edge.arguments expected)
        require "every joined equation rechecks on each actual edge" (ProofKernel.check env {
          term := edge.domains.foldr ProofKernel.Term.lam witness,
          type := edge.domains.foldr ProofKernel.Term.pi target}).isOk
    let hidden := incoming.map fun point => {point with source := {point.source with
      facts := point.source.facts.map fun fact => {fact with origin := .runtime (.callGuarantee [])}}}
    let hiddenJoin ← get (ProofJoin.mergeEnum env [] hidden)
    require "ordinary callee evidence is not promoted into an implicit match equation"
      (!(hiddenJoin.point.source.facts.any (fun fact => match fact.origin with
        | .joinValue .. => true
        | _ => false)))
    require "payload locals are unavailable at the shared site"
      (!(joined.point.kernel.locals.any (·.name == "n")))
    require "duplicate variant predecessors reject"
      (!(ProofJoin.mergeEnum env [] (incoming ++ [incoming.head!])).isOk)
    let bad := incoming.mapIdx fun index p => if index == 0 then
      {p with source := {p.source with scopes := [0,99]}} else p
    require "lexical-scope disagreement rejects" (!(ProofJoin.mergeEnum env [] bad).isOk)
  IO.println "enum joins: actual current values, checked reconstruction equations, changed tags/payloads and scope rejections passed"
