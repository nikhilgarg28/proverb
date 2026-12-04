import Proverb.ProofLoopSharedExit

/-! A shared source head after substituting each actual invariant. Original
outer arguments, fresh carried values and the invariant premise are all checked
against every actual head telescope. Entry and complete body proofs remain
separate ordinary loop obligations. -/
namespace Proverb.ProofLoopHead
abbrev Term := ProofKernel.Term
private def apply (fn : Term) (arguments : List Term) := arguments.foldl ProofKernel.Term.app fn

def derive (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (entry : ProofJoin.FlowState) (heads : List ProofControl.SourcePoint)
    (carried : List String) (kept : ProofLoop.KeptInvariant) : Except String ProofJoin.FlowState := do
  let first :: _ := heads | throw "proof loop head: missing actual head"
  unless heads.length == entry.predecessors.length && heads.length == entry.joined.edges.length &&
      carried.length == kept.arity && carried.eraseDups == carried do
    throw "proof loop head: predecessor or carried-value arity differs"
  unless heads.all (fun p => p.id == first.id && p.boundary == first.boundary &&
      p.source.scopes == entry.joined.point.source.scopes) do
    throw "proof loop head: source site or scopes differ"
  let count := carried.length + 1
  let mut edges := []
  for ((before,head),edge) in (entry.predecessors.zip heads).zip entry.joined.edges do
    let old := before.kernel.telescope
    unless edge.domains == old.map (·.domain) && head.kernel.telescope.length == old.length + count &&
        head.kernel.telescope.take old.length == old do
      throw "proof loop head: actual head does not extend its entry telescope"
    unless head.kernel.models == before.kernel.models.map (fun (n,t) => (n,ProofLoop.shift count t)) &&
        head.kernel.entryInputs == before.kernel.entryInputs.map (fun (n,t) => (n,ProofLoop.shift count t)) &&
        head.kernel.evidence == before.kernel.evidence.map (fun (a,t) => (a,ProofLoop.shift count t)) do
      throw "proof loop head: frozen captures or model identities changed"
    for binding in before.kernel.locals do
      let some actual := head.kernel.locals.find? (·.name == binding.name)
        | throw "proof loop head: an entry place disappeared"
      unless actual.ty == binding.ty do throw "proof loop head: runtime place changed type"
      if let some index := carried.idxOf? binding.name then
        unless actual.value == some (.bound (carried.length-index)) && head.kernel.readable.contains binding.name do
          throw "proof loop head: carried place is not its fresh header value"
      else
        unless actual.value == binding.value.map (ProofLoop.shift count) &&
            head.kernel.readable.contains binding.name == before.kernel.readable.contains binding.name do
          throw "proof loop head: a read-only capture changed"
    edges := edges ++ [({
      domains := head.kernel.telescope.map (·.domain),
      arguments := edge.arguments.map (ProofLoop.shift count)} : ProofJoin.Edge)]
  let ids := kept.templates.map (·.id)
  let mut owners := []
  for id in ids do
    let [fact] := entry.joined.point.source.facts.filter (·.origin == .named id)
      | throw "proof loop head: a kept proof has no source declaration"
    unless entry.joined.point.source.scopes.contains fact.owner do
      throw "proof loop head: a kept proof has no lexical owner"
    owners := owners ++ [(id,fact.owner)]
  let source := {entry.joined.point.source with facts := entry.joined.point.source.facts.filter fun f =>
    match f.origin with | .named id => !ids.contains id | _ => true}
  let mut joined : ProofJoin.JoinedPoint := {
    point := {entry.joined.point with id := first.id,boundary := first.boundary,source},edges}
  discard <| ProofJoin.instantiate env definitions
    {domains := joined.point.kernel.telescope.map (·.domain),goal := .constant "True" [],proof := .constant "True.intro" []}
    (edges.map fun edge => {domains := edge.domains,arguments := edge.arguments,goal := .constant "True" []})
  let domains ← kept.headDomains
  unless domains.length == carried.length do throw "proof loop head: invariant signature arity differs"
  for (name,domain) in carried.zip domains do
    let some binding := joined.point.kernel.locals.find? (·.name == name)
      | throw "proof loop head: carried place has no source declaration"
    let values ← heads.mapM fun head => do
      let some actual := head.kernel.locals.find? (·.name == name)
        | throw "proof loop head: actual carried place is absent"
      unless actual.ty == binding.ty do throw "proof loop head: carried type differs across predecessors"
      head.kernel.capture name
    joined ← joined.extend env definitions {origin := .sourceJoinValue first.id name,domain} values
    joined := {joined with point := {joined.point with kernel := {joined.point.kernel with
      locals := joined.point.kernel.locals.map fun l => if l.name == name then {l with value := some (.bound 0)} else l
      readable := if joined.point.kernel.readable.contains name then joined.point.kernel.readable
        else joined.point.kernel.readable ++ [name]}}}
  let values ← carried.mapM joined.point.kernel.capture
  let premise := apply (kept.shift carried.length).predicate values
  joined ← joined.extend env definitions
    {origin := .sourceJoinFact first.id joined.point.kernel.telescope.length,domain := premise}
    (heads.map fun _ => .bound 0)
  let values ← carried.mapM joined.point.kernel.capture
  let projected ← (kept.shift count).project env definitions (joined.point.kernel.telescope.map (·.domain)) values (.bound 0)
  let facts ← projected.mapM fun (id,_,proof) => do
    let some template := (kept.shift count).templates.find? (·.id == id)
      | throw "proof loop head: projected proof lost its family"
    let type := ProofLoop.applyFamily template.family values
    let domains := joined.point.kernel.telescope.map (·.domain)
    ProofKernel.check env {
      definitions,term := domains.foldr ProofKernel.Term.lam proof
      type := domains.foldr ProofKernel.Term.pi type}
    let some owner := owners.lookup id | throw "proof loop head: projected proof lost its declaration"
    pure ({origin := .named id,owner,type,proof} : ProofControl.VisibleFact)
  joined := {joined with point := {joined.point with source := {joined.point.source with
    facts := joined.point.source.facts ++ facts}}}
  return {joined,predecessors := heads}

end Proverb.ProofLoopHead
