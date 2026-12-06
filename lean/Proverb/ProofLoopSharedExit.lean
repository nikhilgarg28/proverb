import Proverb.ProofLoopExit

/-! A shared source exit over the original outer context, fresh current values
and explicitly carried named proofs. Historical proof captures are separate
from current runtime contents. The frontend must enumerate every actual break
and reconstruct the complete ordinary loop certificate. -/
namespace Proverb.ProofLoopSharedExit
abbrev Term := ProofKernel.Term
private def apply (fn : Term) (arguments : List Term) := arguments.foldl ProofKernel.Term.app fn

def derive (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (outer : ProofControl.SourcePoint) (points : List ProofControl.SourcePoint)
    (outerArguments : List (List Term)) (changed : List String) (keptIds : List Nat)
    (templates : List ProofLoop.KeptTemplate := [])
    : Except String ProofJoin.FlowState := do
  let first :: _ := points | throw "proof loop exit: no continuing break"
  unless points.length == outerArguments.length do throw "proof loop exit: predecessor arity differs"
  unless changed.eraseDups == changed && keptIds.eraseDups == keptIds do
    throw "proof loop exit: duplicated place or proof declaration"
  unless (templates.map (·.id)).eraseDups.length == templates.length &&
      templates.all (fun t => keptIds.contains t.id) do
    throw "proof loop exit: mismatched kept templates"
  unless points.all (fun p => p.id == first.id && p.boundary == first.boundary &&
      p.source.scopes == outer.source.scopes) do
    throw "proof loop exit: source site or lexical cleanup differs"
  let domains := outer.kernel.telescope.map (·.domain)
  let edges := (points.zip outerArguments).map fun (point,arguments) => ({
    domains := point.kernel.telescope.map (·.domain),arguments} : ProofJoin.Edge)
  discard <| ProofJoin.instantiate env definitions
    {domains,goal := .constant "True" [],proof := .constant "True.intro" []}
    (edges.map fun e => {domains := e.domains,arguments := e.arguments,goal := .constant "True" []})
  let isKept := fun (fact : ProofControl.VisibleFact) => match fact.origin with
    | .named id => keptIds.contains id
    | _ => false
  for id in keptIds do
    let [declared] := outer.source.facts.filter (·.origin == .named id)
      | throw "proof loop exit: kept proof has no outer declaration"
    for point in points do
      let [fact] := point.source.facts.filter (·.origin == .named id)
        | throw "proof loop exit: an actual break lacks the named proof"
      unless fact.owner == declared.owner && outer.source.scopes.contains fact.owner do
        throw "proof loop exit: kept proof changed lexical owner"
  for fact in outer.source.facts do
    let .named id := fact.origin | continue
    if keptIds.contains id then continue
    for (point,edge) in points.zip edges do
      let [actual] := point.source.facts.filter (·.origin == .named id)
        | throw "proof loop exit: retained outer proof disappeared"
      unless actual.owner == fact.owner do throw "proof loop exit: retained proof changed owner"
      let expected ← ProofJoin.substitute edge.arguments fact.type
      ProofKernel.check env {
        definitions,term := edge.domains.foldr ProofKernel.Term.lam actual.proof
        type := edge.domains.foldr ProofKernel.Term.pi expected}
  let initial := {outer with
    id := first.id,boundary := first.boundary
    source := {outer.source with facts := outer.source.facts.filter (fun f => !isKept f)}}
  let mut joined : ProofJoin.JoinedPoint := {point := initial,edges}
  for name in changed do
    let some binding := joined.point.kernel.locals.find? (·.name == name)
      | throw "proof loop exit: changed place has no outer declaration"
    let domain ← RuntimeModel.captured env definitions (joined.point.kernel.telescope.map (·.domain)) joined.point.kernel.models binding.ty binding.value
    let values ← points.mapM fun point => do
      let some actual := point.kernel.locals.find? (·.name == name)
        | throw "proof loop exit: current place disappeared"
      unless actual.ty == binding.ty do throw "proof loop exit: current place changed type"
      point.kernel.capture name
    joined ← joined.extend env definitions
      {origin := .sourceJoinValue first.id name,domain} values
    joined := {joined with point := {joined.point with kernel := {joined.point.kernel with
      locals := joined.point.kernel.locals.map fun l =>
        if l.name == name then {l with value := some (.bound 0)} else l
      readable := if joined.point.kernel.readable.contains name then joined.point.kernel.readable
        else joined.point.kernel.readable ++ [name]}}}
  for binding in joined.point.kernel.locals do
    if changed.contains binding.name then continue
    let actuals ← points.mapM fun point => do
      let some actual := point.kernel.locals.find? (·.name == binding.name)
        | throw "proof loop exit: outer place disappeared"
      unless actual.ty == binding.ty && point.kernel.readable.contains binding.name ==
          joined.point.kernel.readable.contains binding.name do
        throw "proof loop exit: outer place type or availability differs"
      pure actual
    match binding.value with
    | none => unless actuals.all (·.value.isNone) do throw "proof loop exit: unavailable outer place changed"
    | some value =>
      for (actual,edge) in actuals.zip joined.edges do
        let some actual := actual.value | throw "proof loop exit: outer capture disappeared"
        let model ← ProofJoin.substitute edge.arguments (← RuntimeModel.captured env definitions (joined.point.kernel.telescope.map (·.domain)) joined.point.kernel.models binding.ty binding.value)
        let expected ← ProofJoin.substitute edge.arguments value
        let equation := apply (.constant "Eq" [1]) [model,expected,actual]
        let proof := apply (.constant "Eq.refl" [1]) [model,actual]
        ProofKernel.check env {
          definitions,term := edge.domains.foldr ProofKernel.Term.lam proof
          type := edge.domains.foldr ProofKernel.Term.pi equation}
  let selected := points.map fun point => {point with source := {point.source with
    facts := point.source.facts.filter isKept,rewrites := []}}
  for template in templates do
    let witnesses ← selected.mapM fun point => do
      let [witness] := point.source.facts.filter (·.origin == .named template.id)
        | throw "proof loop exit: missing kept witness"
      pure witness
    let values ← changed.mapM joined.point.kernel.capture
    let depth := joined.point.kernel.telescope.length
    let domain := apply (ProofLoop.shift (depth - domains.length) template.family) values
    -- Prefer the written proposition when each actual stored proof proves
    -- it at the current exit model. Otherwise keep the historical proof.
    if let .ok checked := joined.extend env definitions
        {origin := .sourceJoinFact joined.point.id depth, domain} (witnesses.map (·.proof)) then
      let fact := {witnesses.head! with type := ProofLoop.shift 1 domain,proof := .bound 0}
      joined := {checked with
        point := {checked.point with source := {checked.point.source with
          facts := checked.point.source.facts ++ [fact]}}}
  joined ← ProofJoin.mergeNamedInto env definitions joined selected
  return {joined,predecessors := points}

end Proverb.ProofLoopSharedExit
