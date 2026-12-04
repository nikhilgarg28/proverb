import Proverb.ProofLoopSharedExit

/-! A failed while-condition is an explicit exit fact. Every continuing exit
must supply its own checked witness; an explicit break supplies none. The
fact is abstracted over current exit values, never an iteration-private value.
This helper checks certificates, not the frontend's classification of syntax. -/
namespace Proverb.ProofLoopCondition
abbrev Term := ProofKernel.Term

def retain (env : Lean.Environment) (definitions : List ProofKernel.Definition)
    (flow : ProofJoin.FlowState)
    (conditions : List (Option (Term × Term))) : Except String ProofJoin.FlowState := do
  unless conditions.length == flow.joined.edges.length && !conditions.isEmpty do
    throw "proof loop condition: missing exit predecessor"
  if conditions.any Option.isNone then return flow
  let site := flow.joined.point.id
  let facts := conditions.map Option.get!
  let domain ← ProofJoin.abstractImages flow.joined.edges (facts.map Prod.fst)
  let domains := flow.joined.point.kernel.telescope.map (·.domain)
  ProofKernel.check env {
    definitions,term := domains.foldr ProofKernel.Term.lam domain
    type := domains.foldr ProofKernel.Term.pi (.sort 0)}
  let some owner := flow.joined.point.source.scopes.getLast?
    | throw "proof loop condition: no enclosing source scope"
  let joined ← flow.joined.extend env definitions
    {origin := .sourceJoinFact site 0,domain} (facts.map Prod.snd)
  let fact : ProofControl.VisibleFact := {
    origin := .anonymous site,owner
    type := ProofLoop.shift 1 domain,proof := .bound 0}
  return {flow with joined := {joined with point := {joined.point with
    source := {joined.point.source with facts := joined.point.source.facts ++ [fact]}}}}
end Proverb.ProofLoopCondition
