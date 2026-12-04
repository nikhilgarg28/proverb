import Proverb.EnumMatchLitmus
import Proverb.ProofJoin

open Proverb
private def require (message : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError message)
private def get {α} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let p := EnumMatchLitmus.sample 0 0
  let original := p.fns.head!
  let f := {original with body := some (.seq .skip original.body.get!)}
  let post := f.typedPostcondition.get!
  let raw ← get (TypedPostcondition.obligationPlan p.fns f post [] [] p [] true)
  let some (armBoundary,_) := raw.plan.points.find? (fun (boundary,state) =>
    boundary.phase == .before && state.telescope.getLast?.any (·.origin == .enumGuard [.seqRight] "One"))
      | throw (IO.userError "no actual arm boundary")
  let plan ← get (ProofControl.derive env p.fns f post [
    {boundary := {path := [.seqLeft],phase := .before},kind := .proofSite 0},
    {boundary := armBoundary,kind := .proofSite 1}] [] [] p)
  let some entry := plan.points.find? (·.id == 0) | throw (IO.userError "no entry")
  let some branch := plan.points.find? (·.id == 1) | throw (IO.userError "no arm")
  let flow : ProofJoin.FlowState := {joined := ← get (ProofJoin.mergeCommon env [] [entry]),predecessors := [entry]}
  let entered ← get (flow.enterEnumBranch env [] [branch])
  require "payloads are retained in the checked shared source state"
    (entered.joined.point.kernel.locals.any (fun b => b.name == "n" && b.value == some (.bound 1)) &&
      entered.joined.point.kernel.readable.contains "n")
  require "the selected variant is the only added control fact"
    (entered.joined.point.source.facts.length == 1 && entered.joined.point.source.facts[0]!.origin == .runtime (.enumGuard [.seqRight] "One"))
  require "ordinary advancement cannot silently cross the match"
    (!(flow.advanceStraight env [] [branch]).isOk)
  require "a finished match cannot masquerade as entering its arm"
    (!(flow.enterEnumBranch env [] [{branch with boundary := {path := [],phase := .after}}]).isOk)
  let changed := {branch with kernel := {branch.kernel with telescope := branch.kernel.telescope.map (fun b =>
    match b.origin with
    | .enumPayload .. => {b with domain := .constant "Bool" []}
    | _ => b)}}
  require "payload model disagreement cannot become an assumption"
    (!(flow.enterEnumBranch env [] [changed]).isOk)
  let changed := {branch with kernel := {branch.kernel with telescope := branch.kernel.telescope.map (fun b =>
    match b.origin with
    | .enumGuard path _ => {b with origin := .enumGuard path "Other"}
    | _ => b)}}
  require "a different arm origin cannot be substituted"
    (!(flow.enterEnumBranch env [] [changed]).isOk)
  IO.println "enum arm transport: payloads, exact guards, scope and wrong-model rejections passed"
