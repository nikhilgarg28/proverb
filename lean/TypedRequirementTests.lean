import Proverb.TypedRequirementLitmus

open Proverb Proverb.TypedRequirementLitmus
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let run := fun fs => checkProgram {fns := fs} (some env)
  let falseP := ProofKernel.Term.constant "False" []
  let trueP := ProofKernel.Term.constant "True" []
  let impossible : FnDecl := {
    name := "empty", ret := .int 32, body := some .eliminateFalse,
    typedPostcondition := some {
      requirement := some falseP, condition := .lam n trueP,
      proof := .lam falseP (.bound 0)}}
  unless (run [impossible]).isOk do throw (IO.userError "failed to eliminate False")
  for forged in [{impossible with typedPostcondition := none},
      {impossible with typedPostcondition := impossible.typedPostcondition.map fun spec =>
        {spec with requirement := some trueP, proof := .lam trueP (.bound 0)}}] do
    if (run [forged]).isOk then throw (IO.userError "eliminated False without a proof")
  let checked := {reader with typedPostcondition := reader.typedPostcondition.map fun post => {post with requirement := some pre}}
  let fs := [checked,caller 7]
  let good := run fs
  unless good.isOk do throw (IO.userError s!"a valid call and entry proof failed: {repr good}")
  for f in fs do
    let result := TypedPostcondition.obligationPlan fs f f.typedPostcondition.get! (program := {fns := fs}) (control := true)
    if let .error reason := result then
      throw (IO.userError s!"{f.name}: scoped proof plan failed to reconstruct the core obligation: {reason}")
  let overwritten := {checked with body := some (.seq
    (.assign (.loc "x") (.use (.nat 8))) (.ret (.copy (.loc "x")) []))}
  for (message,result) in [
    ("unmet call obligation",run [checked,caller 8]),
    ("overwriting a parameter cannot retarget its entry fact",run [overwritten]),
    ("body lacks its entry assumption",run [reader]),
    ("unused malformed requirement",run [{checked with typedPostcondition := checked.typedPostcondition.map fun p => {p with requirement := some n}}]),
    ("unknown declaration",run [caller 7]),
    ("duplicate declaration",run [checked,checked]),
    ("unchecked caller",run [checked,{caller 8 with typedPostcondition := none}])] do
    if result.isOk then throw (IO.userError s!"unexpected acceptance: {message}")
  let some mutableProgram := tests.find? (·.name == "caller uses the checked final model after a mutable call")
    | throw (IO.userError "mutable call fixture missing")
  for f in mutableProgram.prog.fns do
    let result := TypedPostcondition.obligationPlan mutableProgram.prog.fns f f.typedPostcondition.get!
      (program := mutableProgram.prog) (control := true)
    if let .error reason := result then
      throw (IO.userError s!"{f.name}: scoped mutable-call proof plan disagrees: {reason}")
  IO.println "typed requirements: checked direct call, entry assumption, and seven rejection cases"
