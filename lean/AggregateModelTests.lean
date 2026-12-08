import Proverb.AggregateModelLitmus
open Proverb
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for t in AggregateModelLitmus.tests do
    let result := checkProgram t.prog (some env)
    unless result.isOk == t.accept do throw (IO.userError s!"{t.name}: {repr result}")
  unless AggregateModelLitmus.generatedChecks env 1000 do throw (IO.userError "aggregate generated checks")
  unless AggregateModelLitmus.generatedIndexedChecks env 64 do throw (IO.userError "indexed aggregate generated checks")
  IO.println s!"aggregate certificates: {AggregateModelLitmus.tests.length} fixed and 1064 generated cases passed"
