import Proverb.SignedModelLitmus
open Proverb
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for test in SignedModelLitmus.tests do
    let result := checkProgram test.prog (some env)
    unless result.isOk == test.accept do
      throw (IO.userError s!"{test.name}: {repr result}")
  IO.println s!"signed models: {SignedModelLitmus.tests.length} independent acceptance/rejection checks passed"
