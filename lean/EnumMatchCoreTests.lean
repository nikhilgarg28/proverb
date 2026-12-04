import Proverb.EnumMatchLitmus

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for test in Proverb.EnumMatchLitmus.tests do
    let result := Proverb.checkProgram test.prog (some env)
    unless result.isOk == test.accept do
      throw (IO.userError s!"{test.name}: {repr result}")
  unless Proverb.EnumMatchLitmus.generatedChecks env 1000 do
    throw (IO.userError "generated enum match verdict differs")
  IO.println "enum match core: 54 fixtures and 1000 generated cases passed"
