import Proverb.EnumModelLitmus

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  for (argument,accepted) in [(Proverb.ProofKernel.Term.constant "Nat" [],true),
      (.constant "False" [],false),(.bound 0,false),(.nat "7",false)] do
    let declaration : Proverb.EnumDecl := {
      name := "Empty",variants := [("Only",[])]
      modelOrigin := some {name := "Original",arguments := [argument]}}
    let p : Proverb.Program := {enums := [declaration]}
    unless (Proverb.checkProgram p (some env)).isOk == accepted do
      throw (IO.userError "unused enum metadata bypassed whole-program validation")
    unless !(Proverb.checkProgram p none).isOk do
      throw (IO.userError "enum model metadata requires a kernel environment")
    let template : Proverb.Program := {genericEnums := [{parameters := [{name := "T"}],definition := declaration}]}
    unless !(Proverb.checkProgram template (some env)).isOk do
      throw (IO.userError "generic enum template may not override model origin")
  for test in Proverb.EnumModelLitmus.tests do
    let result := Proverb.checkProgram test.prog (some env)
    unless result.isOk == test.accept do
      throw (IO.userError s!"{test.name}: {repr result}")
  unless Proverb.EnumModelLitmus.generatedChecks env 1000 do
    throw (IO.userError "generated enum model verdict differs")
  IO.println "enum model core: 32 fixtures and 1000 generated cases passed"
