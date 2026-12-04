import Proverb.EnumLoopLitmus

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let p := Proverb.EnumLoopLitmus.sample 0 8
  if (Proverb.checkProgram p (some env)).isOk then
    throw (IO.userError "a forged loop variant premise accepted a changed tag")
  IO.println "forged loop variant premise rejected"
