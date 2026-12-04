import Proverb.EnumMatchLitmus

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  -- The body and witness collude: both pretend the One arm selected Other.
  -- Only the actual pattern-derived premise prevents this forged certificate.
  unless !(Proverb.checkProgram (Proverb.EnumMatchLitmus.sample 0 8) (some env)).isOk do
    throw (IO.userError "a forged selected-variant premise accepted a changed tag")
  IO.println "forged selected-variant premise rejected"
