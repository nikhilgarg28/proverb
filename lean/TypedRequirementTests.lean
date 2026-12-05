import Proverb.TypedRequirementLitmus

open Proverb Proverb.TypedRequirementLitmus
def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let run := fun fs rs => TypedPostcondition.checkOrdinaryRequirements env {fns := fs} rs
  let req := [("read",pre)]
  let good := run [reader,caller 7] req
  unless good.isOk do throw (IO.userError s!"a valid call and entry proof failed: {repr good}")
  let overwritten := {reader with body := some (.seq
    (.assign (.loc "x") (.use (.nat 8))) (.ret (.copy (.loc "x")) []))}
  for (message,result) in [
    ("unmet call obligation",run [reader,caller 8] req),
    ("overwriting a parameter cannot retarget its entry fact",run [overwritten] req),
    ("body lacks its entry assumption",run [reader] []),
    ("unused malformed requirement",run [reader] [("read",n)]),
    ("unknown declaration",run [reader] [("absent",pre)]),
    ("duplicate declaration",run [reader] (req ++ req)),
    ("unchecked caller",run [reader,{caller 8 with typedPostcondition := none}] req)] do
    if result.isOk then throw (IO.userError s!"unexpected acceptance: {message}")
  IO.println "typed requirements: checked direct call, entry assumption, and seven rejection cases"
