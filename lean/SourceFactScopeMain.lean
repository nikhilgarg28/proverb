import Reference.SourceFactScope
open Lean

def main : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let environment ← Lean.importModules #[{module := `Init}] {}
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := match Json.parse line with
      | .ok request => Reference.SourceFactScope.response request (some environment)
      | .error why => Json.mkObj [("ok",.bool false),("kind",.str "invalid"),("error",.str why)]
    output.putStrLn result.compress
    output.flush
