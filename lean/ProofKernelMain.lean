import Proverb.ProofKernel
open Lean Proverb.ProofKernel

/-- One request and one verdict per line. The import supplies only the fixed
prelude names admitted by ProofKernel.expression; no source declaration is
added unchecked. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Init}] {}
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := do
      let json ← Json.parse line
      let request ← fromJson? (α := Request) json
      check env request
    let json := match result with
      | .ok _ => Json.mkObj [("accept",.bool true)]
      | .error e => Json.mkObj [("accept",.bool false),("error",.str e)]
    output.putStrLn json.compress
