import Reference.ProofPlan
open Lean

/-- One core proof-plan request and one exact-context response per line. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let result := match Json.parse line with
      | .ok request => Reference.ProofPlan.response request
      | .error why => Json.mkObj [("ok",.bool false),("kind",.str "invalid"),("error",.str why)]
    output.putStrLn result.compress
    output.flush
