import Proverb.CoreSpec.Export
import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.IRRun
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  for (n, d, sig, body, want) in CellLitmus.sharedCases do
    let R := CellLitmus.sharedProgram base d sig body
    match R.check with
    | .ok _ =>
      let show_ (r : Run.Outcome) := match r with
        | .returned [.int v] => s!"{v}" | .stuck w => "stuck: " ++ w | _ => "other"
      IO.println s!"{n}: ok (want {want})"
      if want == "ok" then
        IO.println (show_ (Run.run R "main"))
        for l in [Erase.link R, Erase.link R .alwaysShare] do
          IO.println (match l with | .ok ir => show_ (IRRun.run ir) | .error e => e.message)
    | .error e => IO.println s!"{n}: {e} (want {want})"
