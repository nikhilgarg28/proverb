import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Exact
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Exported
import Proverb.CoreSpec.Run
import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.IRRun
open Proverb Proverb.CoreSpec Proverb.CoreSpec.Kernel
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds {env}))))))
  for (t, (n, P)) in CellLitmus.cases.zip (CellLitmus.programs base) do
    let (got, rule) := match P.check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    IO.println s!"{if rule == t.expect then "ok  " else "FAIL"} {n}: {got}"
  let ps := (CellLitmus.programs base).drop CellLitmus.cases.length
  for ((_, _, _, want), (n, P)) in CellLitmus.runs.zip ps do
    let chk := match P.check with | .ok _ => "ok" | .error e => toString e
    let show' (r : Run.Outcome) : String := match r with | .returned [.int v] => s!"{v}" | .returned _ => "other" | .aborted => "abort" | .stuck w => s!"stuck {w}" | .outOfFuel => "fuel"
    let ir (m) := match m with | .ok ir => show' (IRRun.run ir) | .error e => s!"no IR: {e.message}"
    IO.println s!"{n} want {repr want}: check {chk}; run {show' (Run.run P "main")}; ir {ir (Erase.link P)}; shared {ir (Erase.link P .alwaysShare)}"
  for (n, P) in ps.drop CellLitmus.runs.length do
    IO.println s!"{n}: {match P.check with | .ok _ => "ACCEPTED" | .error e => e.rule}"
#eval main
