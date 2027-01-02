import Proverb.CoreSpec.Export
import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.StaticLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let P := withDecls base
  let mut bad := 0
  let all := StaticLitmus.cases.map (·.1) ++ StaticMutLitmus.cases.map (·.1) ++ CellLitmus.cases
  for t in all do
    let got := match (traitProgram P t).check with | Except.ok _ => "ok" | Except.error e => e.rule
    if got != t.expect then bad := bad + 1; IO.println s!"{t.name}: {got}, not {t.expect}"
  IO.println s!"{all.length} cases, {bad} differ"
