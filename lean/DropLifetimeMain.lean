import Proverb.CoreSpec.DropLifetimeLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
def main : IO Unit := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  for l in DropLifetimeLitmus.report (KernelLitmus.withDecls base) do IO.println l
