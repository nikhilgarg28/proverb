/-
Lengths that a constant gives (`core.check.const.order`): the programs of
`CoreSpec.ConstAtLitmus`, each checked as a whole against the rule that
refuses it.

  lake env lean --run ConstantLengthTests.lean
-/
import Proverb.CoreSpec.ConstAtLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.ConstAtLitmus

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let base := KernelLitmus.withDecls base
  let result := fun (t : Case) => match (t.program base).checkWhole with
    | .error e => (t.expect == e.rule, toString e)
    | .ok _ => (t.expect == "ok", "ok")
  -- each program independently, in parallel; the results read in order
  let tasks := (cases base).map fun t => (t, Task.spawn fun _ => result t)
  let mut bad := 0
  for (t, task) in tasks do
    let (ok, got) := task.get
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {t.name}: {got}"
    (← IO.getStdout).flush
  IO.println s!"\n{tasks.length - bad} of {tasks.length} programs as expected"
  pure (if bad == 0 then 0 else 1)
