/-
The instances a program needs (`gen.recursion`): the programs of
`CoreSpec.InstanceLitmus`, each checked by the executable chapter 13 checker,
which accepts them all, and then by the check on instances, against the
function whose need is refused.

  lake env lean --run InstanceTests.lean
-/
import Proverb.CoreSpec.InstanceLitmus
import Proverb.CoreSpec.Export
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.InstanceLitmus

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let base := KernelLitmus.withDecls base
  let result := fun (t : Case) =>
    let P := program base t
    match P.check, Instances.checkAt P with
    | .error e, _ => (false, toString e)
    | .ok _, .ok _ => (t.refused.isNone, "ok")
    | .ok _, .error e => (t.refused == some e.decl, toString e)
  -- each program independently, in parallel; the results read in order
  let tasks := cases.map fun t => (t, Task.spawn fun _ => result t)
  let mut bad := 0
  for (t, task) in tasks do
    let (ok, got) := task.get
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {t.name}: {got}"
    (← IO.getStdout).flush
  IO.println s!"\n{cases.length - bad} of {cases.length} programs as expected"
  pure (if bad == 0 then 0 else 1)
