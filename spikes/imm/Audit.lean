import Lean
import Negative

open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`IMM,`Laws,`Serial,`Lower,`Dependency,`Program,`Corp,`Heap,`Runtime,
    `Integration,`Custody,`LLVM,`Negative]
  let mut count : Nat := 0
  let mut checked := #[]
  for (name,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    unless mods.contains env.header.moduleNames[i.toNat]! do continue
    if info.isAxiom then throwError "new axiom {name}"
    if info.isTheorem then
      count := count + 1
      let used ← Lean.collectAxioms name
      for ax in used do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      checked := checked.push name
  for name in [`LLVM.refineCompleted,`LLVM.correctResult,`Demo.allCompleted,`Controls.invalidRewrite,
      `Runtime.resumeSafe,`IMM.Lowering.Skeleton.refines] do
    unless checked.contains name do throwError "missed {name}"
  logInfo m!"Audit passed for {count} theorem declarations including generated lemmas."
#print axioms Controls.invalidRewrite
#print axioms LLVM.refineCompleted
#print axioms LLVM.completesSC
#print axioms Runtime.resumeSafe
#print axioms Demo.endToEnd
#print axioms IMM.Lowering.Skeleton.refines
