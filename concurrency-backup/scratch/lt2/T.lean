/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on the
programs of `CoreSpec.KernelLitmus`, each against the rule it expects.

  lake exe test-core-spec-kernel [part of a program's name]
-/
import Proverb.CoreSpec.Syntax
import Proverb.CoreSpec.Context
import Proverb.CoreSpec.Rules
import Proverb.CoreSpec.Lemmas
import Proverb.CoreSpec.Examples
import Proverb.CoreSpec.Exec
import Proverb.CoreSpec.ExecExamples
import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.Prim
import Proverb.CoreSpec.Run
import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Layout
import Proverb.CoreSpec.IRRun
import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.Exact
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.PrimRunLitmus
import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.MemRunLitmus
import Proverb.CoreSpec.MemBlockLitmus
import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.ReinterpretLitmus
import Proverb.CoreSpec.StaticMutLitmus
import Proverb.CoreSpec.AtomicLitmus
import Proverb.CoreSpec.StaticLitmus
import Proverb.CoreSpec.ConstParamLitmus
import Proverb.CoreSpec.TraitValueLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Print
import Proverb.CoreSpec.TermStore
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
def main : IO UInt32 := do
  let env ← Proverb.ProofKernel.initial
  let base := Exact.withExactTypes (Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters (Shares.withTypeIds { env }))))))
  let mut bad := 0
  for (t, (name, R)) in (ReinterpretLitmus.cases (withDecls base)).zip (ReinterpretLitmus.programs base) do
    let got := match R.check with | .ok _ => "ok" | .error e => e.rule
    unless got == t.expect do IO.println s!"FAIL {name}: {got}"; bad := bad + 1
  for ((_, _, _, want), (name, R)) in CellLitmus.runs.zip ((CellLitmus.programs base).drop CellLitmus.cases.length) do
    let gives (r : Run.Outcome) : Bool := match r with
      | .returned [.int v] => v == want
      | _ => false
    unless R.check.isOk && gives (Run.run R "main") &&
        ([Erase.link R, Erase.link R .alwaysShare].all fun
          | .ok ir => gives (IRRun.run ir)
          | .error _ => false) do
      IO.println s!"FAIL {name}"
      bad := bad + 1
  for (name, R) in (CellLitmus.programs base).drop (CellLitmus.cases.length + CellLitmus.runs.length) do
    unless R.check matches .error { rule := "core.check.prim", .. } do
      IO.println s!"FAIL {name}"
      bad := bad + 1
  IO.println s!"reinterpret {(ReinterpretLitmus.cases (withDecls base)).length}, runs {CellLitmus.runs.length}, bad {bad}"
  return 0
