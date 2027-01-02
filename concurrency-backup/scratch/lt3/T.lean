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
  for (name, R) in (GenericRunLitmus.programs base).filter (fun p => (p.1.splitOn "scope").length > 1) do
    let sh (r : Run.Outcome) : String := match r with
      | .returned [.int v] => s!"{v}"
      | .returned _ => "other value"
      | _ => "stuck"
    IO.println s!"{name}: check {match R.check with | .ok _ => "ok" | .error e => e.rule ++ " " ++ e.detail} run {sh (Run.run R "main")}"
    for ir in [Erase.link R, Erase.link R .alwaysShare] do
      match ir with
      | .ok ir => IO.println s!"  ir {sh (IRRun.run ir)}"
      | .error _ => IO.println "  no ir"
  return 0
