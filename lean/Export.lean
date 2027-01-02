/-
Writes the chapter 13 programs (`CoreSpec.Export`), each with its text
(`CoreSpec.Print`): a prelude and one file per program.

  export chapter13 <dir> [<start of a name>..]
  export fuzz <first seed> <count> <dir>
  export views <first seed> <count> <dir>

`export chapter13` writes the programs whose names start with one of those
given, or every program: each as `<name>.accept.json` or `<name>.reject.json`,
or as `<name>.check.json` if it is accepted but erasure cannot lower it yet.

`export fuzz` writes the random programs of `CoreSpec.Kernel.Fuzz`, one
per seed, and for each seed a mutant with one planted mistake, the kind
cycling with the seed. Each program is meant to be accepted, and each
mutant rejected under the rule its mistake breaks: any other verdict is
reported and fails the command.

`export views` writes just the positive programs of `ViewFuzz`. Run
`cargo xtask diff-run --corpus <dir>` to compare both interpreters and
the backends on the same writes, with CC selecting the C compiler.

This is tooling. It is not part of what is proved, and its functions need
not be total.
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
import Proverb.CoreSpec.Fuzz
import Proverb.CoreSpec.ViewFuzz
import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.MemRunLitmus
import Proverb.CoreSpec.MemBlockLitmus
import Proverb.CoreSpec.CellLitmus
import Proverb.CoreSpec.StaticMutLitmus
import Proverb.CoreSpec.ReinterpretLitmus
import Proverb.CoreSpec.AtomicLitmus
import Proverb.CoreSpec.StaticLitmus
import Proverb.CoreSpec.ConstParamLitmus
import Proverb.CoreSpec.TraitValueLitmus
import Proverb.CoreSpec.Instances
import Proverb.CoreSpec.InstanceLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Print
import Proverb.CoreSpec.TermStore
open Proverb

namespace Export

def slug (s : String) : String :=
  let cs := s.toList.map fun c => if c.isAlphanum then c.toLower else '-'
  let rec squeeze : List Char → List Char
    | '-' :: '-' :: rest => squeeze ('-' :: rest)
    | c :: rest => c :: squeeze rest
    | [] => []
  String.ofList (((squeeze cs).dropWhile (· == '-')).reverse.dropWhile (· == '-')).reverse

end Export

/-- The prelude every exported program is checked against. -/
def Export.base (env : Lean.Environment) : CoreSpec.Kernel.Program :=
  CoreSpec.Kernel.Exact.withExactTypes (CoreSpec.Kernel.Lists.withLists (CoreSpec.Kernel.Integers.withIntegers (CoreSpec.Kernel.Pointers.withPointers (CoreSpec.Kernel.Shares.withWitnesses (CoreSpec.Kernel.Shares.withCharters (CoreSpec.Kernel.Shares.withTypeIds {env}))))))

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fuzz", first, count, dir] | ["views", first, count, dir] =>
      let kind := args.headD ""
      let views := kind == "views"
      let (some first, some count) := (first.toNat?, count.toNat?)
        | IO.eprintln "usage: export (fuzz|views) <first seed> <count> <dir>"; pure 1
      let env ← Proverb.ProofKernel.initial
      IO.FS.createDirAll dir
      let base := Export.base env
      let prelude := base.exported
      IO.FS.writeFile s!"{dir}/prelude.json" ((Lean.toJson prelude).compress ++ "\n")
      let mut rejected := 0
      for seed in List.range' first count do
        let name := s!"{kind}-{seed}"
        let program := if views then CoreSpec.Kernel.ViewFuzz.program base seed
          else CoreSpec.Kernel.Fuzz.program base seed
        let f ← match CoreSpec.Kernel.fixture prelude name program with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        if !f.accept then
          rejected := rejected + 1
          IO.eprintln s!"{name}: rejected: {f.error}"
        IO.FS.writeFile s!"{dir}/{name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{name}.{kind}.core" (CoreSpec.Print.program f.program)
        if views then continue
        -- One mutant a seed, its mistake cycling with the seed.
        let ms := CoreSpec.Kernel.Fuzz.Mistake.all
        for m in [ms.getD (seed % ms.length) default] do
          let name := s!"fuzz-{seed}-{m.slug}"
          let f ← match CoreSpec.Kernel.fixture prelude name (CoreSpec.Kernel.Fuzz.program base seed (some m)) with
            | .ok f => pure f
            | .error e => throw (IO.userError s!"{name}: {e}")
          match f.error with
          | some e =>
            if e.rule != m.rule then
              rejected := rejected + 1
              IO.eprintln s!"{name}: rejected under {e.rule}, not {m.rule}: {e.detail}"
            IO.FS.writeFile s!"{dir}/{name}.reject.json" ((Lean.toJson f).compress ++ "\n")
            IO.FS.writeFile s!"{dir}/{name}.reject.core" (CoreSpec.Print.program f.program)
          | none =>
            rejected := rejected + 1
            IO.eprintln s!"{name}: accepted, with a planted mistake (see {name}.planted.core)"
            IO.FS.writeFile s!"{dir}/{name}.planted.core" (CoreSpec.Print.program f.program)
      let mutants := if views then "" else s!" and {count} with a planted mistake"
      IO.println s!"wrote {count} programs{mutants} to {dir}, {rejected} wrong verdicts"
      pure (if rejected == 0 then 0 else 1)
  | "chapter13" :: dir :: prefixes =>
      let env ← Proverb.ProofKernel.initial
      IO.FS.createDirAll dir
      let base := Export.base env
      let prelude := base.exported
      IO.FS.writeFile s!"{dir}/prelude.json" ((Lean.toJson prelude).compress ++ "\n")
      let programs := CoreSpec.Kernel.KernelLitmus.programs base
        ++ CoreSpec.Kernel.KernelLitmus.erasedCallPrograms base
        ++ CoreSpec.Kernel.PrimRunLitmus.programs base
        ++ CoreSpec.Kernel.GenericRunLitmus.programs base
        ++ CoreSpec.Kernel.MemRunLitmus.programs base
        ++ CoreSpec.Kernel.ConstParamLitmus.programs base
        ++ CoreSpec.Kernel.MemBlockLitmus.programs base
        ++ CoreSpec.Kernel.CellLitmus.madePrograms base
        ++ CoreSpec.Kernel.CellLitmus.arrayPrograms base
        ++ CoreSpec.Kernel.CellLitmus.programs base
        ++ CoreSpec.Kernel.StaticMutLitmus.programs base
        ++ CoreSpec.Kernel.ReinterpretLitmus.programs base
        ++ CoreSpec.Kernel.AtomicLitmus.programs base
        ++ CoreSpec.Kernel.StaticLitmus.programs base
        ++ CoreSpec.Kernel.TraitValueLitmus.programs base
        ++ CoreSpec.Kernel.InstanceLitmus.programs base
      let programs := programs.map fun (name, P) =>
        (name, fun () => CoreSpec.Kernel.fixture prelude name P P.checkWhole)
      let fills := (CoreSpec.Kernel.KernelLitmus.fillPrograms base).map fun (name, P) =>
        (name, fun () => CoreSpec.Kernel.fillFixture prelude name P)
      let chosen := (programs ++ fills).filter fun (name, _) => prefixes.isEmpty || prefixes.any (name.startsWith ·)
      -- each program independently, in parallel; the files written in order
      let tasks := chosen.map fun (name, fixture) => (name, Task.spawn fun _ => do
        let f ← fixture ()
        let kind := if !f.accept then "reject"
          else if name.startsWith "made statics, " || name.startsWith "made arrays, " || (CoreSpec.Kernel.InstanceLitmus.onlyChecked ++ CoreSpec.Kernel.KernelLitmus.onlyChecked).contains name then "check"
          else "accept"
        pure (kind, (Lean.toJson f).compress, CoreSpec.Print.program f.program))
      for (name, task) in tasks do
        let (kind, json, text) ← match task.get with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.json" (json ++ "\n")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.core" text
      IO.println s!"wrote {chosen.length} programs to {dir}"
      pure 0
  | _ =>
      IO.eprintln "usage: export chapter13 <dir> [<start of a name>..] | export (fuzz|views) <first seed> <count> <dir>"
      pure 1
