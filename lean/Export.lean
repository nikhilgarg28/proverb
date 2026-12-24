/-
Writes the chapter 13 programs (`CoreSpec.Export`), each with its text
(`CoreSpec.Print`): a prelude and one file per program.

  export chapter13 <dir> [<text>]
  export fuzz <first seed> <count> <dir>

With a text, `export chapter13` writes only the programs whose names hold it.

`export fuzz` writes the random programs of `CoreSpec.Kernel.Fuzz`, one
per seed, and for each seed a mutant with one planted mistake, the kind
cycling with the seed. Each program is meant to be accepted, and each
mutant rejected under the rule its mistake breaks: any other verdict is
reported and fails the command.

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
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.PrimRunLitmus
import Proverb.CoreSpec.Fuzz
import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.MemRunLitmus
import Proverb.CoreSpec.InlineBlockLitmus
import Proverb.CoreSpec.StaticBlockLitmus
import Proverb.CoreSpec.ConstParamLitmus
import Proverb.CoreSpec.TraitValueLitmus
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
  CoreSpec.Kernel.Lists.withLists (CoreSpec.Kernel.Integers.withIntegers (CoreSpec.Kernel.Pointers.withPointers (CoreSpec.Kernel.Shares.withWitnesses (CoreSpec.Kernel.Shares.withCharters (CoreSpec.Kernel.Shares.withTypeIds {env})))))

def main (args : List String) : IO UInt32 := do
  match args with
  | ["fuzz", first, count, dir] =>
      let (some first, some count) := (first.toNat?, count.toNat?)
        | IO.eprintln "usage: export fuzz <first seed> <count> <dir>"; pure 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      IO.FS.createDirAll dir
      let base := Export.base env
      let prelude := base.exported
      IO.FS.writeFile s!"{dir}/prelude.json" ((Lean.toJson prelude).compress ++ "\n")
      let mut rejected := 0
      for seed in List.range' first count do
        let name := s!"fuzz-{seed}"
        let f ← match CoreSpec.Kernel.fixture prelude name (CoreSpec.Kernel.Fuzz.program base seed) with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        if !f.accept then
          rejected := rejected + 1
          IO.eprintln s!"{name}: rejected: {f.error}"
        IO.FS.writeFile s!"{dir}/{name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{name}.{kind}.core" (CoreSpec.Print.program f.program)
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
      IO.println s!"wrote {count} programs and {count} with a planted mistake to {dir}, {rejected} wrong verdicts"
      pure (if rejected == 0 then 0 else 1)
  | "chapter13" :: dir :: only =>
      let wanted (name : String) := only.all fun text => (name.splitOn text).length > 1
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      IO.FS.createDirAll dir
      let base := Export.base env
      let prelude := base.exported
      IO.FS.writeFile s!"{dir}/prelude.json" ((Lean.toJson prelude).compress ++ "\n")
      let programs := CoreSpec.Kernel.KernelLitmus.programs base
        ++ CoreSpec.Kernel.KernelLitmus.erasedCallPrograms base
        ++ CoreSpec.Kernel.PrimRunLitmus.programs base
        ++ CoreSpec.Kernel.GenericRunLitmus.programs base
        ++ CoreSpec.Kernel.MemRunLitmus.programs base
        ++ CoreSpec.Kernel.StaticBlockLitmus.programs base
        ++ CoreSpec.Kernel.ConstParamLitmus.programs base
        ++ CoreSpec.Kernel.InlineBlockLitmus.programs base
        ++ CoreSpec.Kernel.TraitValueLitmus.programs base
      let programs := programs.filter (wanted ·.1)
      for (name, P) in programs do
        let f ← match CoreSpec.Kernel.fixture prelude name P with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.core" (CoreSpec.Print.program f.program)
      let fills := (CoreSpec.Kernel.KernelLitmus.fillPrograms base).filter (wanted ·.1)
      for (name, P) in fills do
        let f ← match CoreSpec.Kernel.fillFixture prelude name P with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.core" (CoreSpec.Print.program f.program)
      IO.println s!"wrote {programs.length + fills.length} programs to {dir}"
      pure 0
  | _ =>
      IO.eprintln "usage: export chapter13 <dir> [<text>] | export fuzz <first seed> <count> <dir>"
      pure 1
