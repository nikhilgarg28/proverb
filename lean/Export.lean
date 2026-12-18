/-
Writes the chapter 13 programs (`CoreSpec.Export`), each with its text
(`CoreSpec.Print`): a prelude and one file per program.

  export chapter13 <dir>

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
import Proverb.CoreSpec.Deeds
import Proverb.CoreSpec.DeedLitmus
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.PrimRunLitmus
import Proverb.CoreSpec.GenericRunLitmus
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

def main (args : List String) : IO UInt32 := do
  match args with
  | ["chapter13", dir] =>
      Lean.initSearchPath (← Lean.findSysroot)
      let env ← Lean.importModules #[{module := `Init}] {}
      IO.FS.createDirAll dir
      let base := CoreSpec.Kernel.Lists.withLists (CoreSpec.Kernel.Integers.withIntegers (CoreSpec.Kernel.Pointers.withPointers (CoreSpec.Kernel.DeedLitmus.withWitnesses (CoreSpec.Kernel.Deeds.withDeeds {env}))))
      let prelude := base.exported
      IO.FS.writeFile s!"{dir}/prelude.json" ((Lean.toJson prelude).compress ++ "\n")
      let programs := CoreSpec.Kernel.DeedLitmus.programs base ++ CoreSpec.Kernel.KernelLitmus.programs base
        ++ CoreSpec.Kernel.PrimRunLitmus.programs base
        ++ CoreSpec.Kernel.GenericRunLitmus.programs base
        ++ CoreSpec.Kernel.TraitValueLitmus.programs base
      for (name, P) in programs do
        let f ← match CoreSpec.Kernel.fixture prelude name P with
          | .ok f => pure f
          | .error e => throw (IO.userError s!"{name}: {e}")
        let kind := if f.accept then "accept" else "reject"
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.json" ((Lean.toJson f).compress ++ "\n")
        IO.FS.writeFile s!"{dir}/{Export.slug name}.{kind}.core" (CoreSpec.Print.program f.program)
      let fills := CoreSpec.Kernel.KernelLitmus.fillPrograms base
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
      IO.eprintln "usage: export chapter13 <dir>"
      pure 1
