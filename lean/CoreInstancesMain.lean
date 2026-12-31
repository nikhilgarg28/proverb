import Proverb.CoreSpec.ConstOrder
import Proverb.CoreSpec.Instances
import Proverb.CoreSpec.Export

/-!
`core-instances <dir>`: follow the instances (`gen.recursion`,
`mem.block.uninit`, `CoreSpec.Instances`) and look for sizes that need
themselves (`core.check.const.order`, `CoreSpec.ConstOrder`) of each chapter 13 program of a directory that the rest
of Core accepts, and print one JSON line per program: its name and how many
instances each function has, or the error. `cargo xtask lean-compare
instances` compares these with the compiler's check.
-/
open Lean Proverb.CoreSpec Proverb.CoreSpec.Kernel

def readJson {α : Type} [FromJson α] (path : System.FilePath) : IO α := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fromJson? with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: core-instances <directory>"; return 2
  let env ← Proverb.ProofKernel.initial
  let prelude : Exported ← readJson (dir ++ "/prelude.json")
  let paths := (← System.FilePath.readDir dir).map (·.path)
    |>.filter (fun p => p.extension == some "json" && p.fileName != some "prelude.json")
    |>.qsort (·.toString < ·.toString)
  -- each program independently, in parallel; the rows printed in order
  let rows ← paths.mapM fun path => IO.asTask do
    let f : Fixture ← readJson path
    if f.error.any fun e => !Instances.rules.contains e.rule then return none
    let P := (f.program.after prelude).program env
    let found := match ConstOrder.checkAt P *> Instances.followAt P with
      | .ok count => ("instances", Json.mkObj (count.toList.map fun (g, n) => (g, toJson n)))
      | .error e => ("error", toJson s!"{e.decl}: {e.detail}")
    return some (Json.mkObj [("name", toJson f.name), found]).compress
  for row in rows do
    match row.get with
    | .ok (some row) => IO.println row
    | .ok none => pure ()
    | .error e => throw e
  return 0
