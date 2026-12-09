import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Export

/-!
`core-erase <dir>`: erase every accepted chapter 13 program of a corpus
directory (`litmus-chapter13/`) by the model of erasure (`CoreSpec.Erase`)
and print one JSON line per program: its name and the erased program in
the canonical form, or erasure's error, once with every generic function
specialized and once (`shared`, `sharedError`) with every generic instance
an adapter to its function's shared body. `cargo xtask lean-compare erase`
compares these with the compiler's erasure.
-/
open Lean Proverb.CoreSpec Proverb.CoreSpec.Kernel

def readJson {α : Type} [FromJson α] (path : System.FilePath) : IO α := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fromJson? with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: core-erase <corpus directory>"; return 2
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let prelude : Exported ← readJson (dir ++ "/prelude.json")
  let paths := (← System.FilePath.readDir dir).map (·.path)
    |>.filter (·.toString.endsWith ".accept.json") |>.qsort (·.toString < ·.toString)
  for path in paths do
    let f : Fixture ← readJson path
    let P := (f.program.after prelude).program env
    let out := match Erase.link P with
      | .ok p => ("erased", p.json)
      | .error e => ("error", toJson e)
    let shared := match Erase.link P (shared := true) with
      | .ok p => ("shared", p.json)
      | .error e => ("sharedError", toJson e)
    IO.println (Json.mkObj [("name", toJson f.name), out, shared]).compress
  return 0
