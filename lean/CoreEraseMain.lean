import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Export

/-!
`core-erase <dir>`: erase every accepted chapter 13 program of a corpus
directory (`litmus-chapter13/`) by the model of erasure (`CoreSpec.Erase`)
and print one JSON line per program: its name and the erased program in
the canonical form, or erasure's error, once with every generic function
specialized, once (`shared`, `sharedError`) with every generic instance
an adapter to its function's shared body, and once (`threshold`,
`thresholdError`) specializing the generic functions whose bodies have at
most `n` statements, `n` being the second argument. An error comes with
`<key>Path`, the statement it is at (`Erase.EraseError`). `cargo xtask lean-compare erase`
compares these with the compiler's erasure.
-/
open Lean Proverb.CoreSpec Proverb.CoreSpec.Kernel

def readJson {α : Type} [FromJson α] (path : System.FilePath) : IO α := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fromJson? with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  let [dir, n] := args | IO.eprintln "usage: core-erase <corpus directory> <threshold>"; return 2
  let some n := n.toNat? | IO.eprintln "core-erase: the threshold is a number"; return 2
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let prelude : Exported ← readJson (dir ++ "/prelude.json")
  let paths := (← System.FilePath.readDir dir).map (·.path)
    |>.filter (·.toString.endsWith ".accept.json") |>.qsort (·.toString < ·.toString)
  for path in paths do
    let f : Fixture ← readJson path
    let P := (f.program.after prelude).program env
    -- The program, or the error with the statement path it is at.
    let erase := fun (policy : Erase.Specialization) (ok err : String) =>
      match Erase.link P policy with
      | .ok p => [(ok, p.json)]
      | .error e => [(err, toJson e.message), (err ++ "Path", toJson e.path)]
    IO.println (Json.mkObj ([("name", toJson f.name)]
      ++ erase .alwaysSpecialize "erased" "error"
      ++ erase .alwaysShare "shared" "sharedError"
      ++ erase (.threshold n) "threshold" "thresholdError")).compress
  return 0
