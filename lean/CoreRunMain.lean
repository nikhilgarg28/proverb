import Proverb.CoreSpec.Run
import Proverb.CoreSpec.IRRun
import Proverb.CoreSpec.Export

/-!
`core-run <dir>`: run the `main` of every accepted chapter 13 program of a
corpus directory (`litmus-chapter13/`) by the run-time semantics of
chapter 13 (`CoreSpec.Run`), and print one JSON line per program: its name
and how the run ends, in the form the compiled program's test harness
prints (`returns <value>`, `aborts`). A program with no `main` is skipped.
Each line also carries `erased`: how the run of the program's erased IR
(`CoreSpec.Erase`, run by `CoreSpec.IRRun`) ends, or why erasure failed,
and `erasedShared` the same with every generic instance compiled through
its function's shared body.
`cargo xtask diff-run --core` compares the two, and both with the
compiled programs.
-/
open Lean Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Run

def render : Outcome → String
  | .returned [.int v] => s!"returns {v}"
  | .returned [.bool b] => s!"returns {b}"
  | .returned [] => "returns ()"
  | .returned _ => "stuck: a result the harness cannot observe"
  | .aborted => "aborts"
  | .stuck why => s!"stuck: {why}"
  | .outOfFuel => "out of fuel"

def readJson {α : Type} [FromJson α] (path : System.FilePath) : IO α := do
  let text ← IO.FS.readFile path
  match Json.parse text >>= fromJson? with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{path}: {e}")

def main (args : List String) : IO UInt32 := do
  let [dir] := args | IO.eprintln "usage: core-run <corpus directory>"; return 2
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let prelude : Exported ← readJson (dir ++ "/prelude.json")
  let mut paths := (← System.FilePath.readDir dir).map (·.path)
    |>.filter (·.toString.endsWith ".accept.json") |>.qsort (·.toString < ·.toString)
  for path in paths do
    let f : Fixture ← readJson path
    let P := (f.program.after prelude).program env
    let some sig := P.fns.lookup "main" | continue
    if !sig.params.isEmpty || !sig.typeParams.isEmpty || sig.erased then continue
    let erase := fun shared => match Erase.link P shared with
      | .ok ir => render (IRRun.run ir)
      | .error e => s!"not erased: {e}"
    let line := Json.mkObj [("name", f.name), ("outcome", render (run P "main")),
      ("erased", erase false), ("erasedShared", erase true)]
    IO.println line.compress
  return 0
