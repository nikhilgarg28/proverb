import Proverb.CoreSpec.Run
import Proverb.CoreSpec.IRRun
import Proverb.CoreSpec.TreeRun
import Proverb.CoreSpec.Export

/-!
`core-run <dir>`: run the `main` of every accepted chapter 13 program of a
corpus directory (`litmus-chapter13/`) by the run-time semantics of
chapter 13 (`CoreSpec.Run`), and print one JSON line per program: its name
and how the run ends, in the form the compiled program's test harness
prints (`returns <value>`, `aborts`). A program with no `main` is skipped.
Each line also carries `erased`: how the run of the program's erased IR
(`CoreSpec.Erase`, run by `CoreSpec.IRRun`) ends, or why erasure failed,
`erasedShared` the same with every generic instance compiled through
its function's shared body, and `erasedThreshold` with the generic
functions whose bodies have at most `n` statements specialized, `n` being
the second argument.
`tree` is how the run of the same erased IR on values that are trees
(`CoreSpec.TreeRun`, the reference of the compiler's own evaluator) ends,
`treeUsed` the steps that run took and the most bytes and nested calls it
had in progress, and `treeTight` how it ends under each
of the tight bounds `TreeRun.tight`.
`cargo xtask diff-run --core` compares them, and all with the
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
  let [dir, n] := args | IO.eprintln "usage: core-run <corpus directory> <threshold>"; return 2
  let some n := n.toNat? | IO.eprintln "core-run: the threshold is a number"; return 2
  let env ← Proverb.ProofKernel.initial
  let prelude : Exported ← readJson (dir ++ "/prelude.json")
  let mut paths := (← System.FilePath.readDir dir).map (·.path)
    |>.filter (·.toString.endsWith ".accept.json") |>.qsort (·.toString < ·.toString)
  let probe := TreeRun.result (TreeRun.run TreeRun.aggregate)
  for path in paths do
    let f : Fixture ← readJson path
    let P := (f.program.after prelude).program env
    let some sig := P.fns.lookup "main" | continue
    if !sig.params.isEmpty || !sig.typeParams.isEmpty || sig.erased then continue
    let erase := fun policy => match Erase.link P policy with
      | .ok ir => render (IRRun.run ir)
      | .error e => s!"not erased: {e.message}"
    let (specialized, tree, whole, used, tight, prepared) := match Erase.link P .alwaysSpecialize with
      | .ok ir =>
        let (out, used) := TreeRun.runCounted ir
        (render (IRRun.run ir), TreeRun.render out, TreeRun.result out, [used.steps, used.bytes, used.depth],
          TreeRun.tight.map (fun b => TreeRun.render (TreeRun.run ir b)),
          TreeRun.render (TreeRun.runEntry ir "main" [] (prepared := true)).1)
      | .error e => (s!"not erased: {e.message}", s!"not erased: {e.message}", none, [], [], "")
    let line := Json.mkObj [("name", f.name), ("outcome", render (run P "main")),
      ("erased", specialized), ("erasedShared", erase .alwaysShare),
      ("treePrepared", toJson prepared), ("treeProbe", toJson probe), ("tree", tree), ("treeResult", toJson whole), ("treeUsed", toJson used), ("treeTight", toJson tight),
      ("erasedThreshold", erase (.threshold n))]
    IO.println line.compress
  return 0
