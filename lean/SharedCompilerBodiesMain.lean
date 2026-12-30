import Proverb.CoreSpec.Export

open Lean Proverb.CoreSpec.Kernel

structure CompilerBody where
  fixture : String
  name : String
  program : Exported
  deriving FromJson

def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => pure j
  | .error why => throw (IO.userError s!"{path}: {why}")

def readAs (α : Type) [FromJson α] (path : System.FilePath) : IO α := do
  match fromJson? (← readJson path) with
  | .ok value => pure value
  | .error why => throw (IO.userError s!"{path}: {why}")

def main (args : List String) : IO UInt32 := do
  let [library, bodies, output] := args |
    IO.eprintln "usage: SharedCompilerBodiesMain <library.json> <bodies.json> <output.json>"
    return 2
  let prelude ← readAs Exported library
  let candidates ← readAs (Array CompilerBody) bodies
  let env ← Proverb.ProofKernel.initial
  let reports := candidates.map fun c =>
    let linked := { c.program.after prelude with
      pointerWidth? := c.program.pointerWidth? <|> prelude.pointerWidth?
      bound := prelude.bound ++ c.program.bound }
    -- Portable compiler output omits derived declarations for snapshots.
    let (verdict, detail) := match (linked.program env).prepareTypes with
      | .error why => ("unavailable", toString why)
      | .ok p => match p.fns.lookup c.name, p.bodies.lookup c.name with
        | some sig, some body => match checkFn p sig body with
          | .ok _ => ("accept", "")
          | .error why => ("reject", toString why)
        | _, _ => ("unavailable", "missing compiler signature or body")
    Json.mkObj [("fixture",toJson c.fixture),("name",toJson c.name),
      ("kernel",toJson verdict),("detail",toJson detail)]
  IO.FS.writeFile output (toJson reports).compress
  return 0
