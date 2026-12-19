import Proverb.CoreSpec.Export
open Lean Proverb.CoreSpec Proverb.CoreSpec.Kernel

def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{module := `Init}] {}
  let mut failures := 0
  for path in args do
    let text ← IO.FS.readFile path
    match Json.parse text >>= (fromJson? (α := Exported)) with
    | .error e =>
      IO.println s!"{path} read error: {e.take 220}"
      failures := failures + 1
    | .ok p =>
      match (p.program env).check with
      | .ok _ => IO.println s!"{path} accepted"
      | .error e =>
        IO.println s!"{path} rejected: {(toJson e).compress.take 250}"
        failures := failures + 1
  return if failures == 0 then 0 else 1
