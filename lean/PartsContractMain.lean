import Proverb.CoreSpec.PartsContract

/-!
Run `lake env lean --run PartsContractMain.lean` to check the two
compiler inputs against the model, or add `--write` to regenerate them.
-/
open Proverb.CoreSpec.PartsContract Lean

def main (args : List String) : IO Unit := do
  for w in [32,64] do
    let path := s!"../compiler/crates/core/src/chapter13/protection/parts{w}.json"
    let text := (toJson (signature w, existsType, witnessType)).compress ++ "\n"
    if args == ["--write"] then IO.FS.writeFile path text
    else unless (← IO.FS.readFile path) == text do
      throw (IO.userError s!"{path} differs from the structural interface")
