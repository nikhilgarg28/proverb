import Reference.Owned
import Proverb.CoreSpec.Export

/-! Run complete callers from the compiler, including cleanup after the last
sample. No proof admission or Core rechecking is implied by this test. -/
open Lean Reference Proverb.CoreSpec Proverb.CoreSpec.Kernel

def executeCaller (p : Program) (name : String) : String := Id.run do
  let some b := p.bodies.lookup name | return "missing caller"
  match Owned.run p {pc := .exec b} 100000 with
  | .error g => return g.form
  | .ok (.returned ..) => return "complete"
  | .ok (.stuck f) => return s!"FAULT {repr f}"
  | .ok .aborted => return "aborted"
  | .ok (.next _) => return "unexpected step"

def main (args : List String) : IO Unit := do
  let [input,output] := args | throw (IO.userError "expected manifest, output")
  let env ← Proverb.ProofKernel.initial
  let files : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile input))))
  let mut results := #[]
  for file in files do
    let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let exportData : Exported ← IO.ofExcept (json.getObjValAs? Exported "program")
    let raw := exportData.program env
    let p := {raw with fns := ("$drop", {intrinsic := some .drop})::raw.fns}
    for (name,_) in p.bodies do
      if name.endsWith "::exercise" then
        results := results.push (name, executeCaller p name)
  IO.FS.writeFile output (toJson results).compress
