import Lean
import Controls

open Lean in
run_cmd do
  let env ← getEnv
  let mods := [`IMM, `Laws, `Serial, `Lower, `Dependency, `Meaning, `Gate, `Safety, `Examples, `Events, `Replay, `Lost, `Controls, `Proverb.Ledger]
  let mut count : Nat := 0
  let mut checked := #[]
  for (name,info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    unless mods.contains env.header.moduleNames[i.toNat]! do continue
    if info.isAxiom then throwError "new axiom {name}"
    if info.isTheorem then
      count := count + 1
      let used ← Lean.collectAxioms name
      for ax in used do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      checked := checked.push name
  for name in [`Safe.safety, `Safe.sound, `Safe.mustReject, `Safe.justifiedRead, `Source.refine, `Source.invariant, `Replay.witness, `Replay.noCopy, `Lost.lost, `Lost.fetchAddExcludes] do
    unless checked.contains name do throwError "missed {name}"
  logInfo m!"Audit passed for {count} theorem declarations including generated lemmas."
#print axioms Safe.safety
#print axioms Safe.sound
#print axioms Safe.mustReject
#print axioms Safe.justifiedRead
#print axioms Source.refine
#print axioms Source.invariant
#print axioms Replay.witness
#print axioms Replay.noCopy
#print axioms Lost.lost
#print axioms Lost.fetchAddExcludes
