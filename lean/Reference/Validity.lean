import Lean.Util.CollectAxioms
import Reference.Validity.Arithmetic
import Reference.Validity.Configuration
import Reference.Validity.Integer
import Reference.Validity.Orphan
import Reference.Validity.Resolution
import Reference.Validity.Stage
import Reference.Validity.Traversal

/-!
Building this module checks each imported validity judgment and the
transitive axioms of the public declarations. A successful proof can
still be too weak. Review its hypotheses and domain against the cited rules.
-/
open Lean in
run_cmd do
  let mut count := 0
  for (name, _) in (← getEnv).constants do
    if !(`Reference.Validity).isPrefixOf name || name.isInternal then continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
  if count == 0 then throwError "empty validity audit"
