import Reference.Transformations
import PartialTypingTests

/-! Kernel-checked client examples and execution through the generated sites. -/
namespace Reference.TransformationTests
open Validity Transforms

example : RuleTask.apply (some (ConstHead.stage [] [.parameter 7, .parameter 3])) .pending =
    .advance (.filled [3, 7]) := by rfl
example : RuleTask.apply (some (ConstHead.stage [] [.parameter 7, .parameter 7])) .pending =
    .reject () := by rfl
example : RuleTask.apply (some (ConstHead.stage [] [.literal 0])) (.filled [1]) = .blocked := rfl
example : RuleTask.apply (none : Option (RuleTask Bool String)) .pending = .blocked := rfl

-- Using a proved law produces evidence with the original indices.
example (r : α → α → Prop) (law : Validity.Equivalence.ExactLaws r) (eqv : r x y) : x = y := by
  have valid := (Transforms.Equivalence.helper_equality law eqv).certified
  exact valid

-- An observer keeps infrastructure failure as the value returned by the
-- test harness. It cannot manufacture a source-language diagnostic.
example : (Transforms.Testing.pass_iff .spawnFailed .absent).run () = .ok .infrastructureFailure := rfl

-- A failed checked synthesis is an enabled rejection, even on an input
-- with several possible error sites. A blocked parent has no edge.
open PartialTypingTests in
example : applySite .root (.pair (.lit (.byte 300)) (.call (.lit (.byte 1)))) = .blocked ∧
    applySite (.left .root) (.pair (.lit (.byte 300)) (.call (.lit (.byte 1)))) = .reject .P0207 := ⟨rfl,rfl⟩

-- A claim connecting Core and erasure has separately callable sites for the
-- two outputs. The type of each result is checked in its own phase.
example (p : Proverb.CoreSpec.Kernel.Program) (a : Proverb.CoreSpec.Kernel.KTy)
    (f : Proverb.CoreSpec.Form Proverb.CoreSpec.Kernel.KTm Proverb.CoreSpec.Kernel.KTy) :
    RuleTask Bool Empty := Transforms.LogicalField.logical p a f
example (p : Proverb.CoreSpec.Kernel.Program) (a : Proverb.CoreSpec.Kernel.KTy)
    (f : Proverb.CoreSpec.Form Proverb.CoreSpec.Kernel.KTm Proverb.CoreSpec.Kernel.KTy) :
    RuleTask (Except String Proverb.CoreSpec.Erase.RTy) Empty := Transforms.LogicalField.logical_erasure p a f

-- The queried result in the original iff theorem is universally quantified
-- in the postcondition. Computing the slot does not need a guessed result.
example : RuleTask.apply (some (Transforms.Testing.slot_iff false false)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.Testing.slot_iff true false)) .pending = .advance (.filled false) := rfl

example : RuleTask.apply (some (Transforms.Testing.slotStage (false, false))) .pending = .reject .badPlacement := rfl

open Lean in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    let user := privateToUserName name
    if [`Reference.Transforms, `Reference.EquivalenceSites, `Reference.ConstHeadSites,
        `PartialTypingTests, `Reference.Validity.ScheduledRules, `Reference.Validity.RuleTask].any
        (·.isPrefixOf user) && !user.isInternal then
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unapproved axiom {ax}"

end Reference.TransformationTests
