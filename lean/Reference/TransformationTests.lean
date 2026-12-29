import Reference.ConstDispatchTests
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

-- In the proposed extension, acceptance of the declaration is separate
-- from the equality obligation of its selected use. Exercise the generated
-- binding with an actual query and a named square implementation.
-- spec: gen.impl.const types.arg.const.same
private def gridUse (r c : Nat) : RuleTask String Validity.ConstApplication.Fault :=
  Transforms.ConstUses.stage (V := fun _ => Nat) (A := Nat) (fun _ _ _ => none)
    (slots := fun _ => [7,7]) (fun _ => Validity.ConstAlias.square 7) ["Mark"]
    (fun _ _ => .cons (.closed 1 r) (.cons (.closed 2 c) .nil))
    (Validity.ConstAlias.grid (.other r) (.other c))

run_cmd do
  let .advance (.filled "Mark") := RuleTask.apply (some (gridUse 3 3)) .pending
    | throwError "square use failed"
  let .reject .disagreement := RuleTask.apply (some (gridUse 3 4)) .pending
    | throwError "rectangle should fail the equality check after selection"

-- The last occurrence, rather than an adjacent pair, supplies the conflict.
example : (Transforms.ConstApplication.stage (V := fun _ => Nat) (binders := fun _ => [1,2,1,2])
    (fun _ => .cons 3 (.cons 5 (.cons 3 (.cons 6 .nil)))) ["member"]).run () =
      .error .disagreement := rfl

example : (Transforms.ConstIdentity.stage (V := Nat) (A := Nat) (fun _ _ => none)
    [True] (.application 1 [2], .application 1 [3])).run () = .error () := rfl
example : (Transforms.ConstIdentity.stage (V := Nat) (A := Nat) (fun _ _ => some 16)
    [] (.application 1 [2], .closed 3 16)).run () = .ok (.value 16) := rfl

-- A derive checks every payload, including those of inactive variants.
-- These executions use the registered tasks for the two different checks.
run_cmd do
  let d : Validity.LiteralClass.Declaration := ⟨.unionType,[.parameter 0],false,false⟩
  let .ok .unionType := (Transforms.LiteralClass.deriveStage d).run ()
    | throwError "union declaration should permit a direct generic payload"
  let .ok _ := (Transforms.LiteralClass.stage [] (.derived d [.base .integer])).run ()
    | throwError "literal payload instantiation failed"
  let .error () := (Transforms.LiteralClass.stage [] (.derived d [.excluded .pointer])).run ()
    | throwError "pointer payload accepted"
  let .error () := (Transforms.LiteralClass.stage [] (.derived d [])).run ()
    | throwError "missing payload accepted"
  let .error () := (Transforms.LiteralClass.stage [] (.array 0 (.excluded .pointer))).run ()
    | throwError "zero length hid a non-Literal element"

run_cmd do
  let t := Validity.ProofConstant.refined .structureType
  let evidence : Validity.ProofConstant.Input := ⟨[1],1 ≠ 0,.hole,some ⟨by decide⟩⟩
  let .ok [c] := (Transforms.ProofConstant.initializerStage t [[1]] [evidence]).run ()
    | throwError "valid proof was rejected"
  unless c.path == [1] do throwError "proof moved to a different field"
  let .error () := (Transforms.ProofConstant.initializerStage t [[0]] [evidence]).run ()
    | throwError "evidence at the wrong path was accepted"
  let .error () := (Transforms.ProofConstant.initializerStage t [[1]] []).run ()
    | throwError "missing proof field was accepted"
  let .error () := (Transforms.ProofConstant.initializerStage t [[1]]
    [{ evidence with form := .omitted }]).run ()
    | throwError "missing initializer expression was accepted"
  let .error () := (Transforms.ProofConstant.initializerStage t [[1]]
    [{ evidence with evidence := none }]).run ()
    | throwError "hole was accepted without a proof"

run_cmd do
  let t := Validity.LiteralClass.Ty.base .integer
  let x : Validity.LiteralImage.Tree Nat := .atom t 7
  let .ok (.atom _ 8) := (Transforms.LiteralImage.stage [] (fun _ => Nat.succ)
    t ⟨x, .atom .base⟩).run ()
    | throwError "image did not use the supplied scalar encoding"

-- The declaration can fail before a use. If it succeeds, the argument
-- is checked against exactly the type the declaration returned.
example : (Transforms.ConstParameter.argument .structureType false true [] .usize .literal
    ⟨.usize,[.structural,.literal],[[2,3]],[]⟩).run () = .error (.inl .containsProof) := rfl
example : (Transforms.ConstParameter.argument .method false true [] .usize .literal
    ⟨.usize,[.structural,.literal],[],[2]⟩).run () = .error (.inl .dependent) := rfl
example : (Transforms.ConstParameter.argument .implementation false true [] .usize .literal
    ⟨.usize,[.structural],[],[]⟩).run () = .error (.inl .notLiteral) := rfl
example : (Transforms.ConstParameter.argument .alias false true [] .usize .literal
    (Validity.ConstParameter.supported (.other 0))).run () = .error (.inr ()) := rfl
example : (Transforms.ConstParameter.argument .function true false [] .usize
    (.compound (.name 0) .literal) (Validity.ConstParameter.supported .usize)).run () =
      .ok (.compound (.name 0) .literal) := rfl

-- A logical observation can have a different type from its runtime value.
example : (Transforms.ConstRead.stage (V := fun _ => List Nat) (M := fun _ => Nat)
    (fun _ => [1,2,3]) (fun _ => List.length) ((1,.logical),42)).run () =
      .ok (.model 1 3,42) := rfl
example : (Transforms.ConstRead.stage (V := fun _ => List Nat) (M := fun _ => Nat)
    (fun _ => [1,2,3]) (fun _ => List.length) ((1,.place),42)).run () = .error () := rfl

example : (Transforms.LogicalIndex.declarationStage .unionType (.logical 2 false)).run () =
    .ok 2 := rfl
example : (Transforms.LogicalIndex.declarationStage .trait (.runtime 2)).run () =
    .error () := rfl
example : (Transforms.LogicalIndex.stage (V := Nat) (.expression (3+1))).run () =
    .error () := rfl
example : (Transforms.LogicalIndex.stage (E := Nat) (.literal 4)).run () =
    .ok (.literal 4) := rfl

-- Inference observes typed positions, including the result. Neither a
-- visible proposition nor an ambient binder can fill a missing position.
example : RuleTask.apply (some (Transforms.ConstInference.stage (fun _ _ => none)
    (Validity.ConstInference.concat 3 4 none) 2)) .pending = .reject .missing := rfl
example : (Transforms.ConstInference.callStage (fun _ _ => none) [0,1,2]
    (Validity.ConstInference.concat 3 4 (some 8))).run () =
      .ok [.value 3, .value 4, .value 8] := rfl
example : (Transforms.ConstInference.stage (A := Nat) (fun _ _ => none)
    ⟨.slot 0 (.closed 1 7), .slot 0 (.closed 2 8), .empty⟩ 0).run () =
      .error .conflict := rfl
example : (Transforms.ConstInference.stage (A := Nat) (fun _ _ => none)
    ⟨.slot 0 (.closed 1 7), .slot 0 (.closed 2 7), .empty⟩ 0).run () =
      .ok (.value 7) := rfl
example : (Transforms.ConstInference.stage (A := Nat) (fun _ _ => none)
    ⟨.empty, .empty, .slot 0 (.closed 1 7)⟩ 0).run () = .error .missing := rfl

example : (Transforms.ConstForm.stage
    ⟨.length, true, [], .usize, .compound .literal (.compound .literal .cfg)⟩).run () =
      .error () := rfl
example : (Transforms.ConstForm.stage
    ⟨.generic (.other 8) false, true, [], .other 8, .negativeNumber⟩).run () =
      .ok .negativeNumber := rfl

-- The same inferred length reaches layout. An oversized child invalidates
-- even an empty array reached only through a pointer.
example : (Transforms.InferredArray.stage (fun _ _ => none) ⟨id, fun _ _ => 0⟩ 7
    (.base ⟨1,1⟩ true) (Validity.ConstInference.concat 3 4 (some 7)) 2).run () =
      .ok ⟨7,1⟩ := rfl
example : (Transforms.InferredArray.stage (fun _ _ => none) ⟨id, fun _ _ => 0⟩ 6
    (.base ⟨1,1⟩ true) (Validity.ConstInference.concat 3 4 (some 7)) 2).run () =
      .error (.inr ()) := rfl
example : (Transforms.InferredArray.stage (A := Nat) (fun _ _ => none)
    ⟨fun _ => 3, fun _ _ => 0⟩ 7 (.base ⟨1,1⟩ true)
    ⟨.slot 0 (.parameter 1), .slot 0 (.parameter 2), .empty⟩ 0).run () =
      .error (.inl .conflict) := rfl
example : (Transforms.ArrayLayout.arrayStage 7 .pointer 0
    (.array 2 (.base ⟨4,4⟩ true))).run () = .error () := rfl
example : (Transforms.ArrayLayout.arrayStage 7 .proof 0
    (.array 2 (.base ⟨4,4⟩ true))).run () = .ok ⟨0,1⟩ := rfl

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

-- These use the generated tasks, including installation before the call.
open Validity.StructuralCases in
example : RuleTask.apply (some (Transforms.StructuralRequest.comparisonStage
    level byte levelEq (.right (.field 2)) (.left .unit) levelContext)) .pending =
      .advance (.filled false) := rfl

open Validity.StructuralCases in
example : RuleTask.apply (some (Transforms.StructuralRequest.stage pair
    {tag.header with field := fun _ => .resolved true [7,3,7]})) .pending =
      .advance (.filled [7,3]) := rfl

open Validity.StructuralCases in
example : RuleTask.apply (some (Transforms.StructuralRequest.stage pair
    {tag.header with model := .writtenModel})) .pending = .reject () := rfl

open Validity.StructuralCases in
example : RuleTask.apply (some (Transforms.StructuralRequest.comparisonStage
    level byte levelEq (.left .unit) (.left .unit)
    {levelContext with
      header := {levelContext.header with field := fun _ => .parameter 4}
      parent := fun _ _ => Validity.StructuralDerive.parent byte level levelEq
        (fun _ => (Validity.StructuralLibrary.primitive 8).1.toParent) level_code
      fields := fun _ _ _ => (Validity.StructuralLibrary.primitive 8).1})) .pending =
        .reject (.inl ()) := rfl

example : RuleTask.apply (some (Transforms.StructuralLibrary.tupleStage
    (fun _ : Fin 13 => Validity.StructuralCases.byte ())
    (fun _ => some ⟨(Validity.StructuralLibrary.primitive 8).1⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StructuralLibrary.unaryStage
    (fun law => Validity.StructuralLibrary.sequence_law
      (Validity.StructuralCases.byte ()) law (· = 0)) none)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.CheckedDerive.checkStage
    (Validity.CheckedDerive.vector true) (.generated,.invalid))) .pending = .reject () := rfl

-- Equality uses both shared inputs and checks all bounds before reading
-- values. The state returned by the generated site retains both operands.
example : RuleTask.apply (some (Transforms.EqualityCall.prepareStage (5,5))) .pending =
    .advance (.filled ⟨5,.shared,.shared⟩) := rfl
example : RuleTask.apply (some (Transforms.EqualityCall.prepareStage (5,6))) .pending =
    .reject () := rfl

open Validity.EqualityCases in
example : RuleTask.apply (some (Transforms.EqualityCall.run _
    (Validity.EqualityEntry.optionalStage u32 .partialEq) (args (some 2) (some 3))
    (7,7) wordEntry)) .pending = .advance (.filled (false,some 2,some 3)) := rfl

open Validity.EqualityCases in
example : RuleTask.apply (some (Transforms.EqualityCases.both_none u32)) .pending =
    .reject (.inr (.inl ())) := rfl
open Validity.EqualityCases in
example : RuleTask.apply (some (Transforms.EqualityCases.empty_array u32)) .pending =
    .reject (.inr (.inl ())) := rfl

open Validity.EqualityCases in
example : RuleTask.apply (some (Transforms.EqualityEntry.outcomeStage u32 u32 .eq
    (some ⟨(Validity.StructuralLibrary.primitive 32).1.toParent⟩,none))) .pending =
    .reject () := rfl

example : RuleTask.apply (some Transforms.EqualityCases.thirteen) .pending =
    .reject (.inr (.inl ())) := rfl

-- The comparison can succeed with false. It is the result contract
-- that rejects the reversed pair in the bool-order fixture.
example : RuleTask.apply (some (Transforms.BooleanOrder.compareStage (true,false))) .pending =
    .advance (.filled false) := rfl
example : RuleTask.apply (some (Transforms.BooleanOrder.pipeline (false,true))) .pending =
    .advance (.filled true) := rfl
example : RuleTask.apply (some (Transforms.BooleanOrder.pipeline (true,false))) .pending =
    .reject (.inr ()) := rfl
example : RuleTask.apply (some (Transforms.BooleanOrder.pipeline (true,true))) .pending =
    .reject (.inr ()) := rfl

-- The same resolved Key order is checked in all three cases.
open Validity.OrderMember in
example : RuleTask.apply (some (Transforms.OrderMember.stage keyBase .missing)) .pending =
    .reject .missing := rfl
open Validity.OrderMember in
example : RuleTask.apply (some (Transforms.OrderMember.stage keyBase .invalid)) .pending =
    .reject .invalid := rfl
open Validity.OrderMember in
example : RuleTask.apply (some (Transforms.OrderMember.stage keyBase (.proved key_cases))) .pending =
    .advance (.filled ⟨⟨keyBase,key_cases⟩⟩) := rfl

open Validity.BooleanOrder in
example : RuleTask.apply (some (Transforms.TupleOrder.stage
    (fun _ : Fin 13 => view.rel) (fun _ => before) (fun _ => some ⟨total⟩))) .pending =
    .reject () := rfl

-- Check the generated entry points, including the distinction between
-- a missing method and an actual unordered return value.
section
open Validity.OrderCases Validity.EqualityCases Validity.OrderEntry

example : RuleTask.apply (some Transforms.OrderCases.lexicographic) .pending =
    .advance (.filled (some .lt,pair 1 100,pair 2 0)) := rfl
example : RuleTask.apply (some (Transforms.OrderCases.examplePair
    ((1,2),fun _ => some word))) .pending = .reject (.inl ()) := rfl
example : RuleTask.apply (some (Transforms.OrderCases.examplePair
    ((1,1),fun i => if i.val = 0 then some word else none))) .pending =
    .reject (.inr (.inl ())) := rfl
example : RuleTask.apply (some (Transforms.OrderEntry.tupleStage .ord (fun _ : Fin 13 => u32)
    (fun _ => some (Validity.OrderRelation.ofOrd lawful)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.OrderEntry.no_default .partialOrd lone)) .pending =
    .reject () := rfl
example : RuleTask.apply (some (Transforms.OrderCall.run (args (some ()) (some ()))
    (optionStage .partialOrd lone) (0,0) (some apart))) .pending =
    .advance (.filled (none,some (),some ())) := rfl
example : RuleTask.apply (some (Transforms.OrderCall.pipeline (args (some ()) (some ()))
    (optionStage .partialOrd lone) ((0,0),none))) .pending = .reject (.inr (.inl ())) := rfl
example : RuleTask.apply (some (Transforms.OrderScan.stage
    [fun _ => some .eq,fun _ => none,fun _ => some .lt])) .pending =
    .advance (.filled ⟨none,2⟩) := rfl
example : RuleTask.apply (some (Transforms.OrderScan.stage
    [fun _ => some .gt,fun _ => none])) .pending = .advance (.filled ⟨some .gt,1⟩) := rfl
example : RuleTask.apply (some (Transforms.OrderCall.pipeline
    (args (⟨[3],by decide⟩ : {xs : List Word // xs.length < 4}) ⟨[3,1],by decide⟩)
    (sequenceStage .partialOrd u32 (· < 4)) ((0,0),some word))) .pending =
    .advance (.filled (some .lt,⟨[3],by decide⟩,⟨[3,1],by decide⟩)) := rfl
example : RuleTask.apply (some (Transforms.OrderCall.pipeline
    (args (.inl 99 : Sum Word Word) (.inr 0))
    (resultStage .partialOrd u32 u32) ((0,0),some word,some word))) .pending =
    .advance (.filled (some .lt,.inl 99,.inr 0)) := rfl

end

section
open Validity.LogicalComparison Validity.LogicalCases Validity.LogicalScalar
open Validity.IeeeClamp Validity.IeeeOrder

example : RuleTask.apply (some (Transforms.LogicalComparison.stage
    (.absent (r := Eq) (p := Eq)) True True .same)) .pending =
    .advance (.filled (.identity True True)) := rfl
example : RuleTask.apply (some (Transforms.LogicalComparison.stage
    (.absent (r := Eq) (p := Eq)) True True .equiv)) .pending =
    .reject .partialEquiv := rfl
example : RuleTask.apply (some (Transforms.LogicalComparison.resolves
    (.equivalence (p := Eq) flagLaws) .on .off .different)) .pending =
    .advance (.filled (.neg (.related flagRel .on .off))) := rfl
example : RuleTask.apply (some (Transforms.LogicalComparison.stage
    (.equivalence (p := Eq) flagLaws) .on .off .lt)) .pending =
    .reject .partialOrder := rfl
example : RuleTask.apply (some (Transforms.LogicalComparison.replacement
    (.equivalence (p := Eq) flagLaws) .on .off .equiv)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.LogicalComparison.replacement
    (.equivalence (p := Eq) flagLaws) .on .off .same)) .pending =
    .advance (.filled (.on,.off)) := rfl
example : RuleTask.apply (some (Transforms.LogicalComparison.equationStage Nat
    (.iff True True))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.LogicalCarrier.promoted Eq (fun x y : Nat => x ≤ y)
    ⟨none,some ⟨Validity.OrderRelation.inherited natural⟩,.proved natural.total,
      .proved natural.le_decidable⟩)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.LogicalCarrier.partialStage
    Validity.IeeeOrder.eq Validity.IeeeOrder.le
    ⟨some ⟨(Validity.Equivalence.declarations ..).mpr weak.toPartialLaws⟩,
      .proved weak.transitive,.proved weak.tie⟩)) .pending = .advance (.filled ⟨weak⟩) := rfl

example : RuleTask.apply (some Transforms.IeeeClamp.forgotten) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.IeeeClamp.handled 0x7fc00000)) .pending =
    .advance (.filled zero) := rfl
example : RuleTask.apply (some (Transforms.IeeeClamp.stage (false,some (true,0)))) .pending =
    .advance (.filled (some (true,0))) := rfl
example : RuleTask.apply (some (Transforms.IeeeClamp.handled 0x7f800000)) .pending =
    .advance (.filled one) := rfl

end

-- Distinct resolved names can denote the same logical value. Every
-- example supplies positions explicitly, independently of inference.
section
open Validity.TransportCases

-- spec: logic.transport
private def sameIndexValue (_ : Nat) : Nat := 7

example : RuleTask.apply (some (Transforms.TransportStep.stage sameIndexValue
    (proof sameIndexValue 0 0 1 rfl) [0,0])) .pending = .advance (.filled [1,0]) := rfl
example : RuleTask.apply (some (Transforms.TransportStep.stage sameIndexValue
    (proof sameIndexValue 1 0 1 rfl) [0,0])) .pending = .advance (.filled [0,1]) := rfl
example : RuleTask.apply (some (Transforms.TransportStep.stage sameIndexValue
    (proof sameIndexValue 1 0 1 rfl) [0])) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.TransportStep.stage sameIndexValue
    ⟨0,.identity 0 1,.invalid⟩ [0])) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.TransportStep.stage sameIndexValue
    ⟨0,.related (fun _ _ => True) 0 1,.proved (by intro x y eq; cases eq)⟩ [0])) .pending =
    .reject () := rfl
example : RuleTask.apply (some (Transforms.TransportPlan.targetStage sameIndexValue [] [1] [0])) .pending =
    .reject () := rfl
example : RuleTask.apply (some (Transforms.TransportPlan.executed sameIndexValue
    [proof sameIndexValue 1 0 1 rfl,proof sameIndexValue 0 0 2 rfl] [0,0])) .pending =
    .advance (.filled [2,1]) := rfl
example : RuleTask.apply (some (Transforms.TransportPlan.moveStage sameIndexValue String Nat
    [proof sameIndexValue 0 0 1 rfl] (some ⟨"Turn",[0],91⟩))) .pending =
    .advance (.filled (none,⟨"Turn",[1],91⟩)) := rfl
example : RuleTask.apply (some (Transforms.TransportPlan.moveStage sameIndexValue String Nat
    [proof sameIndexValue 0 0 1 rfl] none)) .pending = .reject () := rfl

end

-- A general excluded-middle axiom would hide a missing component law.
section
open Validity.DecisionFact Validity.LogicalIf Validity.DeciderSignature

example (p : Prop) (d : Decision p) :
    RuleTask.apply (some (Transforms.DecisionFact.stage (.decision p d) none)) .pending =
      .advance (.filled none) := rfl
example (p : Prop) (d : Decision p) :
    RuleTask.apply (some (Transforms.DecisionFact.stage (.plain d.result) (some true))) .pending =
      .advance (.filled none) := rfl
example (p : Prop) (d : Decision p) :
    RuleTask.apply (some (Transforms.LogicalIf.binding (.decision p d) p rfl 4 false)) .pending =
      .advance (.filled (some (4,⟨p,false⟩))) := rfl
example (p : Prop) :
    RuleTask.apply (some (Transforms.LogicalIf.stage (.proposition p))) .pending = .reject () := rfl
example (b : Bool) :
    RuleTask.apply (some (Transforms.LogicalIf.stage (.boolean (.plain b)))) .pending =
      .advance (.filled (⟨.plain b,true,none⟩,⟨.plain b,false,none⟩)) := rfl
example (p : Prop) :
    RuleTask.apply (some (Transforms.LogicalIf.stage (.boolean (.classical p)))) .pending =
      .advance (.filled (⟨.classical p,true,some ⟨p,true⟩⟩,
        ⟨.classical p,false,some ⟨p,false⟩⟩)) := rfl
example (p : Prop) :
    RuleTask.apply (some (Transforms.ClassicalGuard.stage p .runtime)) .pending = .reject () := rfl
example (p : Prop) :
    RuleTask.apply (some (Transforms.ClassicalGuard.stage p .logic)) .pending =
      .advance (.filled (.classical p)) := rfl

-- spec: logic.classical
private def conditionalQuery (p : Prop) (demand : Bool) : Validity.ClassicalGuard.Program Bool :=
  .ask (.plain demand) fun b =>
    if b then .ask (.classical p) Validity.ClassicalGuard.Program.done else .done false

example (p : Prop) : RuleTask.apply (some (Transforms.ClassicalGuard.computation Bool
    (conditionalQuery p false))) .pending = .advance (.filled false) := rfl
example : RuleTask.apply (some (Transforms.ClassicalGuard.computation Bool
    (conditionalQuery True true))) .pending = .reject () := rfl

-- The back edge at 1 must not hide the second call. Vertex 3 is a
-- separate recursive component without a reachable forbidden use.
-- spec: logic.decide.computes
private def recursiveGraph : Validity.DeciderReach.Graph 4 := fun i =>
  match i.val with
  | 0 => ⟨[],[1]⟩
  | 1 => ⟨[],[0,2]⟩
  | 2 => ⟨[.choose],[]⟩
  | _ => ⟨[],[3]⟩

example : RuleTask.apply (some (Transforms.DeciderSignature.stage 4
    (summarize recursiveGraph 0))) .pending = .reject ⟨.choose,[0,1,2]⟩ := rfl
example : RuleTask.apply (some (Transforms.DeciderSignature.stage 4
    (summarize recursiveGraph 3))) .pending = .advance (.filled ()) := rfl
example : RuleTask.apply (some (Transforms.DeciderSignature.stage 4
    (summarize exampleGraph 2))) .pending = .reject ⟨.classical,[2,1,0]⟩ := rfl
example : RuleTask.apply (some (Transforms.DeciderSignature.independent
    (summarize recursiveGraph 3) (summarize recursiveGraph 0)))
    .pending = .advance (.filled (.ok ())) := rfl
end

section
open Validity.DecidableLibrary

-- spec: gen.std.decidable-eq
private def natMembers : Validity.DecidableMember.Declaration Nat :=
  .members natural.same (.proved natural.decides)

example : RuleTask.apply (some (Transforms.DecidableMember.stage Nat false natMembers)) .pending =
    .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableMember.stage Nat true .missingSame)) .pending =
    .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableMember.stage Nat true
    (.members Nat.beq .missing))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableMember.stage Nat true
    (.members Nat.beq .invalid))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableMember.checkStage Nat true
    Validity.DeciderSignature.exampleGraph 2 natMembers)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableMember.checkStage Nat true
    Validity.DeciderSignature.exampleGraph 3 natMembers)) .pending =
    .advance (.filled natural) := rfl

example (x : Nat) : RuleTask.apply (some (Transforms.DecidableMember.callStage x x none))
    .pending = .reject () := rfl
example (x y : Nat) : RuleTask.apply (some (Transforms.DecidableMember.callStage x y
    (some natural))) .pending = .advance (.filled ⟨Nat.beq x y,natural.decides x y⟩) := rfl
example : RuleTask.apply (some Transforms.DecidableCases.nested) .pending =
    .advance (.filled true) := rfl
example : RuleTask.apply (some Transforms.DecidableCases.other) .pending =
    .advance (.filled false) := rfl
example (x y : Nat) : RuleTask.apply (some (Transforms.DecidableCases.at_nat x y)) .pending =
    .advance (.filled (if Nat.beq x y then 1 else 2)) := rfl

example : RuleTask.apply (some (Transforms.DecidableTuple.stage (fun _ : Fin 12 => Nat)
    (fun _ => some natural))) .pending =
    .advance (.filled (Validity.DecidableTuple.product (fun _ : Fin 12 => natural))) := rfl
example : RuleTask.apply (some (Transforms.DecidableTuple.stage (fun _ : Fin 13 => Nat)
    (fun _ => some natural))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableTuple.stage (fun _ : Fin 2 => Nat)
    (fun i => if i.val = 0 then some natural else none))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableLibrary.unaryStage (list (A := Nat))
    none)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableLibrary.unaryStage option
    (some natural))) .pending = .advance (.filled (option natural)) := rfl
example : RuleTask.apply (some (Transforms.DecidableLibrary.resultStage Nat Bool
    (some natural,none))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableLibrary.resultStage Nat Bool
    (some natural,some boolean))) .pending = .advance (.filled (result natural boolean)) := rfl
end

section
open Validity.DeriveDecisionCases

example : RuleTask.apply (some (Transforms.DecidableRequest.stage two
    (taggedHeader .logicalType))) .pending = .advance (.filled ⟨.logicalType,[0]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecidableRequest.stage two
    (taggedHeader .structuralModel))) .pending = .advance (.filled ⟨.structuralModel,[0]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecidableRequest.stage two
    ⟨.logicalType,fun _ => ⟨[2,2],false,false,true⟩,[9]⟩)) .pending =
    .advance (.filled ⟨.logicalType,[2]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecidableRequest.stage tree
    ⟨.logicalType,fun _ => ⟨[],false,false,true⟩,[9]⟩)) .pending =
    .advance (.filled ⟨.logicalType,[9]⟩) := rfl
example : RuleTask.apply (some Transforms.DeriveDecisionCases.claim) .pending = .reject () := rfl
example : RuleTask.apply (some Transforms.DeriveDecisionCases.dependent) .pending = .reject () := rfl
example : RuleTask.apply (some Transforms.DeriveDecisionCases.nested) .pending = .reject () := rfl
example : RuleTask.apply (some Transforms.DeriveDecisionCases.cost_cases) .pending =
    .advance (.filled 1) := rfl
example (h k : 3 < 10) : RuleTask.apply (some (Transforms.DeriveDecisionCases.omitted 3 3 h k))
    .pending = .advance (.filled true) := rfl
example : RuleTask.apply (some (Transforms.DeriveDecisionCases.direct_child (.left .unit)
    (node (.left .unit) (rect 1 2) (.left .unit)) (rect 1 2))) .pending =
    .advance (.filled false) := rfl
example : RuleTask.apply (some (Transforms.DecidableInstance.comparisonStage two (fun _ => True)
    (payload 1 2) (payload 1 2) (tagged true))) .pending = .advance (.filled true) := rfl
example : RuleTask.apply (some (Transforms.DecidableInstance.comparisonStage two (fun _ => True)
    (payload 1 2) (payload 1 3) (tagged true))) .pending = .advance (.filled false) := rfl
example : RuleTask.apply (some (Transforms.DecidableInstance.comparisonStage two (fun _ => True)
    (payload 1 2) (payload 1 2) (tagged false))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecidableInstance.stage (A := fun _ => Nat) two (fun _ => True)
    {tagged true with entries := fun _ => none})) .pending = .reject () := rfl
end

section
open Validity.RangeBound Validity.RangeCases

example : RuleTask.apply (some (Transforms.RangePlan.stage .otherType)) .pending =
    .reject .wrongType := rfl
example : RuleTask.apply (some (Transforms.RangePlan.stage .noImplication)) .pending =
    .reject .noUpper := rfl
example : RuleTask.apply (some (Transforms.RangeCases.below_first [3])) .pending =
    .reject .noUpper := rfl
example : RuleTask.apply (some (Transforms.RangeCases.unbounded 0)) .pending =
    .reject .noUpper := rfl
example : RuleTask.apply (some (Transforms.RangeCases.earliest 9 1)) .pending =
    .advance (.filled ⟨[],.upper .le (.outer 9),[bound 1],10⟩) := rfl
example : RuleTask.apply (some (Transforms.RangeCases.independent 2 3)) .pending =
    .advance (.filled ⟨[.upper .lt (.later (fun _ => 2)),.upper .le (.current (fun i => i+1))],
      .upper .ge (.outer 3),[],4⟩) := rfl
example : RuleTask.apply (some (Transforms.RangePlan.stage
    (.nat (.atom (.upper .gt (.outer 2)))))) .pending =
    .advance (.filled ⟨[],.upper .gt (.outer 2),[],2⟩) := rfl
example : RuleTask.apply (some (Transforms.RangeCases.no_retry 0 2 (fun _ => True)
    (fun _ => none) rfl)) .pending = .reject (.noBody ⟨[],bound 0,[bound 2],0⟩) := rfl
example : RuleTask.apply (some (Transforms.RangeRun.stage (.atom (bound 0))
    (small []) (underBound []))) .pending = .advance (.filled ⟨[],true⟩) := rfl
example : RuleTask.apply (some (Transforms.RangeRun.stage (.atom (bound 3))
    (small [0,10,9]) (underBound [0,10,9]))) .pending =
    .advance (.filled ⟨[(0,true),(1,false),(2,true)],false⟩) := rfl
example : RuleTask.apply (some (Transforms.RangeCases.from_index [4,0,0] 1)) .pending =
    .advance (.filled ⟨[(0,true),(1,true),(2,true)],true⟩) := rfl
end

section
open Validity.DecisionHeader Validity.NamedCases

-- spec: logic.decide.fn.proof
private def twoArguments : Owner := {only with needs := [3,4]}

-- spec: logic.decide.fn.proof
private def privateHelpers : Named 1 :=
  {givenProof twoArguments [1] with testBounds := [2]}

-- spec: logic.decide.fn.proof
private def supplied (missing : Nat) : Validity.DecisionCall.Facts :=
  ⟨fun key => decide (key ≠ missing),fun key => decide (key ≠ missing)⟩

example : RuleTask.apply (some (Transforms.DecisionHeader.stage twoArguments 1
    privateHelpers)) .pending =
    .advance (.filled ⟨5,[9,8],[3,4],[0],.stated 0,[1,2]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionHeader.stage twoArguments 1
    {privateHelpers with proofScope := 3})) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionHeader.stage twoArguments 1
    {privateHelpers with parameters := [8,9]})) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionHeader.stage twoArguments 1
    {privateHelpers with needs := [4,3]})) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionHeader.stage twoArguments 1
    {privateHelpers with
      stated := .equivalent (.identity (.call 0 [.slot 1,.slot 0]) (.boolean true))
        (.call 5 [.slot 0,.slot 1])})) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionHeader.stage twoArguments 1
    {privateHelpers with
      stated := .equivalent (.identity (.call 0 [.slot 0,.slot 1]) (.boolean true))
        (.call 6 [.slot 0,.slot 1])})) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionHeader.checked (n := 1)
    (fun _ => ⟨[.choose],[]⟩) twoArguments privateHelpers)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.NamedDecision.stage evenWorld safe even
    evenRequest)) .pending = .advance (.filled published) := rfl
example : RuleTask.apply (some Transforms.NamedCases.one_way) .pending = .reject () := rfl
example : RuleTask.apply (some Transforms.NamedCases.false_proof) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionCall.stage (supplied 0)
    (some (stated twoArguments privateHelpers)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionCall.stage (supplied 1)
    (some (stated twoArguments privateHelpers)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionCall.stage (supplied 2)
    (some (stated twoArguments privateHelpers)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionCall.stage (supplied 4)
    (some (stated twoArguments privateHelpers)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.DecisionCall.stage (supplied 5)
    (some (stated twoArguments privateHelpers)))) .pending = .advance (.filled (.stated 0)) := rfl
example : RuleTask.apply (some (Transforms.DecisionCall.stage (supplied 5) none))
    .pending = .reject () := rfl
end

section
open Validity.ArmCases

example : RuleTask.apply (some (Transforms.ArmParts.stage (fun _ _ => true)
    (.both (.plain half.term) (.named 8 first.term)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ArmParts.stage (fun _ _ => true)
    (.both (.named 8 first.term) (.plain half.term)))) .pending =
    .advance (.filled [even,half]) := rfl
example : RuleTask.apply (some (Transforms.PropOccurrence.stage 0 1
    (.all [] (.arrow [] (.call 0 []))))) .pending =
    .advance (.filled (some [.value,.proof])) := rfl
example : RuleTask.apply (some (Transforms.PropOccurrence.stage 0 1
    (.all [] (.arrow [0] (.call 0 []))))) .pending =
    .reject (.P0239 1 .premise [.separateArm,.introduceWitness,.separatePart]) := rfl
example : RuleTask.apply (some (Transforms.PropOccurrence.stage 0 1
    (.call 0 [0]))) .pending =
    .reject (.P0239 1 .ownArgument [.separateArm,.introduceWitness,.separatePart]) := rfl
example : RuleTask.apply (some (Transforms.PartUse.stage [first,rest]
    (.many (some 2) none [none]))) .pending =
    .reject (.P0293 2 3 [.separate 2,.whole]) := rfl
example : RuleTask.apply (some (Transforms.PartUse.stage [first,rest]
    (.one (some 3)))) .pending = .advance (.filled [(some 3,[first,rest])]) := rfl
example : RuleTask.apply (some (Transforms.PartEvidence.stage (Validity.ArmCases.via 1 2 .same)
    (whole 1 2 .same) (.many 10 11 []))) .pending =
    .advance (.filled [(10,[first]),(11,[rest])]) := rfl
example : RuleTask.apply (some Transforms.ArmCases.swapped) .pending =
    .reject .unproved := rfl
example : RuleTask.apply (some Transforms.ArmCases.extra_proof) .pending =
    .reject (.count (.P0293 2 3 [.separate 2,.whole])) := rfl
example : RuleTask.apply (some (Transforms.ProofExit.bindingStage [first,limit] [] 0
    .runtimeValue (.many none (some 7) []))) .pending =
    .advance (.filled ⟨[first,limit],[(7,[limit])],[],.projections⟩) := rfl
example : RuleTask.apply (some (Transforms.ProofExit.bindingStage [first] [4] 0
    .runtimeValue (.one none))) .pending = .reject (.inr .P0232) := rfl
example : RuleTask.apply (some (Transforms.ProofExit.stage ⟨.ordinary [],.runtimeValue,[]⟩))
    .pending = .reject .P0232 := rfl
example : RuleTask.apply (some (Transforms.ProofExit.stage ⟨.ordinary [3],.proof,[(3,.inType)]⟩))
    .pending = .reject .escapes := rfl
example : RuleTask.apply (some (Transforms.ProofExit.stage ⟨.empty,.runtimeValue,[]⟩))
    .pending = .advance (.filled .unreachable) := rfl

end

section
open Validity.InductionCases

example : RuleTask.apply (some (Transforms.StructuralCalls.stage (Validity.NestedCases.lists 0)
    [])) .pending = .advance (.filled []) := rfl
example : RuleTask.apply (some (Transforms.StructuralCalls.stage (Validity.NestedCases.lists 0)
    [⟨1,fun _ => .computed⟩])) .pending = .reject .P0312 := rfl
example : RuleTask.apply (some (Transforms.StructuralCalls.stage transHeader
    [atSlot 3,atSlot 4])) .pending = .reject .P0312 := rfl
example : RuleTask.apply (some (Transforms.StructuralCalls.stage transHeader
    [atSlot 4,atSlot 3])) .pending = .reject .P0312 := rfl
example : RuleTask.apply (some (Transforms.StructuralCalls.stage transHeader
    [atSlot 4,atSlot 4])) .pending = .advance (.filled [4]) := rfl
example : RuleTask.apply (some (Transforms.StructuralCalls.stage acc
    [applyPart [.proof,.value]])) .pending = .reject .P0312 := rfl
example : RuleTask.apply (some Transforms.InductionCases.applied)
    .pending = .advance (.filled [1]) := rfl
example : RuleTask.apply (some Transforms.InductionCases.depth_two)
    .pending = .advance (.filled [2]) := rfl
example : RuleTask.apply (some Transforms.InductionCases.from_whole)
    .pending = .reject .P0312 := rfl
example : RuleTask.apply (some Transforms.InductionCases.proof_in_measure)
    .pending = .reject .P0312 := rfl
example : RuleTask.apply (some (Transforms.RecursiveCall.stage args edge lemma3
    (recurse .computed) [] (.declared (natural 0) (count 0)))) .pending =
    .advance (.filled .measure) := rfl
example : RuleTask.apply (some (Transforms.RecursiveCall.stage args edge lemma3
    (recurse (.matched 2 [viaPart])) [] (.declared shifted negative))) .pending =
    .reject .P0312 := rfl
example : RuleTask.apply (some (Transforms.RecursiveCall.stage args edge lemma3
    (recurse (.matched 2 [viaPart])) [] .inferred)) .pending =
    .advance (.filled (.positions [2])) := rfl
example : RuleTask.apply (some (Transforms.RecursiveCall.stage args edge lemma3
    (recurse (.matched 1 [viaPart])) [] .inferred)) .pending = .reject .P0312 := rfl
example : RuleTask.apply (some Transforms.NestedCases.tails)
    .pending = .advance (.filled [0,1]) := rfl
example : RuleTask.apply (some Transforms.NestedCases.nested)
    .pending = .reject .P0312 := rfl
example : RuleTask.apply (some Transforms.NestedCases.instantiated)
    .pending = .reject .P0312 := rfl

end

section
open Validity.SelfCases

example : RuleTask.apply (some (Transforms.DecisionUses.stage (.predicate 1) 1
    (.opened uses))) .pending = .advance (.filled [onTail]) := rfl
example : RuleTask.apply (some (Transforms.DecisionUses.stage (.predicate 1) 1
    (.opened (.dependency (.predicate 1))))) .pending = .reject .P0326 := rfl
example : RuleTask.apply (some (Transforms.DecisionUses.stage (.identity 1) 1
    (.opened uses))) .pending = .advance (.filled []) := rfl
example : RuleTask.apply (some (Transforms.DecisionRecursion.stage allEven.key
    allEven.parameters .body allEven.body uses)) .pending =
    .advance (.filled ⟨.body,[onTail],some (.positions [0])⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionRecursion.stage allEven.key
    allEven.parameters .proof allEven.proof (.opened uses))) .pending =
    .advance (.filled ⟨.proof,[onTail],some (.positions [0])⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionEquation.stage color
    ⟨.empty,.opened same⟩)) .pending = .reject .P0326 := rfl
example : RuleTask.apply (some (Transforms.DecisionEquation.stage color
    ⟨.opened same,.empty⟩)) .pending = .reject .P0326 := rfl
example : RuleTask.apply (some (Transforms.DecisionEquation.stage allEven
    ⟨uses,.opened uses⟩)) .pending = .advance (.filled plan) := rfl
example : RuleTask.apply (some Transforms.SelfCases.dependency) .pending =
    .reject .P0326 := rfl
example : RuleTask.apply (some Transforms.SelfCases.by_measure) .pending =
    .advance (.filled ⟨.body,[Validity.InductionCases.recurse .computed],some .measure⟩) := rfl

end

section
open Validity.FormCases

example : RuleTask.apply (some (Transforms.DecisionScan.stage resolve []
    (guardedRead .or 1))) .pending =
    .advance (.filled ⟨guardedRead .or 1,[.primitive,.primitive]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionScan.stage resolve []
    (guardedRead .or 0))) .pending = .reject (.P0312 2) := rfl
example : RuleTask.apply (some (Transforms.DecisionScan.stage resolve []
    (.branch 0 access (.boolean 3)))) .pending =
    .advance (.filled ⟨.branch 0 access (.boolean 3),[.primitive,.primitive]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionScan.stage resolve []
    (.branch 0 (.boolean 3) access))) .pending = .reject (.P0312 2) := rfl
example : RuleTask.apply (some (Transforms.DecisionScan.stage resolve []
    (.block 3 (.unfolded (.excluded 5 .boundMember))))) .pending = .reject (.P0325 5) := rfl
example : RuleTask.apply (some (Transforms.DecisionScan.stage resolve []
    (.neg (.bits 6 .unrelated)))) .pending =
    .advance (.filled ⟨.neg (.bits 6 .unrelated),[.primitive]⟩) := rfl
example : RuleTask.apply (some Transforms.FormCases.every_arm) .pending = .reject (.P0325 9) := rfl
example : RuleTask.apply (some Transforms.FormCases.no_bound) .pending = .reject (.P0325 1) := rfl
example : RuleTask.apply (some Transforms.FormCases.generic) .pending = .reject (.P0325 6) := rfl
example : RuleTask.apply (some Transforms.FormCases.identity) .pending =
    .advance (.filled ⟨.comparison 6 4 .identity,[.same 4]⟩) := rfl

end

section
open Validity.FunctionCases Validity.UseCases

example : (Validity.DecisionFunction.generate triangle ()).toOption.map
    (fun output => (output.2 (2,1),output.2 (3,1))) = some (true,false) := rfl
example : RuleTask.apply (some (Transforms.DecisionFunction.stage noEntry ())) .pending =
    .reject (.P0325 5) := rfl
example : RuleTask.apply (some (Transforms.DecisionFunction.stage allTrue [true,false])) .pending =
    .advance (.filled
      (⟨allTrue.form [true,false],[.bounded ⟨[],.upper .lt (.outer 2),[],2⟩,.primitive]⟩,
       fun _ => false)) := rfl
example : RuleTask.apply (some (Transforms.DecisionFunction.stage allTrue [])) .pending =
    .advance (.filled
      (⟨allTrue.form [],[.bounded ⟨[],.upper .lt (.outer 0),[],0⟩,.primitive]⟩,
       fun _ => true)) := rfl
example : RuleTask.apply (some (Transforms.DecisionUse.stage noEntry (.logical,(),.a))) .pending =
    .reject (.part (.P0325 5)) := rfl
example : RuleTask.apply (some (Transforms.DecisionUse.stage zero (.runtime,(),0))) .pending =
    .reject .placement := rfl
example : RuleTask.apply (some (Transforms.DecisionUse.stage zero (.logical,(),0))) .pending =
    .advance (.filled (⟨zero.form (),[.primitive]⟩,.decision (0 = (0 : Nat)) ⟨true,by simp⟩)) := rfl
example : RuleTask.apply (some (Transforms.DecisionUse.stage nested (.logical,[1,0],0))) .pending =
    .advance (.filled (⟨points,[.primitive,.primitive,.primitive]⟩,
      .decision (read [1,0] 0) ⟨true,by simp [Validity.UseCases.read]⟩)) := rfl
example : RuleTask.apply (some (Transforms.DecisionUse.stage nested (.logical,[3],0))) .pending =
    .advance (.filled (⟨points,[.primitive,.primitive,.primitive]⟩,
      .decision (read [3] 0) ⟨false,by simp [Validity.UseCases.read]⟩)) := rfl
example : RuleTask.apply (some (Transforms.DecisionUse.stage nested (.logical,[],0))) .pending =
    .advance (.filled (⟨points,[.primitive,.primitive,.primitive]⟩,
      .decision (read [] 0) ⟨false,by simp [Validity.UseCases.read]⟩)) := rfl

end

section
open Validity.GeneratedCases Validity.GeneratedGuards Validity.OpeningCases

example : RuleTask.apply (some (Transforms.GeneratedPlan.stage counted (right .both)))
    .pending = .advance (.filled (expected .both)) := rfl
example : RuleTask.apply (some (Transforms.GeneratedPlan.stage same (right .small)))
    .pending = .reject .P0312 := rfl
example : RuleTask.apply (some (Transforms.GeneratedPlan.stage ordinary unbounded))
    .pending = .reject (.body (.P0325 5)) := rfl
example : RuleTask.apply (some (Transforms.GeneratedPlan.stage ordinary
    (Validity.GeneratedCases.generic [3] .implementation true)))
    .pending = .reject .placement := rfl
example : RuleTask.apply (some (Transforms.GeneratedPlan.stage plainMethod (smallAt [])))
    .pending = .reject (.body (.P0312 9)) := rfl
example : RuleTask.apply (some (Transforms.GeneratedRun.stage evenModel arg Unit directMethod))
    .pending = .advance (.filled
      (⟨Validity.GeneratedBody.publish owner,ordinary,⟨.body,[],none⟩,⟨simple.body,[.primitive]⟩⟩,
       fun n _ => decide (n % 2 = 0))) := by
  rw [RuleTask.advance_iff]
  exact Validity.OpeningCases.simple_fn
example : RuleTask.apply (some (Transforms.GeneratedExport.stage evenModel directMethod
    Validity.DeciderSignature.exampleGraph 2)) .pending =
    .reject (.inl ⟨.classical,[2,1,0]⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionOpening.stage simple (.written 7 3)))
    .pending = .advance (.filled ⟨simple.signature,4,none⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionOpening.stage recursive (.name 7)))
    .pending = .advance (.filled ⟨recursive.signature,3,
      some ⟨recursive.body,[.primitive,.predicate (.generated 7)]⟩⟩) := rfl
example : RuleTask.apply (some (Transforms.DecisionOpening.stage (matched false) (.name 7)))
    .pending = .advance (.filled ⟨(matched false).signature,8,none⟩) := rfl
example : RuleTask.apply (some (Transforms.KnownIdentity.stage
    (.constructor .derived 0 1 0 (.unknown 1)))) .pending = .advance (.filled (.bit false)) := rfl
example : RuleTask.apply (some (Transforms.KnownIdentity.stage
    (.constructor .written 0 1 0 .empty))) .pending = .advance (.filled (.call 0)) := rfl
example : RuleTask.apply (some (Transforms.KnownIdentity.stage
    (.pair (.boolean false true) (.number 3 3)))) .pending = .advance (.filled (.bit false)) := rfl

end

section
open Validity.EquationCases Validity.EquationPremise

example : RuleTask.apply (some (Transforms.StrategyEquation.stage bounded within
    (call 3 x nine))) .pending = .advance (.filled (some ⟨call 3 x nine,x⟩)) := rfl
example : RuleTask.apply (some (Transforms.StrategyEquation.stage (goal 2) within
    (call 3 x nine))) .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.StrategyEquation.stage (goal 2) (append 7)
    (call 7 nil x))) .pending = .advance (.filled (some ⟨call 7 nil x,opened 7 nil x⟩)) := rfl
example : RuleTask.apply (some (Transforms.StrategyEquation.stage (goal 2) (append 7)
    (call 7 x nil))) .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.StrategyEquation.stage (goal 1) repeated
    (call 7 x y))) .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.StrategyEquation.stage (goal 1) repeated
    (call 7 x x))) .pending = .advance (.filled (some ⟨call 7 x x,x⟩)) := rfl

end

section
open Validity.StrategyCases Validity.StrategyTerm Validity.StrategyGoal
open Validity.TermCases (kernel)

example : RuleTask.apply (some (Transforms.StrategyTerm.stage [none,some 0] x))
    .pending = .advance (.filled (.leaf (.bound 1))) := rfl
example : RuleTask.apply (some (Transforms.TermArms.stage Validity.TermArms.listed))
    .pending = .reject .otherForms := rfl
example : RuleTask.apply (some (Transforms.TermArms.stage [⟨.binding 0,false⟩]))
    .pending = .advance (.filled ()) := rfl
example : RuleTask.apply (some (Transforms.StrategyGoal.stage ⟨x,[xy,yz]⟩))
    .pending = .advance (.filled ⟨x,[yz,xy]⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategyAccess.stage kernel ⟨x,[]⟩ 2
    (.openWith (.symbol (.fn 8))))) .pending = .reject .expectedName := rfl
example : RuleTask.apply (some (Transforms.StrategyAccess.stage kernel ⟨x,[]⟩ 2
    (.directly (.fact xy)))) .pending = .reject .description := rfl
example : RuleTask.apply (some (Transforms.StrategyAccess.stage kernel ⟨x,[]⟩ 2
    (.fields .goal))) .pending = .reject (.privateFields .goal) := rfl
example : RuleTask.apply (some (Transforms.StrategyAccess.stage kernel ⟨y,[]⟩ 2
    (.proveBy (some 1)))) .pending = .advance (.filled (.proof 1)) := rfl
example : RuleTask.apply (some (Transforms.StrategyFind.stage maximum
    (.pair .same (call 8 x y) (call 8 x z)))) .pending =
    .advance (.filled (some ⟨call 8 x y,body x y⟩)) := rfl
example : RuleTask.apply (some (Transforms.StrategySwap.stage ⟨x,y⟩ ⟨.pair .same x x,[xy]⟩))
    .pending = .advance (.filled ⟨.pair .same y y,[xy]⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategyOpen.stage [rename 12 8,maximum]
    ⟨call 12 x y,[xy]⟩)) .pending = .advance (.filled ⟨body x y,[xy]⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategyFacts.stage ⟨px x,[xy,yz]⟩))
    .pending = .advance (.filled ⟨px z,[xy,yz]⟩) := rfl
end

section
open Validity.StrategyCases (x y z call)
open Validity.SplitCases

example : RuleTask.apply (some (Transforms.BranchReduce.stage x true
    (.fork .ifThen x (.fork .ifThen x y z) z))) .pending = .advance (.filled y) := rfl
example : RuleTask.apply (some (Transforms.BranchGoals.stage (site 3) .auto (moved []).goal))
    .pending = .advance (.filled (some ⟨x,(side y true []).goal,(side z false []).goal⟩)) := rfl
example : RuleTask.apply (some (Transforms.BranchGoals.stage (site 3) .auto
    ⟨call 4 x y,[]⟩)) .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.StrategyParts.stage (site 3)
    (.byCases .auto two two) firstOfThree)) .pending =
    .advance (.filled (some (.branches test (second y true) (second x false)))) := rfl
example : RuleTask.apply (some (Transforms.StrategyParts.stage (site 3)
    (.byCases .auto leaf (fun _ => none)) (moved []))) .pending =
    .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.StrategyParts.stage (site 3)
    (.intro leaf) ⟨⟨.pair (.bind (some 0)) x y,[]⟩,[]⟩)) .pending =
    .advance (.filled (some (.intro (some 0) ⟨⟨y,[]⟩,[(0,x)]⟩))) := rfl

end

section
open Validity.StrategyCases (x y z)
open Validity.SimplifyCases

example : RuleTask.apply (some (Transforms.StrategyDecided.stage site
    (Validity.DirectDecision.answers site facts) x)) .pending =
    .advance (.filled (some ⟨x,Validity.StrategyDecided.literal site true⟩)) := rfl
example : RuleTask.apply (some (Transforms.StrategyDecided.stage site
    (Validity.DirectDecision.answers site []) x)) .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.RewriteBudget.stage (engine [small] proposal []) 1
    (.pair .both (short x) (short x)))) .pending =
    .advance (.filled ⟨.pair .both (ltThree x) (ltThree x),[⟨short x,ltThree x⟩]⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategySimplify.stage (engine [foldPick])
    ⟨test,facts⟩)) .pending = .advance (.filled ⟨y,facts⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategySimplify.stage (engine [foldPick] ⟨false,true⟩)
    ⟨test,facts⟩)) .pending = .advance (.filled ⟨opaqueCall,facts⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategyLearn.stage snapshot (engine [small]) 2
    ⟨weaker,[⟨1,short x⟩]⟩)) .pending =
    .advance (.filled ⟨weaker,[⟨2,ltThree x⟩,⟨1,short x⟩]⟩) := rfl

end

section
open Validity.SpecializeCases
open Validity.ForallCases
open Validity.SplitCases (site)

example : RuleTask.apply (some (Transforms.StrategySpecialize.stage numbers 4 all three))
    .pending = .advance (.filled (some ⟨4,zeroAt (num 3)⟩)) := rfl
example : RuleTask.apply (some (Transforms.StrategySpecialize.stage numbers 4
    ⟨2,.pair (.bind none) nat (zeroAt (ref 3))⟩ three)) .pending =
    .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.ForallIntro.stage (site 7) ⟨⟨below,[]⟩,[]⟩
    [⟨1,none⟩,⟨8,none⟩])) .pending =
    .advance (.filled ⟨⟨lt (ref 1) next,[⟨8,lt (ref 1) n⟩]⟩,[(1,nat)]⟩) := rfl
example : RuleTask.apply (some (Transforms.ForallIntro.stage (site 7) ⟨⟨below,[]⟩,[]⟩
    [⟨1,some (.data (.leaf (.name (.type 1))))⟩])) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ForallUse.stage (given true) below
    [.value three,.evidence none])) .pending =
    .advance (.filled (lt (num 3) next)) := rfl
example : RuleTask.apply (some (Transforms.ForallUse.stage (given false) below
    [.value three,.evidence none])) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ForallUse.stage (given false) below []))
    .pending = .advance (.filled below) := rfl

end

section
open Validity.RunCases
open Validity.StrategyEvent (start)
open Validity.StoreCases (build check proof)

example : RuleTask.apply (some (Transforms.StrategyBody.stage (compiler 1).catalog
    ⟨.external 4,7⟩)) .pending = .reject (.foreign 4 7) := rfl
example : RuleTask.apply (some (Transforms.StrategyEvent.stage (compiler 4)
    (start (compiler 4) due perms) (.demand 9))) .pending = .reject (.unknown 9) := rfl
example : RuleTask.apply (some (Transforms.StrategyTrace.stage (compiler 1)
    (start (compiler 1) due perms) [.evaluate,.evaluate])) .pending = .reject (.limit 1) := rfl
example : RuleTask.apply (some (Transforms.StrategyDemand.stage Nat (compiler 3)
    (start (compiler 3) due perms) (finish .linear due (some 8)))) .pending =
    .reject (.limit 3) := rfl
example : RuleTask.apply (some (Transforms.StrategyReport.stage Nat (compiler 4)
    (start (compiler 4) due perms) (finish .search changed none))) .pending =
    .reject (.noProof changed) := rfl
example : RuleTask.apply (some (Transforms.StrategyCycle.stage [⟨3,3,.run⟩])) .pending =
    .reject () := rfl
example : RuleTask.apply (some (Transforms.StrategyRun.stage Nat (compiler 4) site
    (fun g _ => finish .linear g (some 8)))) .pending = .advance (.filled ⟨8,⟨perms,[]⟩⟩) := rfl
example : RuleTask.apply (some (Transforms.StoredProof.stage
    (.join (.ordinary 1) (.procedure 7)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.StoredProof.replayStage check due (proof 8)))
    .pending = .advance (.filled (proof 8)) := rfl
example : RuleTask.apply (some (Transforms.StrategyStore.stage build due .signature
    ⟨8,⟨perms,[]⟩⟩)) .pending = .advance (.filled ⟨.signature,proof 8⟩) := rfl
example : RuleTask.apply (some (Transforms.StrategyStore.pipeline (compiler 4) site build
    .body (Validity.StoreCases.linear 9))) .pending = .reject (.inr ()) := rfl

end

section
open Validity.DueCases (context)
open Validity.RunCases (due)
open Validity.StoreCases (proof linear)
open Validity.ByCases (lib arithmetic)

example : RuleTask.apply (some (Transforms.ProofDue.stage Nat .slot
    ⟨.proof due.proposition,[],.blank⟩)) .pending = .reject .writeHole := rfl
example : RuleTask.apply (some (Transforms.ProofDue.stage Nat .expected
    ⟨.absent,[],.written 1⟩)) .pending = .reject .noProofDue := rfl
example : RuleTask.apply (some (Transforms.DueUse.stage (context .body)
    ⟨due,.strategy (linear 9)⟩)) .pending = .reject (.invalid 7) := rfl
example : RuleTask.apply (some (Transforms.DueUse.inferred (context .body) .slot
    ⟨.proof due.proposition,due.facts.reverse,.written (.strategy (linear 8))⟩)) .pending =
    .advance (.filled ⟨.body,proof 8⟩) := rfl
example : RuleTask.apply (some (Transforms.ByArgument.stage Nat Nat
    ⟨.operation,.closure true false,arithmetic⟩)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ByLookup.stage lib (fun _ => none)
    (context .body).builder (.name .prove .linear))) .pending =
    .advance (.filled (.strategy (Validity.ByLookup.standard lib .linear))) := rfl
example : RuleTask.apply (some (Transforms.ByDispatch.obligation (context .body) due
    (.strategy (linear 8)))) .pending = .advance (.filled ⟨.body,proof 8⟩) := rfl
example : RuleTask.apply (some (Transforms.ByDispatch.stage lib (fun _ => none) (context .body)
    due (.name .prove .search))) .pending =
    .reject (.inr (.interrupted (.atStrategy 7 (.noProof due)))) := rfl

end

section
open Validity.NameCases
open Validity.NameExamples (site attempt)
open Validity.RunCases (compiler perms)
open Validity.RunAttempts (want)

example : RuleTask.apply (some (Transforms.OpeningAccess.stage caller ⟨child,.free⟩))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.NameGrant.stage caller (path child)))
    .pending = .reject 5 := rfl
example : RuleTask.apply (some (Transforms.NameList.stage caller (request [path root])))
    .pending = .advance (.filled [.definition 8 maximum]) := rfl
example : RuleTask.apply (some (Transforms.NameGraph.stage [(1,.names [lemmaAt 1])]))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.NameSite.stage site ⟨2,.functionBody,[]⟩))
    .pending = .reject (.misplaced 2) := rfl
example : RuleTask.apply (some (Transforms.NameSite.invoke (compiler 11) attempt
    ⟨8,want,[],perms,[]⟩)) .pending = .reject (.atStrategy 8 (.noProof want)) := rfl
example : RuleTask.apply (some (Transforms.NameSite.pipeline site (compiler 11) attempt
    (request []))) .pending = .reject (.inr (.atStrategy 8 (.noProof want))) := rfl
example : RuleTask.apply (some (Transforms.NameEffect.stage Validity.NameExamples.env
    (.definition 7 Validity.NameExamples.appendBody)
    (Validity.EquationCases.call 7 Validity.EquationCases.x Validity.EquationCases.nil)))
    .pending = .advance (.filled none) := rfl

end

section
open Validity.DependencyCases (application callerAt before law exported ordering comparison)
open Validity.NameCases (root)
open Validity.EquationCases (call)

example : RuleTask.apply (some (Transforms.OpeningRecord.stage (callerAt root)
    (application false))) .pending = .advance (.filled before) := rfl
example : RuleTask.apply (some (Transforms.OpeningRecord.stage (callerAt ⟨1,[]⟩)
    (application false))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ProofRecheck.stage law [.logical 3]
    [.logical 5,.runtime 6,.logical 4])) .pending =
    .advance (.filled [.logical 5,.logical 4]) := rfl
example : RuleTask.apply (some (Transforms.PublishedOpening.stage exported)) .pending =
    .advance (.filled (⟨call 1 ordering.equation.left comparison,
      call 1 ordering.equation.left comparison⟩,[.opened ordering])) := rfl
example : RuleTask.apply (some (Transforms.OpeningErasure.stage Nat
    (.pair (.marked (.opening (application false)) (.atom 7))
      (.marked (.certificate before) (.atom 9))))) .pending =
    .advance (.filled (.pair (.atom 7) (.atom 9))) := rfl

end

example : RuleTask.apply (some (Transforms.DeclarationInputs.stage [.signature 1]
    Validity.DeclarationInputs.mutualCalls)) .pending =
    .advance (.filled [.signature 1,.runtime 1,.runtime 2]) := rfl

section
open Validity.NameCases (root child)
open Validity.PrivacyCases (contextAt hide)
open Validity.PrivateAccess (wrapper localScope retained)
open Validity.DependencyCases (callerAt)
open Validity.OpeningScope (extend)

example : RuleTask.apply (some (Transforms.OpeningScope.writtenStage (contextAt root child)
    ⟨.pattern,6,true⟩)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.OpeningScope.writtenStage (contextAt child root)
    ⟨.literal,6,true⟩)) .pending = .advance (.filled 6) := rfl
example : RuleTask.apply (some (Transforms.OpeningScope.stage (localScope (callerAt root))
    (.definition true wrapper))) .pending =
    .advance (.filled (extend (localScope (callerAt root)) (.equation retained))) := rfl
example : RuleTask.apply (some (Transforms.VisibleOpening.stage (hide root) [.everywhere]
    Validity.DependencyCases.exported)) .pending = .reject () := rfl

end

section
open Validity.SignatureCases (member foreignClient equation expanded law)
open Validity.SignatureProgram (graph)
open Validity.SignatureExamples (instanceAt after)
open Validity.EquationCases (x)

example : RuleTask.apply (some (Transforms.SignatureTree.stage member equation.term))
    .pending = .advance (.filled Validity.DependencyCases.exported) := rfl
example : RuleTask.apply (some (Transforms.SignatureEntry.stage [.everywhere] foreignClient
    equation)) .pending = .reject (.opening 15) := rfl
example : RuleTask.apply (some (Transforms.SignatureFields.stage [.everywhere] member
    [equation])) .pending = .advance (.filled [expanded]) := rfl
example : RuleTask.apply (some (Transforms.SignatureCycles.stage (graph (law true))))
    .pending = .reject (.opens (.signature 2) 21 1) := rfl
example : RuleTask.apply (some (Transforms.SignatureProgram.stage (law false)))
    .pending = .advance (.filled (law false)) := rfl
example (b : Stage ProofInputs.Item Unit Unit) :
    RuleTask.apply (some (Transforms.SignatureBatch.stage (law false) b
    (.signature 1))) .pending = .advance (.filled (.inl [])) := rfl
example : RuleTask.apply (some (Transforms.SignatureView.stage (instanceAt after)
    (instanceAt x))) .pending = .reject () := rfl

end

section
open Validity.WrittenCases (fact record small)
open Validity.SignatureCases (member foreignClient)
open Validity.SignatureExamples (closed ltTen)
open Validity.NameCases (caller request child path)

example : RuleTask.apply (some (Transforms.WrittenEquality.stage fact))
    .pending = .advance (.filled closed) := rfl
example : RuleTask.apply (some (Transforms.WrittenCheck.stage foreignClient fact))
    .pending = .reject (.expected 22) := rfl
example : RuleTask.apply (some (Transforms.WrittenConversion.stage member .transparent
    .proof fact)) .pending =
    .advance (.filled ⟨closed,ltTen,[record],.conversion⟩) := rfl
example : RuleTask.apply (some (Transforms.WrittenConversion.stage member .sealed
    .proof ⟨.body (.plain closed),.body (.plain ltTen)⟩)) .pending = .reject .different := rfl
example (g : Validity.StrategyGoal.Goal) :
    RuleTask.apply (some (Transforms.WrittenStrategy.stage caller
      Validity.StrategyEncoding.presentation Validity.NameExamples.env g (request [path child])))
      .pending = .reject (.unavailable 5) := rfl

end

section
open Validity.SignatureCases (member)
open Validity.EquationValue (same)
open Validity.ScopeCases (initial boundary successor inc plusOne)
open Validity.EquationCases (x y)

example : RuleTask.apply (some (Transforms.EquationValue.stage (.sym x y) [same x y]))
    .pending = .advance (.filled (same y x)) := rfl
example : RuleTask.apply (some (Transforms.ProofBoundary.stage (boundary inc) plusOne))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ProofBlock.stage member .transparent [] successor))
    .pending = .advance (.filled (same inc plusOne)) := rfl
example : RuleTask.apply (some (Transforms.ProofUse.stage .sealed successor initial))
    .pending = .advance (.filled ⟨member,[same inc plusOne]⟩) := rfl
example : RuleTask.apply (some (Transforms.HoleEquation.stage [same x y] (y,x)))
    .pending = .advance (.filled true) := rfl
example : RuleTask.apply (some (Transforms.HoleArguments.stage ⟨false,x,x,[⟨0,[],x,y⟩]⟩))
    .pending = .advance (.filled (some [same x y])) := rfl
example : RuleTask.apply (some (Transforms.HoleValue.stage (Validity.HoleEqualityCases.replace y)))
    .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.ScopeReduction.stage (.call inc plusOne)))
    .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.ScopeSearch.stage ⟨member,[same x y]⟩ .compute
    (.body (.plain inc)))) .pending = .advance (.filled ⟨inc,[]⟩) := rfl
example : RuleTask.apply (some (Transforms.HoleArm.stage 0 ⟨none,none,[]⟩))
    .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.HolePolicy.stage [same x y] (.atoms x y)))
    .pending = .advance (.filled none) := rfl

end

section
open Validity.BodyCases (body decl path)
open Validity.NameCases (root child)
open Validity.DependencyCases (callerAt before)
example : RuleTask.apply (some (Transforms.BodyContext.stage (decl root 4 none)))
    .pending = .advance (.filled (callerAt root)) := rfl
example : RuleTask.apply (some (Transforms.BodyLookup.stage (callerAt root)
    ⟨true,true,[some (body root),none]⟩)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.BodySite.stage
    (.lexical (.member (decl child 3 (some 1)))))) .pending =
    .advance (.filled (callerAt child)) := rfl
example : RuleTask.apply (some (Transforms.BodySite.opening
    (.member (decl child 3 none)) (path (body root)))) .pending =
    .advance (.filled before) := rfl
example : RuleTask.apply (some (Transforms.BodySite.opening
    (.free root) (path (body root)))) .pending = .reject () := rfl

end

section
open Validity.DefaultCases (definition member surface)
open Validity.GenericCases (atType param result selected)
open Validity.DependencyCases (before)

example : RuleTask.apply (some (Transforms.DefaultBody.stage definition))
    .pending = .advance (.filled (Validity.DefaultBody.prepare definition)) := rfl
example : RuleTask.apply (some (Transforms.DefaultAccess.stage (.inherited 2)))
    .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.GenericBody.stage (atType param).env
    {selected param with origin := .evidence})) .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.GenericAccess.stage member .development
    (surface Validity.DefaultCases.supplied))) .pending = .advance (.filled before) := rfl
example : RuleTask.apply (some (Transforms.GenericAccess.stage member .development
    (surface (.inherited 3)))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.GenericAccess.stage member (.release (.primitive 32))
    (atType param))) .pending = .advance (.filled (result param)) := rfl

end

section
open Validity.CheckedCases (rules query)
open Validity.DependencyCases (property callerAt before)
open Validity.NameCases (root)
open Validity.SignatureExamples (closed)
open Validity.WrittenCases (fact record)

example : RuleTask.apply (some (Transforms.EvidenceOrder.stage [⟨3,3,.opening⟩]))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.EvidencePrior.stage rules.prior [⟨3,3,.call⟩] 3))
    .pending = .advance (.filled true) := rfl
example : RuleTask.apply (some (Transforms.CheckedBody.stage rules ⟨3,.trustedSignature⟩))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.CheckedUse.stage rules (callerAt root)
    (query (property false)))) .pending = .advance (.filled before) := rfl
example : RuleTask.apply (some (Transforms.CheckedEquation.stage rules
    (fun k => ⟨k,.logical ⟨0,1,.direct,
      Validity.EquationCases.binary 3 (.slot 0) (.leaf (.number 10))⟩⟩)
    Validity.SignatureCases.member fact)) .pending =
      .advance (.filled ⟨.plain closed,.opened record [],closed⟩) := rfl
example : RuleTask.apply (some (Transforms.CheckedEquation.stage rules
    (fun k => ⟨k,.logical ⟨0,1,.direct,
      Validity.EquationCases.binary 3 (.slot 0) (.leaf (.number 11))⟩⟩)
    Validity.SignatureCases.member fact)) .pending = .reject () := rfl

end

section
open Validity.ReportCases (standard member)
open Validity.CheckedCases (rules gate)
open Validity.NameCases (root child)

example : RuleTask.apply (some (Transforms.OpeningReport.stage rules standard (member root)))
    .pending = .advance (.filled (member root)) := rfl
example : RuleTask.apply (some (Transforms.OpeningReport.stage rules standard (member child)))
    .pending = .reject (Validity.OpeningReport.message rules standard (member child) .ancestry) := rfl
example :
    let q : Validity.OpaqueProof.Obligation :=
      ⟨member root,1,fun _ => Validity.EquationCases.x,.slot 0,.here,[]⟩
    RuleTask.apply (some (Transforms.OpaqueProof.stage rules (gate fun _ => false) q))
      .pending = .reject (Validity.OpaqueProof.explain rules q) := rfl

end

section
open Validity.LawCases (ordinary relay arg job)
open Validity.ProjectedCases (table helper)

example : RuleTask.apply (some (Transforms.WitnessRoute.stage table [0]
    ⟨.argument 0,[.associated 1 0,.parent 0]⟩))
    .pending = .advance (.filled 2) := rfl
example : RuleTask.apply (some (Transforms.WitnessBinding.stage table [0] [arg,arg]))
    .pending = .advance (.filled [0,0]) := rfl
example : RuleTask.apply (some (Transforms.LawTarget.stage
    (.implementation (some (job 3 0)) (some (job 1 0)))))
    .pending = .advance (.filled (some (job 3 0))) := rfl
example : RuleTask.apply (some (Transforms.LawGraph.stage (relay arg 0)))
    .pending = .advance (.filled [⟨0,1,.call⟩,⟨1,0,.opening⟩]) := rfl
example : RuleTask.apply (some (Transforms.LawReview.stage ordinary (helper 6 [])))
    .pending = .advance (.filled true) := rfl
example : RuleTask.apply (some (Transforms.LawReview.stage ordinary
    (helper 0 [.associated 1 0,.parent 0])))
    .pending = .advance (.filled false) := rfl
example : RuleTask.apply (some (Transforms.LawReview.stage ordinary (helper 0 [.parent 7])))
    .pending = .reject () := rfl

end

section
open Validity.OverrideCases (runtime logical ordinaryBody candidate)
open Validity.LawCases (job)

example : RuleTask.apply (some (Transforms.OverrideContract.stage runtime runtime))
    .pending = .advance (.filled (Validity.SignatureView.view runtime.fields)) := rfl
example : RuleTask.apply (some (Transforms.OverrideContract.stage logical runtime))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.OverrideMember.stage (ordinaryBody runtime 8)
    runtime (some (job 1 1)) (candidate runtime 8)))
    .pending = .advance (.filled (.defined (job 3 1) ())) := rfl
example : RuleTask.apply (some (Transforms.OverrideMember.stage (ordinaryBody runtime 8)
    runtime (some (job 1 1)) (candidate runtime 7)))
    .pending = .reject (.body ()) := rfl
example : RuleTask.apply (some (Transforms.OverrideMember.stage (ordinaryBody logical 8)
    logical none (candidate runtime 8)))
    .pending = .reject .mismatch := rfl
example : RuleTask.apply (some (Transforms.OverrideMember.stage (ordinaryBody logical 8)
    logical (some (job 1 1)) none))
    .pending = .advance (.filled (.inherited (job 1 1))) := rfl

end

section
open Validity.MethodCases (template body initial completed atType)

example : RuleTask.apply (some (Transforms.MethodDefault.stage body (some template)))
    .pending = .advance (.filled (some ())) := rfl
example : RuleTask.apply (some (Transforms.MethodDefault.stage body none))
    .pending = .advance (.filled none) := rfl
example : RuleTask.apply (some (Transforms.MethodDefault.stage body
    (some {template with declared.contract := []}))) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.MethodInstance.stage completed.saved 0 [9]
    (.leaf (.typeName 9)) template)) .pending = .advance (.filled (atType 9)) := rfl
example : RuleTask.apply (some (Transforms.MethodInstance.stage initial.saved 0 [9]
    (.leaf (.typeName 9)) template)) .pending = .reject () := rfl

end

section
open Validity.MemberExamples (site)
open Validity.DefaultCases (member)

example : RuleTask.apply (some (Transforms.MemberKnowledge.stage member .development
    Validity.MemberExamples.supplied .ordinary)) .pending = .advance (.filled ⟨[],none⟩) := rfl
example : RuleTask.apply (some (Transforms.MemberKnowledge.stage member .development
    Validity.MemberExamples.supplied .explicit)) .pending = .advance (.filled ⟨[],some Validity.DependencyCases.before⟩) := rfl
example : RuleTask.apply (some (Transforms.MemberKnowledge.stage member .development
    (site (.inherited 3)) .explicit)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.MemberKnowledge.stage member
    (.release Validity.DependencyCases.owner) (site .bound) .explicit))
    .pending = .reject () := rfl

end

section
open Validity.ContractExamples (env ty)
open Validity.OverrideCases (runtime ordinaryBody)

example : RuleTask.apply (some (Transforms.ContractAlign.stage env.context [3,8] (.bound 8)))
    .pending = .advance (.filled (Validity.ContractAlign.localAt 1)) := rfl
example : RuleTask.apply (some (Transforms.ContractAlign.stage env.context [3,8] (.bound 0)))
    .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.ContractAlign.stage env.context []
    (.projection 7 (.projection 5 .self)))) .pending = .advance (.filled (.leaf (.typeName 1))) := rfl
example : RuleTask.apply (some (Transforms.RestateTerm.stage (Validity.ContractPair.catalog env)
    env.implementation.frame (.leaf (.name 9)) (.leaf (.name 8)))) .pending = .reject () := rfl

-- spec: gen.trait.contract
private def resultOnly (n : Nat) : Validity.ContractSyntax.Schema :=
  ⟨.runtime,[],[],[],[],[⟨.output 0,.part (ty n)⟩]⟩

example : RuleTask.apply (some (Transforms.ContractCheck.stage env
    ⟨resultOnly 32,resultOnly 1⟩)) .pending = .reject .mismatch := rfl
example : RuleTask.apply (some (Transforms.ContractBody.stage env
    (ordinaryBody runtime 7) (Validity.LawCases.job 3 1) 7 ⟨resultOnly 32,resultOnly 32⟩))
    .pending = .advance (.filled (⟨⟨runtime,runtime⟩,runtime⟩,())) := rfl
example : RuleTask.apply (some (Transforms.ContractBody.stage env
    (ordinaryBody runtime 7) (Validity.LawCases.job 3 1) 8 ⟨resultOnly 32,resultOnly 32⟩))
    .pending = .reject (.inr ()) := rfl
example : RuleTask.apply (some (Transforms.ContractBody.stage env
    (ordinaryBody runtime 7) (Validity.LawCases.job 3 1) 8 ⟨resultOnly 32,resultOnly 1⟩))
    .pending = .reject (.inl .mismatch) := rfl

end

section
open Validity.IndexCases (slot owner)

example : RuleTask.apply (some (Transforms.IndexCases.ask 4 [slot 4])) .pending =
    .advance (.filled ⟨⟨17,[owner 4]⟩,[owner 4]⟩) := rfl
example : RuleTask.apply (some (Transforms.IndexCases.ask 4 [slot 6])) .pending =
    .reject (.inr (.inr ())) := rfl
example : RuleTask.apply (some (Transforms.IndexCases.ask 4
    [{slot 4 with arg := .expression 4}])) .pending = .reject (.inl ()) := rfl
example : RuleTask.apply (some (Transforms.IndexViews.empty []
    ⟨.argument 0,[]⟩)) .pending = .reject (.inl ()) := rfl
example : RuleTask.apply (some (Transforms.IndexViews.empty [12,32]
    ⟨.argument 1,[]⟩)) .pending = .advance (.filled ⟨⟨32,[]⟩,[]⟩) := rfl

end

section
open Validity.LawExamples Validity.LawApplications

example : RuleTask.apply (some (Transforms.LawProgram.stage p 1 [7] noneAvailable [3]
    Validity.LawCases.arg id [requiredLaw])) .pending =
    .advance (.filled ([⟨3,1,reflexivity,.defined (Validity.LawCases.job 3 1) ()⟩],
      ⟨3,1,[7],(7 : Nat) = 7⟩)) := rfl
example : RuleTask.apply (some (Transforms.LawProgram.stage p 1 [7] noneAvailable []
    Validity.LawCases.arg id [requiredLaw])) .pending = .reject (.inr (.inl ())) := rfl
example : RuleTask.apply (some (Transforms.LawApply.stage check (trans 4) args)) .pending =
    .advance (.filled (.rel 4 1 3)) := rfl
example : RuleTask.apply (some (Transforms.LawApply.stage check (trans 9) args)) .pending =
    .reject (.argument ()) := rfl
example : RuleTask.apply (some (Transforms.LawApply.stage check (trans 4) (args.take 4))) .pending =
    .reject .tooFew := rfl
end

section
open Validity.LogicalExamples

example : RuleTask.apply (some (Transforms.LogicalUse.stage nested [] []
    (scope,.equiv))) .pending =
    .advance (.filled (.related (Validity.LogicalLift.sequence
      (Validity.LogicalLift.optional key)).rel [] [])) := rfl
example : RuleTask.apply (some (Transforms.LogicalUse.stage nested [] []
    ((fun k => decide (k ≠ 1)),.equiv))) .pending = .reject .partialEquiv := rfl
example : RuleTask.apply (some (Transforms.LogicalUse.stage nested [] []
    ((fun k => decide (k ≠ 1)),.same))) .pending = .advance (.filled (.identity [] [])) := rfl
example : RuleTask.apply (some (Transforms.LogicalPlan.stage
    (Validity.LogicalEntry.tuple (fun _ : Fin 13 => key)
      (fun _ => byKey .totalOrder) 5) scope)) .pending = .reject () := rfl
example : RuleTask.apply (some (Transforms.LogicalUse.stage (byKey .equiv) (7,true) (7,false)
    (scope,.le))) .pending = .reject .partialOrder := rfl

end

section
open Validity.LibraryCases

example : RuleTask.apply (some (Transforms.LibraryUse.stage entry wrong)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.LibraryUse.stage entry
    (Validity.LibraryCases.compare 2 .partialOrd))) .pending =
    .advance (.filled ⟨(.tuple 2 .partialOrd,body),Validity.LibraryCases.compare 2 .partialOrd⟩) := rfl

example : RuleTask.apply (some (Transforms.LibraryLink.stage .specialized
    (Validity.LibraryCases.compare 13 .partialOrd) entry)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LibraryProgram.stage .dictionary
    [Validity.LibraryCases.compare 2 .partialOrd,missing] entry)) .pending = .reject () := rfl

-- The input here is a family of already checked templates. This test
-- checks the key of each imported body, then links a whole program.
open Validity.TupleCatalog Validity.LibraryCode

-- spec: gen.std.tuple-impl
private def importBody {I X Y R : Type} (t : Key → Template I X Y R) :
    Validity.Stage (Key × Key) (Template I X Y R) Unit :=
  Validity.Stage.ofDecision
    (fun p => if p.1 = p.2 then .ok (t p.2) else .error ())
    (fun p c => p.1 = p.2 ∧ c = t p.2)
    (by intro p c; split <;> simp_all [eq_comm])

example (mode : Mode) (t : Key → Template Unit Nat (Option Ordering) (Option Ordering)) :
    ∃ os, (Validity.LibraryProgram.program mode (importBody t)
      [Validity.LibraryCases.compare 2 .partialOrd,Validity.LibraryCases.compare 0 .eq,
       Validity.LibraryCases.compare 2 .partialOrd]).check some = .ok os := by
  apply (Validity.LibraryProgram.possible ..).mpr
  refine ⟨fun k _ => ⟨k,t k,rfl,rfl,rfl⟩,?_⟩
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl <;>
    exact ⟨by simp [Listed, Validity.LibraryCases.compare],fun i => ⟨_,rfl⟩⟩

example (mode : Mode) :
    let absent := Key.aggregate .slice .eq
    (Validity.LibraryProgram.program mode (importBody (fun _ => body)) []).check
      (fun k => if k = absent then none else some k) = .error (.inl ()) := by
  intro absent
  have h := Validity.LibraryBuild.unused (importBody (fun _ => body))
    (fun k => if k = absent then none else some k) absent trivial (by simp)
  simp only [Validity.LibraryProgram.program,Validity.Stage.thenDo,h]

end

section
open Validity.PointerCases

example : RuleTask.apply (some (Transforms.PointerCall.stage
    (.compare (.data 1) (.data 2) .ord))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PointerCall.pipeline
    (args (cell 1 5) (cell 2 6) []) (.compare (.data 3) (.data 3) .eq))) .pending =
    .advance (.filled (.inl true,[])) := rfl

example : RuleTask.apply (some (Transforms.PointerIdentity.stage
    [(cell 1 5).val] (cell 2 6).val)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AddressUse.stage reused .input
    (.nullable none))) .pending = .advance (.filled (.inl 0)) := rfl

example : RuleTask.apply (some (Transforms.AddressUse.stage reused .input
    (.pointerBlock (cell 1 5)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AddressWitness.stage reused 8192
    .missing)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PointerReturn.execution reused 8192
    (Validity.ReturnCases.exit ⟨8,false⟩) [(cell 1 5).val]
    (.named (some (cell 2 6)) rfl))) .pending =
    .advance (.filled (some (cell 2 6),[(cell 1 5).val])) := rfl

example : RuleTask.apply (some (Transforms.PointerReturn.stage reused 8192
    { Validity.ReturnCases.exit ⟨8,false⟩ with position := .operand }
    (.named (some (cell 2 6)) rfl))) .pending = .reject () := rfl

end

section
open Validity.BlockHistory Validity.PointerCases

example : RuleTask.apply (some (Transforms.BlockMemory.stage (first 8) 8 ⟨0,1⟩)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.BlockMemory.stage released 0 ⟨0,0⟩)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.ClaimOffset.stage bounds 8 root 8 1 .missing))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ClaimOffset.stage bounds 16 root 8 1
    (.proved (Validity.OffsetRun.element bounds 16 root 8 2 (extent 2) 1 (by decide)))))
    .pending = .advance (.filled (⟨⟨0,8⟩,⟨4,[]⟩,1⟩,16)) := rfl

example : RuleTask.apply (some (Transforms.PointerABI.stage ⟨4,4,by decide⟩ reused none))
    .pending = .advance (.filled 0) := rfl

example : RuleTask.apply (some (Transforms.PlacedOrder.stage ⟨4,4,by decide⟩ reused
    (cell 0 4,cell 1 5))) .pending = .advance (.filled (true,.eq)) := rfl

example : RuleTask.apply (some (Transforms.CoreAddress.pipeline () (fun _ => none) 3
    reused .input (.named (cell 0 4)))) .pending =
    .advance (.filled (Validity.CoreAddress.assign (fun _ => none) 3 8192,())) := rfl

example : RuleTask.apply (some (Transforms.PointerOperand.stage reused ⟨64,.u64,.mutable⟩
    (.optional none))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PointerOperand.stage reused ⟨32,.u64,.shared⟩
    (.pointer (cell 1 5)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PointerValue.stage () (fun _ _ _ => [])
    () reused ⟨.bool,cell 0 4⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PointerOperand.pipeline
    (Validity.OperandCases.read reused Unit) .addressed ⟨64,.u64,.shared⟩
    ⟨(),fun _ _ => some (.optional none)⟩)) .pending =
    .advance (.filled (.set 0,.optional none,())) := rfl

example : RuleTask.apply (some (Transforms.PointerOperand.pipeline
    (Validity.OperandCases.read reused Unit) .frame ⟨64,.u64,.byValue⟩
    ⟨(),fun _ _ => none⟩)) .pending = .reject (.inl ()) := rfl

end

section
open Validity.BlockHistory Validity.PointerCases

example : RuleTask.apply (some (Transforms.ClaimOffset.stage bounds 16 root 8 0
    (.proved (Validity.OffsetRun.element bounds 16 root 8 2 (extent 2) 0 (by decide)))))
    .pending = .advance (.filled (root,16)) := rfl

example : Validity.PointerSpace.elem (Validity.PointerSpace.elem root 0 3) 0 4 =
    ⟨⟨0,0⟩,⟨4,[]⟩,7⟩ := rfl

end

section
open Validity.ForeignCases Validity.EmptyTicket

example : RuleTask.apply (some (Transforms.ForeignValue.stage .result .unit)) .pending =
    .advance (.filled .void) := by
  rw [RuleTask.advance_iff]
  change (Validity.ForeignValue.stage .result).check .unit = _
  simp [Validity.ForeignValue.stage,Stage.ofDecision,Except.mapError,
    Validity.ForeignValue.unit_result.1]

example : RuleTask.apply (some (Transforms.ForeignValue.stage .field .unit)) .pending =
    .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.ForeignValue.stage .field).check .unit = _
  simp [Validity.ForeignValue.stage,Stage.ofDecision,Except.mapError,
    Validity.ForeignValue.unit_result.2.1]

example : RuleTask.apply (some (Transforms.ForeignDeclaration.stage
    [⟨true,false,false,.union⟩])) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.ForeignDeclaration.stage).check [⟨true,false,false,.union⟩] = _
  simp [Validity.ForeignDeclaration.stage,Stage.ofDecision,Except.mapError,
    Validity.ForeignCases.union]

example : RuleTask.apply (some (Transforms.ForeignDeclaration.signatureStage
    ⟨[.record qualified [u32,boolean]],u32⟩)) .pending = .advance (.filled .value) := by
  rw [RuleTask.advance_iff]
  change (Validity.ForeignDeclaration.signatureStage).check ⟨[.record qualified [u32,boolean]],u32⟩ = _
  simp [Validity.ForeignDeclaration.signatureStage,Stage.ofDecision,Except.mapError,
    Validity.ForeignCases.pair.1]

example : RuleTask.apply (some (Transforms.RecordLayout.stage
    [c.scalar .boolean,c.scalar (.integer 32 true),c.scalar .boolean])) .pending =
    .advance (.filled ⟨[0,4,8],⟨12,4⟩⟩) := rfl

example : RuleTask.apply (some (Transforms.ForeignRecord.stage c .parameter
    (.alias localPair))) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.ForeignRecord.stage c .parameter).check (.alias localPair) = _
  simp [Validity.ForeignRecord.stage,Stage.ofDecision,Except.mapError,
    Validity.ForeignRecord.lower,Validity.ForeignValue.admit,localPair,
    Validity.ForeignValue.classify,Bind.bind,Except.bind]

example : RuleTask.apply (some (Transforms.TargetLayout.pipeline c ⟨4,4,by decide⟩
    (.nullable 99))) .pending = .advance (.filled ⟨4,4⟩) := rfl

example : RuleTask.apply (some (Transforms.CellLayout.pipeline ⟨⟨0,0⟩,⟨4,[]⟩,0⟩ 3 c
    ⟨8,8,by decide⟩ (.ordinary ⟨[],⟨0,1⟩⟩))) .pending =
    .advance (.filled ⟨⟨⟨0,0⟩,⟨4,[]⟩,3⟩,0⟩) := rfl

example : RuleTask.apply (some (Transforms.LinearHome.stage Unit visible
    (.whole (ticket 0)))) .pending = .advance (.filled (.opened ⟨none,[]⟩)) := rfl

example : RuleTask.apply (some (Transforms.LinearHome.stage Unit
    {visible with owned := false} (.whole (ticket 0)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LinearHome.transfer Unit .moved)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.EmptyTicket.stage Unit
    (.opened (ticket 3)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PayloadEffects.stage
    [.effect .construct 0,.write 0 [],.effect .call 1,.write 2 [],.effect .destroy 3]))
    .pending = .advance (.filled [.effect .construct 0,.effect .call 1,.effect .destroy 3]) := rfl

end

section
open Validity.ExitExamples

example : RuleTask.apply (some (Transforms.LoanRestore.stage Nat
    (.memory .frame true (some 5)))) .pending = .advance (.filled (.whole .plain 5)) := rfl

example : RuleTask.apply (some (Transforms.LoanRestore.stage Nat
    (.memory .frame true none))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeEnd.stage Nat 3
    ⟨fun _ => some .moved,[⟨3,[1,0]⟩]⟩)) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.ScopeEnd.stage Nat 3).check _ = _
  simp [Validity.ScopeEnd.stage,Stage.ofDecision,Except.mapError,
    Validity.ScopeEnd.finish,Validity.ScopeEnd.clean]

example : RuleTask.apply (some (Transforms.FieldCleanup.stage Nat (guard .own)))
    .pending = .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.FieldCleanup.stage Nat).check _ = _
  simp [Validity.FieldCleanup.stage,Stage.ofDecision,Except.mapError,
    Validity.FieldCleanup.prepare,lost_field.1]

example : RuleTask.apply (some (Transforms.DropFields.stage trace []
    (.intact 7 [(.own,7),(.own,7)]))) .pending =
    .advance (.filled ([.own 7,.own 7],[7,7])) := by
  rw [RuleTask.advance_iff]
  change (Validity.DropFields.stage trace []).check _ = _
  simp [Validity.DropFields.stage,Stage.ofDecision,Except.mapError,
    repeated]

end

section
open Validity.DropExamples

example : RuleTask.apply (some (Transforms.DropDeclaration.stage
    ⟨[.resolved false],automatic⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropDeclaration.stage
    ⟨[.markedParameter 7],automatic⟩)) .pending = .advance (.filled automatic) := rfl

example : RuleTask.apply (some (Transforms.DropPayload.stage Nat
    ⟨.own,some 2,2,[],[(.linear,4)]⟩)) .pending =
    .advance (.filled ⟨.matched,[.whole .linear 4]⟩) := rfl

example : RuleTask.apply (some (Transforms.DropPayload.stage Nat
    ⟨.own,some 2,2,[1],[(.linear,4)]⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropStatus.stage (some file)))
    .pending = .advance (.filled .conditional) := rfl

example : RuleTask.apply (some (Transforms.CoreDrop.stage invoke [0,1]
    (.marked 7 (some file)) (.whole .supplied 4))) .pending =
    .advance (.filled ⟨.dictionary 7 file,4,.moved,[0,1]⟩) := rfl

example : RuleTask.apply (some (Transforms.CoreDrop.stage invoke [1]
    (.marked 7 (some file)) (.whole .supplied 4))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.CoreDrop.stage invoke [0,1]
    (.marked 7 none) (.whole .linear 4))) .pending = .reject () := rfl

end

section
open Validity.DropCases Validity.DropExamples

example : RuleTask.apply (some (Transforms.DropHeader.stage (shelf unitParam))) .pending =
    .advance (.filled ⟨[unitParam],.owned⟩) := rfl

example : RuleTask.apply (some (Transforms.DropHeader.stage
    (shelf {unitParam with fixed := [.needsMut 0]}))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropBound.stage ⟨false,.unrestricted⟩
    (some arena))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropInstance.stage [unitParam] arena
    [none])) .pending = .advance (.filled none) := rfl

example : RuleTask.apply (some (Transforms.WrittenEnd.stage invoke [] 5 [7]
    none .takeApart)) .pending = .advance (.filled (.apart [7] [])) := rfl

example : RuleTask.apply (some (Transforms.WrittenEnd.stage invoke [] 5 [7]
    (some arena) .takeApart)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropUse.pipeline invoke [] 5 3
    unitParam.base (.lose .exit) none)) .pending = .reject (.inl ()) := rfl

example : RuleTask.apply (some (Transforms.DropUse.pipeline invoke [] 5 3
    unitParam.base (.lose .exit) (some arena))) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.DropUse.pipeline invoke [2] 5 3
    unitParam.base (.lose .exit) (some arena))) .pending =
    .advance (.filled (.ended .exit ⟨.dictionary 3 arena,5,.moved,[2]⟩)) := rfl

example : RuleTask.apply (some (Transforms.DropMember.stage Validity.MemberCases.ticket
    Validity.MemberCases.item)) .pending = .advance (.filled Validity.MemberCases.ticket) := rfl

example : RuleTask.apply (some (Transforms.DropMember.stage Validity.MemberCases.ticket
    Validity.MemberCases.other)) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.DropMember.stage Validity.MemberCases.number
    {Validity.MemberCases.item with needCopy := true})) .pending = .reject (.inl ()) := rfl

end

section
open Validity.PermissionType Validity.DropMethodCases Validity.DropExamples

example : RuleTask.apply (some (Transforms.PermissionParts.pipeline Validity.PermissionCases.nested
    (.atom (.associated 8)))) .pending = .advance (.filled [5,5]) := by
  rw [RuleTask.advance_iff]
  exact Validity.PermissionCases.twice

example : RuleTask.apply (some (Transforms.DropSignature.stage context
    ⟨some unit,some unit,none⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropSignature.stage context
    ⟨some unit,some (.merged (permission 2) (permission 2)),some unit⟩)) .pending =
    .advance (.filled ⟨unit,.merged (permission 2) (permission 2),unit⟩) := rfl

example : RuleTask.apply (some (Transforms.DropSignature.stage context
    ⟨some unit,some unit,some (.merged unit unit)⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropHelper.stage invoke [] 0 7 .method
    (some ⟨unit,unit,unit⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropHelper.stage invoke [] 0 7 .helper
    none)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.DropSupply.stage invoke (fun _ => file)
    (fun _ => .concrete file) .matched [])) .pending = .advance (.filled []) := by
  rw [RuleTask.advance_iff]
  change (Validity.DropSupply.stage invoke (fun _ => file) (fun _ => .concrete file) .matched).check [] = _
  rw [Stage.accepts]
  exact ⟨[],⟨[],rfl,rfl,by simp⟩,.done⟩

end

section
open Validity.PermissionPlan Validity.PermissionPlanCases

example : RuleTask.apply (some (Transforms.PermissionPlan.stage pair []
    [need .take,need .take])) .pending =
    .advance (.filled [⟨2,.take⟩,⟨1,.take⟩]) := by
  rw [RuleTask.advance_iff]
  exact spent.2.2

example : RuleTask.apply (some (Transforms.PermissionPlan.stage limited []
    [need .read,need .write])) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  exact competing.1

example : RuleTask.apply (some (Transforms.PermissionPlan.stage limited []
    [need .read,.passed ⟨2,.write⟩])) .pending =
    .advance (.filled [⟨1,.read⟩,⟨2,.write⟩]) := by
  rw [RuleTask.advance_iff]
  exact Validity.PermissionPlanCases.reserved

example : RuleTask.apply (some (Transforms.PermissionInput.stage
    [⟨none,[7],some 9⟩,⟨some 3,[4],none⟩,⟨none,[],some 8⟩])) .pending =
    .advance (.filled [[7],[3,4],[8]]) := rfl

example (specialize : Stage (List (List Nat)) (List Entry) Unit) :
    RuleTask.apply (some (Transforms.PermissionInput.plan specialize [] pair
      [⟨some 1,[],none⟩,⟨none,[],none⟩])) .pending = .reject (.inl (.inl ())) := by
  rw [RuleTask.reject_iff]
  exact Validity.PermissionInput.cannot_infer specialize [] pair
    [⟨some 1,[],none⟩,⟨none,[],none⟩] (by simp)

end

section
open Validity.ContractList Validity.ContractTrial Validity.UnitOperand Validity.ContractRequest

-- The declaration uses ContractPlan.Written, a reducible alias for Stage.
example : RuleTask.apply (some (Transforms.ContractTrial.written (write,edit))) .pending =
    .advance (.filled ⟨2,.write⟩) := rfl

example : RuleTask.apply (some (Transforms.ContractList.stage
    [.fixed,.exposed (some 2),.exposed none] (.positional [3,4]))) .pending =
    .advance (.filled [none,some 3,some 4]) := rfl

example : RuleTask.apply (some (Transforms.ContractList.stage
    [.exposed (some 2),.fixed] (.named [(2,3),(2,4)]))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ContractColumns.stage Validity.SparseCases.tick
    (.member [some 8,some 9]) (.named [(9,4)]))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ContractOutputs.pipeline Validity.SparseCases.results
    .direct [] (.named [(1,12)]))) .pending =
    .advance (.filled [(.permission 8 scalar,some 12),(.permission 7 scalar,none)]) := rfl

example : RuleTask.apply (some (Transforms.UnitOperand.stage 3 ⟨unit,.write⟩ none)) .pending =
    .advance (.filled (.borrow unit .exclusive (.localSlot 3 ()))) := by
  rw [RuleTask.advance_iff]
  change (Validity.UnitOperand.stage _ _).check _ = _
  rw [Stage.accepts]
  exact ⟨(Validity.PermissionParts.empty _).mp (by simp [unit,Validity.PermissionParts.parts]),
    .omitted .exclusive⟩

example : RuleTask.apply (some (Transforms.ContractCall.stage ctx .written
    Validity.UnitCases.full .direct (.named [(3,actual .exclusive 9),(2,actual .exclusive 9)])))
    .pending = .reject (.inr (.inr ())) := by
  rw [RuleTask.reject_iff]
  exact Validity.UnitCases.overlap

example : RuleTask.apply (some (Transforms.ContractCall.through ctx .generated
    Validity.UnitCases.full .direct Validity.ContractCall.erase (.named []))) .pending =
    .advance (.filled ()) := by
  rw [RuleTask.advance_iff]
  exact Validity.ContractBoundary.generated_call

example : RuleTask.apply (some (Transforms.ContractCall.stage ctx .written
    Validity.SparseCases.tick .direct (.named [(1,.permission edit)]))) .pending =
    .advance (.filled ⟨[.permission ⟨scalar,.read⟩ none,.permission write (some edit)],
      (),[⟨1,.read⟩,⟨2,.write⟩]⟩) := by
  rw [RuleTask.advance_iff]
  exact Validity.SparseCases.tick_call

end

section
open Validity.MergedPlace Validity.MergedCases Validity.MergedEffect Validity.MergedReturn

example : RuleTask.apply (some (Transforms.MergedPlace.stage journal cache m .replace))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.MergedPlace.stage journal cache m (.project .right)))
    .pending = .advance (.filled (cache,r)) := rfl

example : RuleTask.apply (some (Transforms.MergedEffect.stage initial r .endAccess))
    .pending = .advance (.filled (change initial r .endAccess)) := rfl

example : RuleTask.apply (some (Transforms.MergedEffect.boundary initial [l]))
    .pending = .advance (.filled (refresh initial [m])) := rfl

example : RuleTask.apply (some (Transforms.MergedLoan.pipeline .exclusive journal
    [(.exclusive,r)] (arg journal l))) .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact simultaneous

example : RuleTask.apply (some (Transforms.MergedReturn.call initial
    (.merged journal journal) [] (.merged (arg journal m) (arg journal m)))) .pending =
    .advance (.filled (finish initial (.pair (.actual [m]) (.actual [m])))) := by
  rw [RuleTask.advance_iff]
  exact (parameter initial).1

end

section
open Validity.BorrowCases Validity.BorrowParts Validity.BorrowCall Validity.BorrowExamples

example : RuleTask.apply (some (Transforms.BorrowCall.call
    (owner [] [[(1,journal)],[(2,cache)]])
    [⟨0,.exclusive,[],1⟩,⟨1,.exclusive,[],2⟩])) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.BorrowCall.call
    (owner [] [[(1,journal)],[(2,journal),(3,cache)]])
    [⟨0,.exclusive,[],1⟩,⟨1,.exclusive,[],2⟩])) .pending =
    .advance (.filled [(⟨0,.exclusive,[],1⟩,.projection 9 1 2),
      (⟨1,.exclusive,[],2⟩,.projection 9 1 3)]) := rfl

example : RuleTask.apply (some (Transforms.BorrowWritten.stage pair
    (.whole pair (atPlace 3)))) .pending = .advance (.filled [⟨pair,[atPlace 3]⟩]) := by
  rw [RuleTask.advance_iff]
  change (Validity.BorrowWritten.stage _).check _ = _
  rw [Stage.accepts]
  exact Validity.BorrowWritten.Lends.whole

example : RuleTask.apply (some (Transforms.BorrowBlock.stage atPlace
    (direct [(2,journal),(1,journal)])
    [((.exclusive,journal),none),((.exclusive,journal),some (.whole (.exclusive,journal) (atPlace 2)))]))
    .pending = .advance (.filled ⟨[none,some [actual journal 2]],[(⟨0,.exclusive,[],1⟩,.ordinary 1)]⟩) := by
  rw [RuleTask.advance_iff]
  change (Validity.BorrowBlock.stage _ _).check _ = _
  rw [Stage.accepts]
  exact (Validity.BorrowBlock.valid ..).mp reserved

end

section
open Validity.MergedExamples Validity.BorrowCases
open Validity.MergedOperand

example : RuleTask.apply (some (Transforms.MergedUse.stage facts (.generic .inferred)
    (.merged journal journal))) .pending = .reject .unsized := by
  rw [RuleTask.reject_iff]
  change (Validity.MergedUse.stage _ _).check _ = _
  exact generic

example : RuleTask.apply (some (Transforms.MergedExport.stage facts
    (["std","perm","Merged"],[journal,cache]))) .pending =
    .advance (.filled (.merged journal cache)) := by
  rw [RuleTask.advance_iff]
  change (Validity.MergedExport.stage _).check _ = _
  rw [Stage.accepts]
  exact Validity.MergedExport.Resolves.exportOf .standard (.leaf rfl) (.leaf rfl)

example : RuleTask.apply (some (Transforms.MergedRuntime.stage (fun n => decide (n = 2))
    [(4,1),(7,2),(4,1)])) .pending =
    .advance (.filled [.mayAlias 4,.mayAlias 4]) := rfl

example : RuleTask.apply (some (Transforms.MergedFrame.stage env
    [((.exclusive,.merged inner small),[])] Validity.MergedExamples.both))
    .pending = .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.MergedFrame.stage _ _).check _ = _
  have h := nested_conflict
  unfold trial at h
  simp only [Validity.MergedFrame.stage,Stage.ofDecision]
  cases e : Validity.MergedFrame.run _ _ _ <;> rw [e] at h <;> first | rfl | contradiction | cases h

end

section
open Validity.ModeCases Validity.BorrowCases
open Validity.ModePair (headers unit)
open Validity.ModeLibrary (bounds entries)
open Validity.AllocatorCases (external provider)
open Validity.MergedExamples (facts arena small)

example : RuleTask.apply (some (Transforms.ModeLibrary.stage counter .iterator
    ⟨some bounds,some bounds,[entries]⟩)) .pending =
    .advance (.filled [headers counter]) := by
  rw [RuleTask.advance_iff]
  change (Validity.ModeLibrary.stage _ _).check _ = _
  rw [Stage.accepts]
  exact (Validity.ModeLibrary.checked ..).mp (Validity.ModeLibrary.iterator _)

example : RuleTask.apply (some (Transforms.ModeMethod.stage counter
    ⟨entries,[(.exclusive,.needsMut)]⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ClosureParameter.arguments
    [⟨3,.closure [],[⟨unit,.read⟩,⟨journal,.write⟩]⟩])) .pending =
    .advance (.filled [⟨3,0,.shared,unit⟩,⟨3,1,.exclusive,journal⟩]) := rfl

example : RuleTask.apply (some (Transforms.ClosureBlame.stage one (headers counter)
    [⟨1,0,.exclusive,journal⟩])) .pending = .reject (.entry ⟨1,0,.exclusive,journal⟩) := by
  rw [RuleTask.reject_iff]
  exact Validity.ClosureCases.for_each

example : RuleTask.apply (some (Transforms.ClosureLifetime.schedule
    (.live Validity.ClosureCases.received) [.invoke 0 [],.invoke 0 [],.finish])) .pending =
    .advance (.filled .returned) := rfl

example : RuleTask.apply (some (Transforms.AllocatorNeeds.pipeline facts .finishIn
    (.arena 8 provider))) .pending = .advance (.filled [(.shared,unit),(.exclusive,arena)]) := by
  rw [RuleTask.advance_iff]
  change (Validity.AllocatorNeeds.pipeline _ _).check _ = _
  rw [Validity.AllocatorNeeds.through_arena]
  exact ⟨external,(Validity.AllocatorNeeds.projected ..).mp Validity.AllocatorCases.shared.1,.finishIn⟩

end

section
open Validity.ClosureScopeCases (here alive thread lifetime)
open Validity.BorrowCases (journal cache)
open Validity.ClosureTraitCases (facts)

example : RuleTask.apply (some (Transforms.ClosurePrefix.stage
    ⟨.brackets [],.complete [9] [],true⟩)) .pending =
    .advance (.filled (.closure [] [9] [])) := rfl

example : RuleTask.apply (some (Transforms.ClosureHeader.pipeline (fun _ => none)
    (.trait [thread]) ⟨.brackets [5],.complete [3] [],false⟩)) .pending =
    .advance (.filled (.generic [5] [(3,thread)] [])) := rfl

example : RuleTask.apply (some (Transforms.ClosureBinders.stage .unknown
    [⟨3,none⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ClosureEscape.pipeline here [] []
    [alive])) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.ClosureCallers.stage (fun _ _ => true)
    [(3,lifetime)] [] [.leaf (.name 13)])) .pending =
    .advance (.filled ⟨[],[(3,.leaf (.name 13))]⟩) := rfl

example : RuleTask.apply (some (Transforms.ClosureOwn.stage [0]
    [.permission ⟨journal,.write⟩,.fact 4])) .pending =
    .advance (.filled ⟨[0],[4],[⟨journal,.write⟩]⟩) := rfl

example : RuleTask.apply (some (Transforms.ClosureRoute.stage
    [⟨0,.read,some journal⟩,⟨1,.read,some cache⟩] [⟨journal,.read⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ClosureInference.pipeline facts
    (Validity.ClosureMapper.slots ⟨none,none⟩) [⟨cache,.read⟩,⟨journal,.read⟩])) .pending =
    .advance (.filled (Validity.ClosureMapper.result ⟨.tuple [cache,journal],.tuple []⟩)) := by
  rw [RuleTask.advance_iff]
  exact Validity.ClosureTraitCases.tuple

end

section
open Validity.ClosureParseCases (env ambiguous handleName)
open Validity.ClosureNeedCases (caller shared abort one context)

example : RuleTask.apply (some (Transforms.CaptureSyntax.stage
    [⟨some .shared,none⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.CaptureResolution.pipeline env
    [handleName,⟨some .exclusive,some (.name 1)⟩])) .pending =
    .advance (.filled [.value .take 5,.byType .write 6]) := rfl

example : RuleTask.apply (some (Transforms.ClosureStart.pipeline
    ⟨some [⟨none,none⟩],none,some [],none⟩)) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.ClosureStart.pipeline
    ⟨some [⟨none,none⟩],none,none,none⟩)) .pending = .advance (.filled .fallback) := rfl

example : RuleTask.apply (some (Transforms.ClosureBody.pipeline
    { ambiguous with frames := [.head .usingSource] }
    ⟨none,none,some [],none⟩)) .pending =
    .advance (.filled (.closure ⟨none,none,[],none⟩ (.expression 7))) := rfl

example : RuleTask.apply (some (Transforms.ClosureNames.pipeline env
    { ambiguous with frames := [.parens,.head .whileTest] }
    ⟨some [handleName],some [4],some [],some 9⟩)) .pending =
    .advance (.filled (.closure ⟨some [.use .take (.name 0)],some [4],[],some 9⟩
      (.block [3] 8) [.value .take 5])) := rfl

example : RuleTask.apply (some (Transforms.ClosureEntries.stage
    Validity.ClosureNeedCases.env [] [.fact (some 8) .read 4])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ClosureInvocation.pipeline
    Validity.ClosureNeedCases.env [] caller (.named []) [abort])) .pending =
    .advance (.filled (one .read)) := by
  rw [RuleTask.advance_iff]
  exact Validity.ClosureNeedCases.may_abort

example : RuleTask.apply (some (Transforms.ClosureStorage.repeatCalls ⟨shared,()⟩
    Unit (List Validity.PermissionPlan.Use)
    [(caller,.named []),(context [],.named [])])) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  change (Validity.ClosureStorage.calls ⟨shared,()⟩
    [(caller,.named []),(context [],.named [])]).mapError (fun _ => ()) = .error ()
  rw [Validity.ClosureNeedCases.revoked]; rfl

end

section
open Validity.CaptureFactCases (schema zero given branch xs i assertion known)
open Validity.CaptureScopeCases (outer inner without caller requests)
open Validity.VersionLoop (yIsOne)

example : RuleTask.apply (some (Transforms.VersionLoop.stage zero
    [[⟨0,[0]⟩,⟨1,[]⟩]] yIsOne)) .pending =
    .advance (.filled (Validity.VersionRead.read zero yIsOne)) := rfl

example : RuleTask.apply (some (Transforms.VersionLoop.stage zero
    [[],[⟨0,[1]⟩]] yIsOne)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.CaptureAnchor.stage [.value .read 7]
    (.ref ⟨7,[2]⟩))) .pending = .advance (.filled (.ref ⟨0,[2]⟩)) := rfl

example : RuleTask.apply (some (Transforms.CaptureTypes.stage schema
    [xs,.value .write 7,assertion 4])) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  exact Validity.CaptureFactCases.mutable_index.1

example : RuleTask.apply (some (Transforms.CaptureFacts.pipeline schema branch
    [xs,i,assertion 4])) .pending = .advance (.filled [known]) := by
  rw [RuleTask.advance_iff]
  change (Validity.CaptureFacts.pipeline schema branch).check [xs,i,assertion 4] = .ok [known]
  cbv

example : RuleTask.apply (some (Transforms.CaptureSchedule.stage schema branch
    [xs,i,assertion 4])) .pending = .advance (.filled [known]) := by
  rw [RuleTask.advance_iff]
  apply (Validity.CaptureSchedule.equivalent schema branch [xs,i,assertion 4] [known]).mpr
  cbv

example : RuleTask.apply (some (Transforms.CaptureFacts.pipeline schema
    { given with now := Validity.VersionPath.write ⟨7,[]⟩ zero }
    [xs,i,.value .take 8])) .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.CaptureFactCases.older

example : RuleTask.apply (some (Transforms.CaptureAccess.pipeline [outer,inner] requests
    caller)) .pending =
    .advance (.filled ⟨[.runtime 2,.runtime 3,.permission 1,.runtime 4],[]⟩) := by
  rw [RuleTask.advance_iff]
  exact Validity.CaptureScopeCases.nested

example : RuleTask.apply (some (Transforms.CaptureAccess.pipeline [without,inner] requests
    caller)) .pending = .reject (.inl ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.CaptureScopeCases.skipped

end

section
open Validity.CaptureCases (req outer twice saved paths scope combined)
open Validity.ClosureNeedCases (env)

example : RuleTask.apply (some (Transforms.CaptureAcquire.pipeline env
    (outer 4) [(.take,req 4)])) .pending = .reject (.inl ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.CaptureCases.not_fungible

example : RuleTask.apply (some (Transforms.CaptureAcquire.pipeline env
    (scope []) [(.read,req 1)])) .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.CaptureCases.missing

example : RuleTask.apply (some (Transforms.CaptureLive.pipeline paths env
    (outer 3) twice [(.read,req 3)])) .pending = .advance (.filled (saved 3 .shared)) := by
  rw [RuleTask.advance_iff]
  exact Validity.CaptureCases.generic.1

example : RuleTask.apply (some (Transforms.CaptureLive.pipeline paths env (outer 1)
    [.invoke [],.outside (.exclusive,paths 7),.invoke []] [(.read,req 1)])) .pending =
      .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.CaptureCases.between

example : RuleTask.apply (some (Transforms.CaptureInside.storage
    (saved 2 .exclusive))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.CaptureCombined.pipeline
    (combined (outer 2)) Validity.CaptureFactCases.env
    [⟨some .plain,some (.name 7)⟩,⟨some .shared,some (.compound 2)⟩])) .pending =
      .advance (.filled ([],saved 2 .shared)) := by
  rw [RuleTask.advance_iff]
  exact Validity.CaptureCases.using_key.1

end

section
open Validity.BarCases (one packageOf showBound)
open Validity.CallbackCases (emptyScope value positive ctx loan request frame site)
open Validity.ClosureCases (received)

example : RuleTask.apply (some (Transforms.BarArguments.pipeline .expression .preludeAny
    [.bars one])) .pending = .advance (.filled (packageOf [(0,[showBound])])) := by
  rw [RuleTask.advance_iff]
  exact Validity.BarCases.constructor

example : RuleTask.apply (some (Transforms.BarArguments.pipeline .type (.other 0)
    [.bars one])) .pending =
      .advance (.filled (.args [.bars ⟨[(some 0,.node 1)],some (.node 3)⟩])) := by
  rw [RuleTask.advance_iff]
  exact Validity.BarCases.same_text.1

example : RuleTask.apply (some (Transforms.BarArguments.pipeline .type .preludeAny
    [.bars {one with ending := .none}])) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.SignatureRows.stage emptyScope 0
    [positive,value])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.CallbackScope.pipeline ctx
    ⟨[],false,.needs⟩)) .pending = .reject (.inl (.inl ())) := rfl

example (k : Nat) : RuleTask.apply (some (Transforms.CallbackSpecialize.pipeline id ctx
    (request k) loan)) .pending = .advance (.filled (frame k)) := by
  rw [RuleTask.advance_iff]
  exact Validity.CallbackCases.lifetime k

example : RuleTask.apply (some (Transforms.CallbackPass.pipeline ctx site id
    [request 20,request 21] loan)) .pending =
      .advance (.filled ⟨received,[frame 20,frame 21]⟩) := by
  rw [RuleTask.advance_iff]
  exact Validity.CallbackCases.different_keys

example : RuleTask.apply (some (Transforms.CallbackCheck.pipeline
    (Validity.CallbackCheck.pointwise (Validity.CallbackCases.fits 21)) id ctx
    (request 20) loan)) .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.CallbackCases.wrong_key.1

example : RuleTask.apply (some (Transforms.CallbackScope.pipeline ctx
    ⟨[],false,.arrow (.node 9)⟩)) .pending = .reject (.inr ()) := rfl

end

section
open Validity.TupleSyntaxCases (arrow u32 optionArg outer fact)
open Validity.ContractScopeCases (emptyScope exampleOf num pos value)
open Validity.TupleFields (pack)

example : RuleTask.apply (some (Transforms.TupleSyntax.stage
    ⟨[(.absent,some arrow)],false⟩)) .pending =
      .advance (.filled (.grouped arrow)) := by
  rw [RuleTask.advance_iff]
  exact Validity.TupleSyntaxCases.paren_fn

example : RuleTask.apply (some (Transforms.TupleSyntax.stage
    ⟨[(.named 7,none)],true⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.TupleFields.pipeline outer 0 optionArg))
    .pending = .advance (.filled (pack [num,fact 3 (.slot 0) (.outer 0)])) := by
  rw [RuleTask.advance_iff]
  exact Validity.TupleSyntaxCases.inside_option

example : RuleTask.apply (some (Transforms.TupleBoundary.pipeline .resultList emptyScope 0
    ⟨[(.named 2,some u32)],false⟩)) .pending =
      .advance (.filled ⟨[num],Validity.SignatureRefs.extend emptyScope (some 2) 0⟩) := by
  rw [RuleTask.advance_iff]
  exact Validity.ContractScopeCases.single

example : RuleTask.apply (some (Transforms.ContractScope.stage emptyScope (exampleOf 1)))
    .pending = .advance (.filled
      ⟨[num,pos 0],[num,pos 2],.app (.ref (.slot 0)) (.ref (.slot 1))⟩) := by
  rw [RuleTask.advance_iff]
  exact Validity.ContractScopeCases.incoming

example : RuleTask.apply (some (Transforms.ContractScope.stage emptyScope (exampleOf 3)))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ContractScope.stage emptyScope
    ⟨[value 0],[],[value 2],[],.ref 2⟩)) .pending = .reject () := rfl

end

section
open Validity.TupleSyntaxCases (optionArg maximum u32)
open Validity.TupleJoinCases (context first arm values small lower)
open Validity.TupleTimeCases (target setting results eqThree yielded nestedProof)

example (n : Nat) (h : 0 < n) : RuleTask.apply
    (some (Transforms.TupleProgram.pipeline context (first n) optionArg))
    .pending = .advance (.filled [.runtime 0 0,.proof 0]) := by
  rw [RuleTask.advance_iff]
  exact Validity.TupleJoinCases.inside_option n h

example (a b c d : Nat) (yes : a < b) (no : ¬ c < d) :
    RuleTask.apply (some (Transforms.TupleProgram.join context [arm a b b,arm c d c] maximum))
      .pending = .advance (.filled [values b,values c]) := by
  rw [RuleTask.advance_iff]
  exact Validity.TupleJoinCases.max_join a b c d yes no

example (a b : Nat) (h : a < b) (other : Validity.TupleProgram.Arm) :
    RuleTask.apply (some (Transforms.TupleProgram.join context [small a b,other] lower))
      .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.TupleJoinCases.wrong_branch a b h other

example (old : Nat) : RuleTask.apply (some (Transforms.TupleProgram.pipeline
    target (setting old 3) (results u32 (eqThree .proof 0)))) .pending =
      .advance (.filled [.runtime old old,.proof 0]) := by
  rw [RuleTask.advance_iff]
  exact Validity.TupleTimeCases.final_result old

example : RuleTask.apply (some (Transforms.TupleProgram.declare
    {context with classes := fun _ => .mutableLocal} optionArg))
    .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.TupleProgram.declare
    {context with classes := fun _ => .mutableParam} optionArg))
    .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.TupleProgram.declare target
    (results yielded nestedProof))) .pending = .reject (.inr ()) := rfl

end

section
open Validity.FieldCases (rules world changed ring)
open Validity.FieldFreeze (freeze)

example : RuleTask.apply (some (Transforms.FieldRepack.stage rules world [.moved]))
    .pending = .reject (.inl ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.FieldCases.moved

example : RuleTask.apply (some (Transforms.FieldRepack.stage rules world
    ((changed 2 3).map (.whole .plain ·)))) .pending = .reject (.inr [3]) := by
  rw [RuleTask.reject_iff]
  exact Validity.FieldCases.stale_after_init

example (n : Nat) : RuleTask.apply (some (Transforms.FieldRepack.stage rules world
    ((freeze world (ring n)).map (.whole .plain ·)))) .pending =
      .advance (.filled (ring n)) := by
  rw [RuleTask.advance_iff]
  exact Validity.FieldRepack.roundtrip ..

end

section
open Validity.LoanCases (exampleAt triple argument direct plain cross outerResult across pair)
open Validity.LoanGuards (two separate both double wire no_places)
open Validity.LoanFacts (datum)

example : RuleTask.apply (some (Transforms.LoanCore.pipeline
    (exampleAt 0 1) (triple 0 1) (argument none))) .pending =
      .advance (.filled direct) := by
  rw [RuleTask.advance_iff]
  exact Validity.LoanCases.proof.1

example : RuleTask.apply (some (Transforms.LoanTime.stage
    (exampleAt 0 1) (triple 0 1) [(1,datum 9)] (argument (some 7))))
    .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.LoanCases.after_change.1

example : RuleTask.apply (some (Transforms.LoanCore.stage
    (exampleAt 2 1) [] (triple 0 1) (plain 7))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoanCore.stage
    (exampleAt 0 1) [] cross outerResult.core)) .pending =
      .advance (.filled outerResult.values) := by
  rw [RuleTask.advance_iff]
  exact Validity.LoanCases.about_outer.2.1

example : RuleTask.apply (some (Transforms.LoanReplay.stage cross
    (Validity.LoanShape.written outerResult.core))) .pending = .advance (.filled across) := rfl

example : RuleTask.apply (some (Transforms.LoanErase.stage outerResult.core)) .pending =
    .advance (.filled (.one 0 (.node (.one 1 (.one 2 .nil)) .nil))) := by
  rw [RuleTask.advance_iff]
  exact Validity.LoanCases.erasure

example : RuleTask.apply (some (Transforms.LoanSource.stage .read (pair no_places)
    (.place .read 0 (.nested (.term (some 8) .nil) .nil)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoanSource.stage .write (triple 0 1)
    (.place .write 0 (.place .write 1 (.term (some 7) .nil))))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoanCore.stage two [] double (wire [7,8])))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoanCore.stage two [] both (separate 7 8)))
    .pending = .advance (.filled [datum 0,datum 3,.proof 8]) := rfl

example : RuleTask.apply (some (Transforms.LoanCore.stage two [] both (separate 8 7)))
    .pending = .reject () := rfl

end

section
open Validity.SepCases (solve check item range root)
open Validity.SepOrder (across incremental)
open Validity.SepRecords (field)

example : RuleTask.apply (some (Transforms.SepHoles.stage solve
    [(range 0 3, range 3 3)])) .pending = .advance (.filled [3]) := by
  rw [RuleTask.advance_iff]
  exact Validity.SepCases.empty

example : RuleTask.apply (some (Transforms.SepPlan.stage
    [(range 0 3,item 1)])) .pending = .advance (.filled [.outside 1 0 3]) := rfl

example : RuleTask.apply (some (Transforms.SepHoles.stage solve
    [(range 0 3,item 1)])) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.SepHoles.stage solve
    (Validity.SepIndex.swap root .accessor 0 1))) .pending = .reject (.inl ()) := rfl

example : RuleTask.apply (some (Transforms.SepHoles.stage solve
    (Validity.SepIndex.swap root .array 0 1))) .pending = .advance (.filled [1]) := rfl

example : RuleTask.apply (some (Transforms.SepProof.stage check [1,2,3,6,7,11]
    across)) .pending = .advance (.filled ()) := by
  rw [RuleTask.advance_iff]
  exact Validity.SepOrder.supplied

example : RuleTask.apply (some (Transforms.SepProof.stage check [1,2,3,6,7,11]
    incremental)) .pending = .reject (.inr ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.SepOrder.different

example : RuleTask.apply (some (Transforms.SepHoles.stage solve
    (Validity.SepPairs.against (item 2) [item 1,item 2,item 3]))) .pending =
    .reject (.inl ()) := rfl

example : RuleTask.apply (some (Transforms.SepPair.stage
    (field 0 .write,field 1 .write))) .pending = .advance (.filled none) := rfl

example : RuleTask.apply (some (Transforms.SepPair.stage
    (field 1 .write,field 1 .read))) .pending = .reject () := rfl

end

section
open Validity.YieldExamples (a b parent shared scope atName)
open Validity.YieldAliases (pair both made first second inner heldA reads)
open Validity.YieldMixed (ticket taken)
open Validity.YieldPublic (packet fact before after observation)
open Validity.YieldReceipts (returned update)

example : RuleTask.apply (some (Transforms.YieldOrigin.stage .exclusive
    (.direct (.permanent .referent 0)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.YieldOrigin.stage .shared
    (.direct (.permanent .referent 0)))) .pending =
    .advance (.filled (.direct (.permanent .referent 0))) := rfl

example : RuleTask.apply (some (Transforms.YieldOrigin.stage .exclusive
    (.call .exclusive [(.exclusive,.direct (.parameter 0 .write)),(.shared,.direct (.local 1))])))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.YieldReturn.stage parent both
    (pair a b))) .pending = .advance (.filled (made a b)) := by
  rw [RuleTask.advance_iff]
  exact Validity.YieldAliases.split

example : RuleTask.apply (some (Transforms.YieldReturn.stage (inner (scope (.local 0))) both
    (pair first second))) .pending = .reject (.inl (.inr ())) := rfl

example : RuleTask.apply (some (Transforms.YieldReturn.stage heldA reads
    (pair first a))) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.YieldOrder.schedule parent both [.apart,.origin]
    (pair a b))) .pending = .advance (.filled (made a b)) := rfl

example : RuleTask.apply (some (Transforms.YieldReturn.stage taken [some .exclusive,none]
    ticket)) .pending = .reject (.inl (.inl (.inr ()))) := rfl

example : RuleTask.apply (some (Transforms.YieldConsumer.stage (· ≠ 7) ticket
    (.project 0))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.YieldEnd.pipeline update .exclusive
    [5,6,7] (returned 2 [1]))) .pending = .advance (.filled ⟨2,7,[7,1]⟩) := rfl

example : RuleTask.apply (some (Transforms.YieldEnd.pipeline update .shared
    [5] (returned 2 [1]))) .pending = .reject (.inl (.inr ())) := rfl

example : RuleTask.apply (some (Transforms.YieldFacts.stage [packet true,packet false]))
    .pending = .advance (.filled ⟨[packet false],[packet true]⟩) := rfl

example : RuleTask.apply (some (Transforms.YieldLife.enter .exclusive [fact true 1]
    observation (before 7) (List Nat) (returned 7 []))) .pending =
    .advance (.filled (Validity.YieldPass.start .exclusive (returned 7 []),[])) := by
  rw [RuleTask.advance_iff]
  exact Validity.YieldPublic.early.1

end

section
open Validity.RestChecks (addr pairParts unsafe_pair site)
open Validity.RestCases (two update pair nested outer)
open Validity.RestTypes (any)
open Validity.YieldExamples (a b)

example : RuleTask.apply (some (Transforms.RestDefinition.stage
    (site (pairParts 0 0)) (.isFalse unsafe_pair) (Validity.YieldAliases.pair a b)))
    .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.RestRelease.stage (any Nat) (two 7 8)
    ⟨.parent,[],update 11 12⟩)) .pending = .advance (.filled (pair 11 12)) := rfl

example : RuleTask.apply (some (Transforms.RestRelease.stage (any Nat) (two 7 8)
    ⟨.parent,[],[(addr 0,none),(addr 1,some 7)]⟩)) .pending =
    .reject (.inl (.inr ())) := rfl

example : RuleTask.apply (some (Transforms.RestRelease.stage (any Nat) (two 7 8)
    ⟨.component 0,[],update 11 12⟩)) .pending = .reject (.inl (.inl ())) := rfl

example : RuleTask.apply (some (Transforms.RestRelease.stage (any Nat) (two 7 8)
    ⟨.parent,[1],update 11 12⟩)) .pending = .reject (.inl (.inl ())) := rfl

example : RuleTask.apply (some (Transforms.RestTree.stage Nat (outer (nested 1 2))))
    .pending = .advance (.filled [pair 3 2 ++ [(addr 2,0),(addr 3,4)]]) := rfl

example : RuleTask.apply (some (Transforms.RestErase.stage Nat Nat
    [.inl (.start Validity.RestAccess.inner),.inr 27,.inl (.pass Validity.RestAccess.inner)]))
    .pending = .advance (.filled [27]) := rfl

end

section
open Validity.BundleCases (swap localPlace home swapAt plain pair input)
open Validity.BundleGroups (single split mixed)
open Validity.RestChecks (addr)
open Validity.YieldExamples (a)

example : RuleTask.apply (some (Transforms.BundleCases.swap localPlace 3 4
    (swapAt (home 0) (home 1) 3 4))) .pending =
    .advance (.filled [(home 0, Validity.LoanFacts.datum 4),(home 1, Validity.LoanFacts.datum 3)]) := rfl

example : RuleTask.apply (some (Transforms.BundleBorrow.stage plain .exclusive pair
    (input .write .write 0))) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.BundleExit.stage 5 (.block 1)
    [.usePart 0,.endOf (.statement 1),.jump .continueLoop [.block 1]])) .pending =
    .advance (.filled ⟨⟨[.usePart 0,.endOf (.statement 1)],
      some (.jump .continueLoop [.block 1]),[]⟩,.release⟩) := rfl

example : RuleTask.apply (some (Transforms.BundleWhole.stage 5 2 Nat
    ⟨[.returning [5]],.moved⟩)) .pending = .reject () := by
  rw [RuleTask.reject_iff]
  exact (Validity.BundleEdges.deferred 1).1

example : RuleTask.apply (some (Transforms.BundlePattern.stage 5 .exclusive 2 mixed)) .pending =
    .advance (.filled [.alias 5 .exclusive a,.value 7]) := rfl

example : RuleTask.apply (some (Transforms.BundlePattern.stage 5 .exclusive 1 mixed)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.BundleCall.stage split (.block 0)
    [.usePart 0,.endOf (.block 1)])) .pending = .advance (.filled (.live split)) := rfl

example : RuleTask.apply (some (Transforms.BundleCall.stage single (.block 0)
    [.returning [5]])) .pending = .advance (.filled (.passed single)) := rfl

example : RuleTask.apply (some (Transforms.BundleLower.stage single ⟨3,[],none⟩ mixed
    [.usePart 0,.endOf (.statement 3)])) .pending =
    .advance (.filled ⟨[.acquire 5,.own 7,.event (.usePart 0),.event (.endOf (.statement 3)),
      .release 5,.publish 5],[7],.ended [(addr 0,1),(addr 1,0)] [] []⟩) := rfl

example : RuleTask.apply (some (Transforms.BundleAlias.stage
    (fun i => if i = 0 then .literal 0 else .parameter 9)
    (.range ⟨3,[]⟩ (some (.parameter 9)) 0 1))) .pending =
    .advance (.filled ⟨.path 3 [],[.range ⟨0,.literal 0⟩ ⟨1,.parameter 9⟩]⟩) := rfl
end

section
open Validity.AliasCases (use sample scalar arg)
open Validity.SepCases (root solve)
open Validity.YieldExamples (a b)

example : RuleTask.apply (some (Transforms.AliasValue.stage Nat ⟨.owned,false,some 7⟩))
    .pending = .advance (.filled ⟨7,none⟩) := rfl

example : RuleTask.apply (some (Transforms.AliasType.stage
    ⟨.argument,none,.join (.atom 1) (.reference .shared (.atom 2))⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AliasPosition.stage .shared a .collection)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.AliasGuard.stage solve [⟨a,.write⟩]
    (.current .logical ⟨a,.read⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AliasGuard.stage solve [⟨a,.write⟩]
    (.pointer a))) .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.AliasFields.read 42 7
    (.through b.path (.look .argument)))) .pending =
    .advance (.filled ⟨(some 42,some 7),some 7⟩) := rfl

example : RuleTask.apply (some (Transforms.AliasExecute.stage (scalar Nat .exclusive)
    (sample 7 [use (.value false),use (.assign 42)]))) .pending =
    .advance (.filled (Validity.AliasNormal.output (scalar Nat .exclusive) (arg root 7)
      [use (.value false),use (.assign 42)] [] ⟨some 42,[some 7,none]⟩ 42)) := by
  rw [RuleTask.advance_iff]
  exact Validity.AliasCases.swap 7 42

example : RuleTask.apply (some (Transforms.AliasExecute.stage (scalar Nat .shared)
    (sample 7 [use (.value false)]))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AliasBinder.pipeline (.tuple [1,2])
    [.during 3,.scope,.duringMut 3])) .pending =
    .advance (.filled ⟨[.period 3,.own 1],[(.period 3,1),(.own 1,2)]⟩) := rfl

example : RuleTask.apply (some (Transforms.AliasBinder.pipeline (.tuple [1,2])
    [.during 3,.duringMut 3])) .pending = .reject (.inr ()) := rfl
end

section
open Validity.PeriodExitCases (policy pairBlock result gone)
open Validity.PeriodCases (context input both)
open Validity.YieldExamples (a)

example : RuleTask.apply (some (Transforms.PeriodAs.stage
    [.group .paren [.word 3,.asMark,.word 4],.asMark,.word 5])) .pending =
    .advance (.filled ⟨[.group .paren [.word 3,.asMark,.word 4]],some [.word 5]⟩) := rfl

example : RuleTask.apply (some (Transforms.PeriodChoice.stage both .exclusive .mutable))
    .pending = .advance (.filled .scopeMut) := rfl

example : RuleTask.apply (some (Transforms.PeriodChoice.stage both .shared .mutable))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PeriodOnly.stage
    [.written .value (.protocol (.stop 4))])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PeriodRun.stage context
    ⟨3,0,[⟨[],.current .logical ⟨a,.read⟩⟩]⟩ (input a .plain))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PeriodVersions.stage .exclusive ⟨2,3,4⟩))
    .pending = .advance (.filled ⟨3,8,9⟩) := rfl

example : RuleTask.apply (some (Transforms.PeriodTake.stage ⟨none,some 8⟩ (some 17)))
    .pending = .advance (.filled (.localBefore 8)) := rfl

example : RuleTask.apply (some (Transforms.PeriodTake.stage ⟨some 1,some 8⟩ (some 17)))
    .pending = .advance (.filled (.slotAfter 17)) := rfl

example : RuleTask.apply (some (Transforms.PeriodCleanup.stage policy pairBlock))
    .pending = .advance (.filled result) := rfl

example : RuleTask.apply (some (Transforms.PeriodFlow.every policy
    [⟨2,pairBlock,[.endOf (.block 2)]⟩,⟨2,gone,[.jump .propagate [.block 2]]⟩]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PeriodStack.stage policy
    [.scope 1 pairBlock,.localVar 2,.alias 3])) .pending =
    .advance (.filled [.release 3,.drop 2,.endScope 1 result]) := rfl
end

section
open Validity.AuxCases (held write waitUse)
open Validity.AuxBody (one two inside post usePath)
open Validity.PeriodExitCases (policy result)

example : RuleTask.apply (some (Transforms.AuxRights.stage [held] [waitUse]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AuxRights.stage [write] [waitUse]))
    .pending = .advance (.filled [waitUse]) := rfl

example : RuleTask.apply (some (Transforms.AuxRights.stage [one,two] [.inside 1 .transfer]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AuxExit.stage post [one,two]))
    .pending = .advance (.filled [two,one]) := rfl

example : RuleTask.apply (some (Transforms.AuxExit.stage
    {post with body := fun i => if i = 0 then some 2 else none} [one,two]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AuxFlow.stage policy [one,two] usePath))
    .pending = .advance (.filled ⟨⟨⟨[.usePart 0],some (.returning []),[.usePart 1]⟩,
      some result⟩,[inside],[two,one]⟩) := rfl

example : RuleTask.apply (some (Transforms.AuxFlow.stage policy [one,two]
    {usePath with dropUses := [waitUse]})) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.AuxPins.core policy [one,two] ([],[])))
    .pending = .reject () := rfl
end

section
open Validity.AuxProjectionCases (unresolved)

example : RuleTask.apply (some (Transforms.AuxNormalize.stage
    ⟨[3,2,3,4,1],[[],[1,1],[2],[1,1]]⟩)) .pending =
    .advance (.filled ⟨[3,4],[[1,1],[2]]⟩) := rfl

example : RuleTask.apply (some (Transforms.AuxAbstract.stage unresolved))
    .pending = .advance (.filled (.projection 19 .shared)) := rfl

example : RuleTask.apply (some (Transforms.AuxAbstract.constraint unresolved [[1]]))
    .pending = .reject () := rfl
end

section
open Validity.EntryCases (env own start stop ctx)
open Validity.EntryControl (x active hist)

example : RuleTask.apply (some (Transforms.EntryValue.stage 5 false ⟨some ⟨5,1⟩,.copy⟩))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryValue.stage 5 false ⟨some ⟨5,1⟩,.move⟩))
    .pending = .advance (.filled none) := rfl

example : RuleTask.apply (some (Transforms.EntryMethod.stage (.beginPeriod 8)))
    .pending = .advance (.filled .ordinary) := rfl

example : RuleTask.apply (some (Transforms.EntryMethod.stage .tupleEnter))
    .pending = .advance (.filled .tupleEnter) := rfl

example : RuleTask.apply (some (Transforms.EntryRecord.stage env 9 none (.enter ctx start)))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryClose.stage env own {stop with key := ⟨5,1⟩}))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryTrace.stage env own.self .fresh
    [.enter ctx start,.leave stop,.release])) .pending = .advance (.filled .released) := rfl

example : RuleTask.apply (some (Transforms.EntryTrace.stage env own.self .fresh
    [.enter ctx start,.release])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryMerge.stage [active] [(.jump,[]),(.jump,[])]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryMerge.stage [active] [(.continueLoop,[active])]))
    .pending = .advance (.filled [active]) := rfl

example : RuleTask.apply (some (Transforms.EntryPaths.returning env Validity.YieldColumns.empty
    [hist x []])) .pending = .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.EntryPaths.returning env Validity.YieldColumns.empty
    [hist x [.release]])) .pending = .advance (.filled []) := rfl
end

section
open Validity.ScopeTupleCases (table context pair)
open Validity.ScopeTupleWitness (stock)
open Validity.PeriodSchedule (forward plan)

example : RuleTask.apply (some (Transforms.ScopeTupleDerive.builtin table [.leaf 4,.leaf 4]
    (.bound .exclusive))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleDerive.builtin table [.leaf 4,.leaf 4]
    (.user .shared))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleDispatch.stage context stock false
    (.expanded,pair))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleDispatch.stage context stock true
    (.builtin .tupleEnter .tupleExit none (some 3),pair))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleMode.stage ⟨forward,forward⟩
    [.scope,.scopeMut] .builtin)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleMode.stage ⟨forward,forward⟩
    [.scope,.scopeMut] .direct)) .pending =
    .advance (.filled (plan ⟨forward,forward⟩ [.scope,.scopeMut])) := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleDebit.stage stock
    [⟨some ⟨42,1⟩,.move⟩,⟨some ⟨42,1⟩,.move⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleExpand.stage context [])) .pending =
    .advance (.filled ⟨[],[]⟩) := rfl
end

section
open Validity.ScopeTupleLaw (Env)
-- spec: perm.fungible.builtin perm.fungible.held
private def lawEnv : Env := ⟨fun _ => false,fun n => n == 7⟩

example : RuleTask.apply (some (Transforms.ScopeTupleSame.declaration
    [⟨true,.logic,[.sharedSelf,.sharedSelf],true⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleSame.stage lawEnv (.atom (.parameter 7))
    ⟨.logic,[.shared 0,.shared 1]⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleShares.stage Nat (⟨3,1⟩,⟨3,1⟩))) .pending =
    .advance (.filled (.alternative 1 1)) := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleShares.stage Nat (⟨3,1⟩,⟨4,1⟩))) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.ScopeTupleJoined.stage (.distinctStakes 0 1)
    (.equality 0 0))) .pending = .reject () := rfl
end

section
open Validity.StakeStore (initial issue delete)
open Validity.ScopeTupleExclusive (quota)
open Validity.StakeEmpty (nullary)

example : RuleTask.apply (some (Transforms.StakeDeclaration.stage (nullary True) none))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StakeAsset.stage ⟨fun _ => true,fun _ => true⟩
    (.pass 1 ⟨2,0⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StakeProof.stage (.valid (.frozen 7))
    (.valid (.frozen 42)))) .pending = .reject () := rfl

example :
    letI := quota 1
    let s := issue initial (1 : Nat)
    RuleTask.apply (some (Transforms.StakeCheck.planStage s
      (.join ⟨0,0⟩ ⟨0,0⟩))) .pending = .reject () := rfl

example :
    letI := quota 1
    let s := issue initial (1 : Nat)
    RuleTask.apply (some (Transforms.StakeCheck.stage s (fun _ => none)
      (.oneOrTwo ⟨0,0⟩ ⟨0,0⟩))) .pending = .advance (.filled ⟨s,.alternatives 1 1⟩) := rfl

example :
    letI := quota 1
    let s := issue initial (1 : Nat)
    RuleTask.apply (some (Transforms.StakeTrace.stage s
      [.discard ⟨0,0⟩,.invoke .ordinary (fun _ => none) (.validate ⟨0,0⟩)]))
      .pending = .reject () := rfl

example :
    letI := quota 1
    let s := issue initial (1 : Nat)
    let t := delete s 0 0
    let report : Validity.StakeCheck.Evidence Nat := fun
      | .valid 1 => some ⟨Nat.le_refl 1⟩
      | _ => none
    RuleTask.apply (some (Transforms.StakeTrace.stage s
      [.discard ⟨0,0⟩,.invoke .erased report (.create 1)]))
      .pending = .advance (.filled [⟨t,none⟩,⟨issue t 1,some (.created 1 1)⟩]) := rfl
end

section
open Validity.CharterSurface (expected)
open Validity.CharterLaws (Ops)
open Validity.CharterReader (Argument)

-- The spare asset is 1. Keep borrowing the original share at 0.
example :
    let held : Argument := ⟨2,0,7⟩
    RuleTask.apply (some (Transforms.CharterReader.stage ⟨2,none,held⟩))
      .pending = .advance (.filled held) := rfl

example :
    let held : Argument := ⟨2,0,7⟩
    RuleTask.apply (some (Transforms.CharterReader.stage ⟨2,some (0,7),held⟩))
      .pending = .advance (.filled held) := rfl

example :
    let held : Argument := ⟨2,0,7⟩
    RuleTask.apply (some (Transforms.CharterReader.stage ⟨2,some (1,7),held⟩))
      .pending = .reject () := rfl

example :
    let held : Argument := ⟨2,0,7⟩
    RuleTask.apply (some (Transforms.CharterReader.stage ⟨2,some (0,8),held⟩))
      .pending = .reject () := rfl

example :
    let surface : Validity.CharterSurface.Surface := ⟨true,fun
      | .law .validPart => some ⟨true,[.self,.self],.valid (.arg 0)⟩
      | k => some (expected k)⟩
    RuleTask.apply (some (Transforms.CharterSurface.stage surface))
      .pending = .reject () := rfl

example :
    let o : Ops Unit := ⟨fun x _ => x,fun _ => True,()⟩
    RuleTask.apply (some (Transforms.CharterAdmission.decision o
      ⟨true,fun k => some (expected k)⟩ (fun _ => none)))
      .pending = .reject () := rfl

example :
    let o : Ops Unit := ⟨fun x _ => x,fun _ => (0 : Nat) = 0,()⟩
    let laws := (Validity.CharterLaws.agreement o).mpr Validity.LawUses.piece
    RuleTask.apply (some (Transforms.CharterAdmission.decision o
      ⟨true,fun k => some (expected k)⟩ (fun l => some ⟨laws l⟩)))
      .pending = .advance (.filled (Validity.CharterInstall.encode o laws)) := rfl
end

section
open Validity.DetermineCases (simple noHoles cell readOne lookup single)
open Validity.DetermineReader (project)
open Validity.DetermineTypes (double twice drain)

example :
    RuleTask.apply (some (Transforms.DetermineSignature.stage noHoles
        (readOne none (some 4)))) .pending =
      .advance (.filled ⟨[cell (.logical 0,4)],[]⟩) := rfl

example :
    RuleTask.apply (some (Transforms.DetermineSignature.stage noHoles
        (readOne (some 1) (some 2)))) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.DetermineSignature.stage noHoles
        (double none (some 0)))) .pending = .advance (.filled (twice 0)) := rfl

example :
    RuleTask.apply (some (Transforms.DetermineSignature.stage noHoles
        (drain none))) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.DeterminePlan.stage noHoles lookup
        ⟨readOne none none,some (.fixed 2),single,[]⟩)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.DetermineAgreement.stage noHoles
        (project ⟨2,none,⟨2,0,7⟩⟩) (.logical 0))) .pending = .advance (.filled 0) := rfl

example :
    RuleTask.apply (some (Transforms.DetermineAgreement.stage noHoles
        (project ⟨2,some (1,7),⟨2,0,7⟩⟩) (.logical 0))) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.DetermineSubstitute.stage noHoles
        (readOne none (some 4)) (.hidden (.operator 3) (.generic (.logical 0))))) .pending =
      .advance (.filled (.hidden (.operator 3) (.generic (.logical 0,4)))) := rfl

open Validity.ContractScopeCases (ticket validState emptyScope owned validAt)

example :
    RuleTask.apply (some (Transforms.DetermineScope.stage emptyScope noHoles
      ⟨⟨[],[ticket 1],[],[validState 2 1],.rigid 1⟩,
        simple [] [.omitted (.fixed 6)] [.ref (.slot 0)]⟩)) .pending =
      .advance (.filled ⟨⟨[owned],[validAt 0],.rigid 1⟩,⟨[.fixed 6],[.ref (.slot 0)]⟩⟩) := rfl

end

section
open Validity.CharterExamples (wrap eligible)
open Validity.CharterPaths (held)
open Validity.CharterCapture (localProof)

example :
    RuleTask.apply (some (Transforms.CharterRecord.stage eligible (wrap 1 5 42))) .pending =
      .advance (.filled (wrap 1 5 42)) := rfl

example :
    RuleTask.apply (some (Transforms.CharterRecord.stage eligible
      { wrap 1 5 42 with owned := ⟨1,6,0⟩ })) .pending = .reject () := rfl

example :
    let x := wrap 1 5 42
    RuleTask.apply (some (Transforms.CharterAccess.stage eligible
      ⟨.erased,x.declared,.shared,.shared,x⟩)) .pending =
        .advance (.filled (some x)) := rfl

example :
    RuleTask.apply (some (Transforms.CharterCount.stage
      ⟨wrap 1 5 42,some 41,42⟩)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.CharterCount.branch (.flag false))) .pending =
        .advance (.filled false) := rfl

example :
    RuleTask.apply (some (Transforms.CharterPaths.stage held
      ⟨[.give],.back⟩)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.CharterPaths.branches held
      [⟨[.give],.terminal⟩,⟨[.borrow],.later⟩])) .pending =
        .advance (.filled [none,held]) := rfl

example :
    RuleTask.apply (some (Transforms.CharterCapture.stage [] (some 0)
      [localProof 0,⟨[],.implicitProof⟩])) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.CharterResults.stage [(.fact 0,none)] 0
      .implicitProof)) .pending = .advance (.filled 0) := rfl

example :
    RuleTask.apply (some (Transforms.CharterConfirm.stage [] 42
      (.named [(2,.value),(1,.written 42)]))) .pending = .advance (.filled 42) := rfl

end

section
open Validity.SealCases (owner user child ticket mixed sealed_mixed)
open Validity.SealLayout (Schema)
open Validity.SealOrigin (FunctionSite)

example :
    RuleTask.apply (some (Transforms.SealDefault.stage
      ⟨⟨owner,0,true⟩,⟨child,7,false⟩,.method,12,none⟩)) .pending =
        .advance (.filled 12) := rfl

example :
    RuleTask.apply (some (Transforms.SealLayout.stage ⟨.legacyPerm,mixed⟩)) .pending =
      .reject () := rfl

example :
    RuleTask.apply (some (Transforms.SealLayout.stage ⟨.ordinary,ticket⟩)) .pending =
      .advance (.filled ticket) := rfl

example :
    RuleTask.apply (some (Transforms.SealBoundary.source ticket
      ⟨⟨user,5,false⟩,.build⟩)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.SealBoundary.core mixed
      ⟨user,.move 0⟩)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.SealBoundary.pipeline ticket
      ⟨⟨owner,0,true⟩,.destruct⟩)) .pending = .advance (.filled .destruct) := rfl

example :
    RuleTask.apply (some (Transforms.SealField.stage .everywhere sealed_mixed
      ⟨⟨user,7,false⟩,0,.read,true⟩)) .pending = .advance (.filled (.read 0)) := rfl

example :
    RuleTask.apply (some (Transforms.SealValue.stage mixed
      ⟨[1],[2,3]⟩)) .pending = .advance (.filled ⟨[1],[3],false⟩) := rfl

example :
    let issue : FunctionSite := ⟨owner,2⟩
    let caller : FunctionSite := ⟨user,3⟩
    RuleTask.apply (some (Transforms.SealOrigin.stage ticket issue
      [⟨issue,caller,.result⟩])) .pending = .advance (.filled caller) := rfl

end

section
open Validity.RootCases (launch owner)
open Validity.RootKind (schema)
open Validity.RootDuplicate (Store)
open Validity.ScopeTupleExclusive (quota)

example :
    RuleTask.apply (some (Transforms.RootKind.stage .threads)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.RootPower.stage ⟨.obtain,[.heap],[.start]⟩))
      .pending = .advance (.filled .obtain) := rfl

example :
    RuleTask.apply (some (Transforms.RootGrant.declaration owner (.root .spawn [])))
      .pending = .advance (.filled ⟨.spawn,schema owner,true,false⟩) := rfl

example :
    RuleTask.apply (some (Transforms.RootGrant.stage owner [.abort] launch))
      .pending = .advance (.filled [.root .abort]) := rfl

example :
    RuleTask.apply (some (Transforms.RootPlace.stage ⟨some (.heap,.localPlace 2),
      .localPlace 2,.move (.member (.localPlace 1) 0)⟩)) .pending =
      .advance (.filled ⟨some (.heap,.member (.localPlace 1) 0),none⟩) := rfl

example :
    RuleTask.apply (some (Transforms.RootGive.stage
      ⟨none,⟨[.shared .globals],.group .absent (.own .globals),[]⟩⟩))
      .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.RootDuplicate.stage
      ⟨[.root .heap],0,.duplicateMut⟩))
      .pending = .advance (.filled ⟨[.root .heap,.root .heap],1,.heap⟩) := rfl

example :
    RuleTask.apply (some (Transforms.RootDuplicate.stage
      ⟨[.localRight (.current 2)],0,.duplicateMut⟩)) .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.RootLaunch.stage Store
      ⟨[.root .heap],[.spawn],none⟩))
      .pending = .advance (.filled (.failed [.root .heap])) := rfl

example :
    RuleTask.apply (some (Transforms.RootWait.stage ⟨.acquire true,[]⟩))
      .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.RootWait.stage ⟨.lockIn false,[.deadlock]⟩))
      .pending = .reject () := rfl

example :
    letI := quota 1
    let s : RootFrame.Context Nat := ⟨StakeStore.initial,[]⟩
    let q : RootFrame.Pair Nat := ⟨.validate ⟨0,0⟩,0,.duplicateMut⟩
    RuleTask.apply (some (Transforms.RootFrame.left s (fun _ => none) q))
      .pending = .reject () ∧
    RuleTask.apply (some (Transforms.RootFrame.right s (fun _ => none) q))
      .pending = .reject () := ⟨rfl,rfl⟩

end

section
open Validity.GrantCases (env first p q again right packed)
open Validity.GrantView (position source support live)

example :
    RuleTask.apply (some (Transforms.GrantSource.stage env.classes (.root (.resolved .heap))))
      .pending = .advance (.filled (.root .heap)) := rfl

example :
    RuleTask.apply (some (Transforms.GrantLibrary.stage env.classes (.use (.root (.resolved .heap)))))
      .pending = .reject () := rfl

example :
    RuleTask.apply (some (Transforms.GrantLibrary.stage env.classes source))
      .pending = .advance (.filled [0]) := rfl

example :
    RuleTask.apply (some (Transforms.GrantRecord.stage env right))
      .pending = .advance (.filled right) := rfl

example :
    RuleTask.apply (some (Transforms.GrantRecord.stage env packed))
      .pending = .reject () := rfl

example :
    let c : GrantShare.Context Unit := ⟨3,env.classes,again,[p]⟩
    RuleTask.apply (some (Transforms.GrantShare.stage c q)) .pending = .reject () := rfl

example :
    let s := support (StakeStore.issue StakeStore.initial .live) [position 0]
    RuleTask.apply (some (Transforms.GrantFamily.stage s (position 0)))
      .pending = .advance (.filled (live 0)) := rfl

example :
    let s := support (StakeStore.issue StakeStore.initial .live) [position 0]
    RuleTask.apply (some (Transforms.GrantBundle.stage s ⟨source,[position 0]⟩))
      .pending = .advance (.filled [live 0]) := rfl

example :
    let pool := StakeStore.issue (StakeStore.issue StakeStore.initial GrantLife.Phase.live) .live
    let s := support pool [position 0,position 1]
    let a : GrantBundle.Request := ⟨source,[position 0]⟩
    let b : GrantBundle.Request := ⟨source,[position 1]⟩
    let out : GrantOrder.Result GrantView.Family := ⟨[live 0],[live 1],support pool []⟩
    RuleTask.apply (some (Transforms.GrantOrder.left s (a,b)))
      .pending = .advance (.filled out) ∧
    RuleTask.apply (some (Transforms.GrantOrder.right s (a,b)))
      .pending = .advance (.filled out) ∧
    RuleTask.apply (some (Transforms.GrantOrder.left s (a,a))) .pending = .reject () ∧
    RuleTask.apply (some (Transforms.GrantOrder.right s (a,a))) .pending = .reject () :=
  ⟨rfl,rfl,rfl,rfl⟩

end

section
open Validity.ElideCases (noneTrusted val split join halves rearrange forward add actual)

example : RuleTask.apply (some (Transforms.ElideClass.stage ⟨2,true,false,[.proof,.unit]⟩))
    .pending = .advance (.filled (.marked 2)) := rfl

example : RuleTask.apply (some (Transforms.ElideClass.stage ⟨2,true,false,[.runtime 8]⟩))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideSlots.stage (add 1)))
    .pending = .advance (.filled (actual 1)) := rfl

example : RuleTask.apply (some (Transforms.ElideSlots.stage
    ⟨[],[⟨0,.mutable,.marked 1⟩],[],[val 2 (.runtime 3)]⟩))
    .pending = .advance (.filled ⟨[],[val 2 (.runtime 3)]⟩) := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted (forward false)))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted (forward true)))
    .pending = .advance (.filled (forward true)) := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted
    [⟨1,true,split,.code [.call .direct 2]⟩,⟨2,true,join,.code [.call .direct 1]⟩]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted
    [⟨1,true,split,.code [.call (.member false) 2]⟩,⟨2,true,join,.code []⟩]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted
    [⟨1,true,split,.trusted⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage ⟨fun n => n == 1,fun _ => false⟩
    [⟨1,true,split,.trusted⟩])) .pending =
    .advance (.filled [⟨1,true,split,.trusted⟩]) := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted
    [⟨1,true,split,.code [.drop (.supplied CoreDrop.empty),.drop (.written CoreDrop.empty)]⟩]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideGraph.stage noneTrusted
    [⟨1,true,split,.code [.drop (.dictionary 0 CoreDrop.empty)]⟩]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ElideCode.stage halves
    [.effect 0,.invoke 1 1 split,.instruction 3])) .pending =
    .advance (.filled [.effect 0,.instruction 3]) := rfl

example : RuleTask.apply (some (Transforms.ElidePipeline.stage noneTrusted ⟨halves,rearrange⟩))
    .pending = .advance (.filled [.data 4 .result (val 2 (.runtime 32))]) := rfl

example : RuleTask.apply (some (Transforms.ElidePipeline.endStage noneTrusted Unit 0
    ⟨halves,rearrange⟩ ⟨fun _ => some (.whole .linear ()),[]⟩)) .pending =
    .reject (.inl ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.ElidePipeline.outstanding noneTrusted Unit 0 ⟨halves,rearrange⟩
    ⟨fun _ => some (.whole .linear ()),[]⟩ (v := ()) rfl

example : RuleTask.apply (some (Transforms.ElidePipeline.endStage noneTrusted Unit 0
    ⟨halves,rearrange⟩ ⟨fun _ => some .moved,[⟨0,[7]⟩]⟩)) .pending =
    .reject (.inl ()) := by
  rw [RuleTask.reject_iff]
  exact Validity.ElidePipeline.held noneTrusted Unit ⟨halves,rearrange⟩
    ⟨fun _ => some .moved,[⟨0,[7]⟩]⟩ ⟨0,[7]⟩ (.head _)
end

section
open Validity.EnumExamples (runtime singleEnum)

example : RuleTask.apply (some (Transforms.EnumMarker.stage (runtime false [])))
    .pending = .advance (.filled (.marked 1)) := rfl

example : RuleTask.apply (some (Transforms.EnumLayout.stage singleEnum))
    .pending = .advance (.filled (.erased EmptyLayout.empty 0)) := rfl

example : RuleTask.apply (some (Transforms.EnumLayout.stage (runtime true [[]])))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EnumMarker.stage (runtime false [[],[]])))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EnumMarker.stage (runtime false [[.runtime 32]])))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EnumLayout.stage ⟨3,false,.variants false [[]]⟩))
    .pending = .advance (.filled (.ordinary 3)) := rfl
end

section
open Validity.EntryExamples (decode unary mainAbort direct)
open Validity.RootCases (owner launch)

example : RuleTask.apply (some (Transforms.EntryIssue.stage owner launch
    (.defined false (decode .take)))) .pending =
    .advance (.filled [.root .abort]) := rfl

example : RuleTask.apply (some (Transforms.EntryIssue.stage owner launch
    (.defined true (decode .shared)))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryIssue.stage owner launch
    (.other ⟨none,[.root .take .abort]⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryRoute.route
    (direct (Validity.PermissionPlanCases.ctx [])) mainAbort .checked))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryRoute.stage
    (.main [4] ⟨none,[]⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntryRequirements.stage
    ⟨some 1,[.suspend .mutable,.current .shared 1,.root .take .heap]⟩))
    .pending = .advance (.filled [.heap]) := rfl

example : RuleTask.apply (some (Transforms.EntrySignature.stage
    {unary with gives := [.proposition 8]})) .pending =
    .advance (.filled ⟨[],[8]⟩) := rfl

example : RuleTask.apply (some (Transforms.EntrySignature.stage
    {unary with extras := [0]})) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.EntrySignature.stage
    {unary with inputs := [⟨.shared,.data 32⟩]})) .pending = .reject () := rfl
end

section
open Validity.StmtExamples (calls value)
open Validity.StmtGate (Written)

example : RuleTask.apply (some (Transforms.StmtGate.stage (.param 9) .runningSemi))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StmtGate.stage .permission .runningSemi))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StmtGate.stage .other .ignore))
    .pending = .advance (.filled .semi) := rfl

example : RuleTask.apply (some (Transforms.StmtGate.stage
    (.tuple [⟨.take,.proof,.rigid 0⟩,⟨.take,.proof,.rigid 1⟩]) .runningSemi))
    .pending = .advance (.filled .semi) := rfl

example : RuleTask.apply (some (Transforms.StmtGate.stage
    (.tuple [⟨.take,.proof,.rigid 0⟩,⟨.take,.logical,.rigid 1⟩]) .runningSemi))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StmtCheck.stage calls .bare ⟨.other,[value 0]⟩))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StmtBinding.stage false .named 8))
    .pending = .advance (.filled ⟨none,some 8⟩) := rfl

example : RuleTask.apply (some (Transforms.StmtBlock.stage
    [.enter,.gives [4],.leave [],.use [4]] [[]])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.StmtBlock.stage
    [.enter,.gives [4],.leave [4],.use [4]] [[]])) .pending = .advance (.filled [[4]]) := rfl

example : RuleTask.apply (some (Transforms.StmtFinish.block calls .bare .next
    ⟨.never,[⟨.exits 1,0⟩,⟨.exits 2,0⟩]⟩)) .pending = .reject (.inr ()) := rfl
end

section
open Validity.JoinFactExamples (anyScope bound either outside copied place)
open Validity.JoinFactWhile (falseEdge negated)

example : RuleTask.apply (some (Transforms.JoinFactLoop.stage anyScope
    [⟨.back,[]⟩,⟨.aborted,[]⟩,⟨.returned,[]⟩])) .pending = .advance (.filled none) := rfl

example : RuleTask.apply (some (Transforms.JoinFactWhile.stage anyScope bound
    [⟨.back,[]⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.JoinFactWhile.stage outside bound copied))
    .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.JoinFactWhile.stage anyScope (negated either)
    [falseEdge either [.write (place 3)],⟨.broken,[.learn .pattern (negated either)]⟩]))
    .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.JoinFactWhile.stage anyScope (negated either)
    [falseEdge either [],⟨.broken,[]⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.JoinFactWhile.stage anyScope (negated either)
    [falseEdge either [.write (place 1)]])) .pending = .reject () := rfl
end

section
open Validity.LoopExitCases (a b ab side pair disj)
open Validity.LoopExitEarlier (template entry leave again)
open Validity.LoopExitIterations (stale reset)
open Validity.LoopExitGuard (tree)
open Validity.JoinFactExamples (anyScope place)
open Validity.JoinFactWhile (falseEdge)

example : RuleTask.apply (some (Transforms.LoopExitGoal.stage [(false,ab)] side))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoopExitGoal.stage [(false,disj)] pair))
    .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.LoopExitUse.stage anyScope disj
    ⟨[falseEdge (tree disj) []],[place 2],pair⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoopExitUse.stage anyScope disj
    ⟨[falseEdge (tree disj) []],[place 3],pair⟩)) .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.LoopExitGives.stage side
    [⟨⟨.broken,[]⟩,[(true,a)]⟩])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoopExitCarry.stage template (entry template)
    [again,leave])) .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.LoopExitCarry.stage template (entry template)
    [again,leave,stale [1]])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.LoopExitCarry.stage template (entry template)
    [reset [1] [3],leave])) .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.LoopExitBindings.stage
    (Validity.LoopExitBindings.proofGate template)
    ⟨entry template,[⟨.returned,entry template,fun _ => true⟩],[()]⟩))
    .pending = .advance (.filled [()]) := rfl
end

section
open Validity.KeptDeedExamples (share chain context pass source start after kept plain)

example : RuleTask.apply (some (Transforms.KeptDeedCheck.stage share
    ⟨start,.present source,fun _ => context [(0,2)]⟩))
    .pending = .advance (.filled ⟨none,⟨17,2,[.rigid 8,.rigid 9]⟩⟩) := rfl

example : RuleTask.apply (some (Transforms.KeptDeedCheck.stage share
    ⟨start,.present source,fun _ => context []⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.KeptDeedCheck.stage chain (plain after .omitted)))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.KeptDeedLoop.stage (fun _ => chain)
    (pass (.present (kept 22 after))))) .pending = .advance (.filled [1]) := rfl

example : RuleTask.apply (some (Transforms.KeptDeedLoop.stage (fun _ => chain)
    (pass (.present (kept 21 start))))) .pending = .reject () := rfl
end

section
open Validity.KeptDeedExamples (start share source)
open Validity.KeptDeedWritten (a b two)
open Validity.TransportCases (proof)

example (val : Validity.VersionRead.Statement → Nat) (same : val a = val b) :
    RuleTask.apply (some (Transforms.KeptDeedTransport.stage val share start
      [proof val 0 a b same] (.present source))) .pending =
        .advance (.filled ⟨none,⟨17,2,[.rigid 8,.rigid 9]⟩⟩) := rfl

example (val : Validity.VersionRead.Statement → Nat) (same : val a = val b) :
    RuleTask.apply (some (Transforms.KeptDeedTransport.stage val two start
      [proof val 0 a b same] (.present source))) .pending = .reject () := rfl

example (val : Validity.VersionRead.Statement → Nat) :
    RuleTask.apply (some (Transforms.KeptDeedTransport.stage val share start []
      (.present source))) .pending = .reject () := rfl
end

section
open Validity.KeptProofCases (next stay stale written reset set)
open Validity.LoopExitLocals (reflexive)
open Validity.LoopExitEarlier (zero template num flag)
open Validity.KeptProofArms (overwritten)

example : RuleTask.apply (some (Transforms.KeptProofProgram.stage zero
    ⟨written reflexive,[next reflexive,stay],[]⟩)) .pending =
      .advance (.filled (some reflexive)) := rfl

example : RuleTask.apply (some (Transforms.KeptProofProgram.stage zero
    ⟨written reflexive,[next reflexive,stale],[]⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.KeptProofProgram.stage zero
    ⟨written reflexive,[stale],[reset reflexive [1]]⟩)) .pending =
      .advance (.filled (some reflexive)) := rfl

example : RuleTask.apply (some (Transforms.KeptProofJoin.stage template ⟨zero,zero⟩
    ⟨[],num,.right .whole⟩ [overwritten,overwritten])) .pending =
      .advance (.filled (some num)) := rfl

example : RuleTask.apply (some (Transforms.KeptProofJoin.stage template ⟨zero,zero⟩
    ⟨[],flag,.left .whole⟩ [overwritten,overwritten])) .pending = .reject () := rfl
end

section
open Validity.CarryCases (family good header layout stale schedule chainLoop)
open Validity.CarryPermission (template)
open Validity.KeptDeedExamples (chain after start)

example : RuleTask.apply (some (Transforms.CarryLayout.stage family header good))
    .pending = .advance (.filled layout) := rfl

example : RuleTask.apply (some (Transforms.CarryLayout.stage family header stale))
    .pending = .reject .notReestablished := rfl

example : RuleTask.apply (some (Transforms.CarrySchedule.stage family header good schedule))
    .pending = .advance (.filled layout) := rfl

example : RuleTask.apply (some (Transforms.CarryLayout.stage (template chain) header (chainLoop after)))
    .pending = .advance (.filled [⟨(),
      Validity.VersionRead.read (Validity.CarryParameter.version header) (template chain ()),
      21,[some 22]⟩]) := rfl

example : RuleTask.apply (some (Transforms.CarryLayout.stage (template chain) header (chainLoop start)))
    .pending = .reject .notReestablished := rfl
end

section
open Validity.WrittenLoopCases (returning breaking small plain skip)
open Validity.CarryCases (family good)

example : RuleTask.apply (some (Transforms.WrittenStatus.stage
    ⟨breaking,small,.entered,.body⟩)) .pending = .advance (.filled .known) := rfl

example : RuleTask.apply (some (Transforms.WrittenStatus.stage
    ⟨breaking,small,.entered,.after⟩)) .pending = .advance (.filled .lost) := rfl

example : RuleTask.apply (some (Transforms.WrittenStatus.stage
    ⟨plain skip,small,.entered,.after⟩)) .pending = .advance (.filled .unreachable) := rfl

example : RuleTask.apply (some (Transforms.WrittenCarry.stage family
    (⟨returning,small,.entered,.top⟩,good))) .pending = .advance (.filled (.known,[0,1])) := rfl

example : RuleTask.apply (some (Transforms.WrittenCarry.stage family
    (⟨returning,small,.entered,.top⟩,{good with entry := Validity.CarryCases.here [] [1] 10})))
    .pending = .reject .entryMismatch := rfl
end

section
open Validity.ArrivalExamples (tracked free ticket two noValue)
open Validity.MatchCases (nested catchAll)

example : RuleTask.apply (some (Transforms.ArrivalPlan.stage free two))
    .pending = .advance (.filled noValue) := rfl

example : RuleTask.apply (some (Transforms.ArrivalPlan.stage tracked two))
    .pending = .advance (.filled ⟨some .moved,[.skip,.own]⟩) := rfl

example : RuleTask.apply (some (Transforms.ArrivalPlan.stage ticket two))
    .pending = .reject .linear := rfl

example : RuleTask.apply (some (Transforms.ArrivalStack.stage false [⟨true,true⟩,⟨false,false⟩]))
    .pending = .advance (.filled false) := rfl

example : RuleTask.apply (some (Transforms.ArrivalAccess.stage false [.initialize,.read]))
    .pending = .advance (.filled true) := rfl

example : RuleTask.apply (some (Transforms.MatchPlan.stage .keepWildcard .nonplain
    [nested,catchAll] catchAll)) .pending = .advance (.filled ⟨.whole,[],[]⟩) := rfl

example : RuleTask.apply (some (Transforms.MatchPlan.stage .everyArm .nonplain
    [nested,catchAll] catchAll)) .pending = .reject () := by
  simp only [RuleTask.apply]
  rw [show (Transforms.MatchPlan.stage .everyArm .nonplain [nested,catchAll] catchAll).run () =
    .error () by
      change (Validity.MatchPlan.commit .everyArm .nonplain [nested,catchAll] catchAll).mapError
        (fun _ => ()) = .error ()
      rw [Validity.MatchCases.fallback.1]
      rfl]
end

section
open Validity.JoinValueCases (branch atArm pair output)

example : RuleTask.apply (some (Transforms.JoinValue.stage
    (branch (atArm 2 [output]) (atArm 1 [output])) output))
    .pending = .advance (.filled (some (pair 2 1))) := rfl

example : RuleTask.apply (some (Transforms.JoinValuePlan.stage
    (branch (atArm 2 [output]) (atArm 3 [])) [output]))
    .pending = .advance (.filled [pair 2 3]) := rfl

example : RuleTask.apply (some (Transforms.JoinValuePlan.stage
    (branch (atArm 2 []) (atArm 1 [])) [output]))
    .pending = .advance (.filled []) := rfl
end

section
open Validity.TailCases (arm ticket labels localCall block)
open Validity.TailDisputes (left right)

example : RuleTask.apply (some (Transforms.TailPipeline.stage labels (.positional [7]) localCall))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.TailPipeline.joinStage 9 labels (.positional [7])
    [arm 1 [ticket],arm 2 [ticket]]))
    .pending = .advance (.filled (some [.localEntry ticket (some 7)])) := rfl

example : RuleTask.apply (some (Transforms.TailPipeline.joinStage 9 labels (.positional [7])
    [arm 1 [ticket],arm 2 []]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.TailGate.stage 9 [left,right]))
    .pending = .advance (.filled (.unresolved
      (Validity.TailJoin.build 9 left [right] (Validity.TailCompare.agree 9 left [right])))) := rfl

example : RuleTask.apply (some (Transforms.TailBody.stage
    [⟨[.blockLast,.usingLast,.matchArm],false,7,some [1]⟩]))
    .pending = .advance (.filled [.checkReturn 7 (some [1])]) := rfl
end

section
open Validity.JoinCases (check root x y decl gone start layout)

example : RuleTask.apply (some (Transforms.JoinTarget.stage [root,x,y]
    [⟨0,true,[.field 0 []]⟩])) .pending = .advance (.filled [x]) := rfl

example : RuleTask.apply (some (Transforms.JoinHead.stage layout
    ⟨[x],[.ref (.content 1)]⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.JoinState.stage .exit ⟨.freeLocal,.plain⟩
    [.whole,.moved])) .pending = .advance (.filled (some .moved)) := rfl

example : RuleTask.apply (some (Transforms.JoinState.stage .top ⟨.freeLocal,.plain⟩
    [.whole,.moved])) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.JoinLoop.stage check ⟨1,decl [],decl []⟩
    ⟨start,[⟨1,.again,gone⟩]⟩)) .pending = .reject () := rfl
end

section
open Validity.JoinHistoryCases (setup arm gone q checker writes)

example : RuleTask.apply (some (Transforms.JoinCandidates.stage
    ⟨[],[],[]⟩ (fun _ => true) [⟨.branch,[.learn .condition q]⟩,
      ⟨.branch,[.learn .promised q]⟩])) .pending =
    .advance (.filled (some [q])) := rfl

example : RuleTask.apply (some (Transforms.JoinSignature.stage setup.source
    [(0,some .whole)] [arm 1 5 1 [writes,.assign 0,writes],arm 2 0 0 []])) .pending =
    .advance (.filled (some ⟨[Validity.JoinCases.root],
      ⟨[(0,Validity.JoinCases.root)],[0],[]⟩⟩)) := rfl

example : RuleTask.apply (some (Transforms.JoinBridge.pipeline setup checker
    (fun _ => [[.borrow]]) [gone,arm 2 0 0 []])) .pending = .reject (.inl ()) := rfl

example : RuleTask.apply (some (Transforms.JoinBridge.pipeline setup checker
    (fun _ => []) [arm 1 5 1 [.assign 0,writes],arm 2 0 0 []])) .pending =
    .reject (.inr ()) := rfl

example : RuleTask.apply (some (Transforms.JoinBridge.pipeline setup checker
    (fun _ => []) [arm 1 5 1 [.assign 0,writes] .returned])) .pending =
    .advance (.filled none) := rfl
end

section

example : RuleTask.apply (some (Transforms.ViewOrigin.useStage
    .slice .staticGet (.borrow .exclusive))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ViewSnapshot.stage 2 Nat [1,2,3,4]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ViewRange.stage
    (w := 32) (A := Nat) ⟨[1,2,3,4],by decide⟩ ⟨1,4⟩)) .pending =
    .advance (.filled ⟨[2,3,4],by decide⟩) := rfl

example : RuleTask.apply (some (Transforms.ViewDecode.stage [0xed,0xa0,0x80]))
    .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ViewDecode.stage
    [0x41,0xc3,0xa9,0xe2,0x82,0xac,0xf0,0x9f,0x98,0x80])) .pending =
    .advance (.filled ['A','é','€','😀']) := rfl

example : RuleTask.apply (some (Transforms.ViewText.stage
    Validity.ViewCases.accent.bytes .missing)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ViewEdit.stage Validity.ViewCases.accent
    .exclusive (.byte 1 0))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ViewLength.stage
    (w := 32) (fun _ => ⟨17,by decide⟩) UInt8 (.array (.parameter 2))))
    .pending = .advance (.filled ⟨17,by decide⟩) := rfl

example : RuleTask.apply (some (Transforms.ViewScalar.stage 65 .missing))
    .pending = .reject () := rfl

end

section
open Validity.TextCases (line)

example : RuleTask.apply (some (Transforms.TextPoint.stage line 4)) .pending =
    .advance (.filled false) := rfl

example : RuleTask.apply (some (Transforms.TextInterval.stage line
    (.missing ⟨none,some 2⟩))) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.TextInterval.stage line
    (.range ⟨none,some 2⟩ (Validity.TextCases.divider line 2 rfl).1))) .pending =
    .advance (.filled ⟨1,8,2⟩) := rfl

example : RuleTask.apply (some (Transforms.TextRune.stage line
    ⟨3,(Validity.TextPoint.checked line.valid 3).mp rfl,by decide⟩)) .pending =
    .advance (.filled ⟨'😀',4⟩) := rfl

example : RuleTask.apply (some (Transforms.TextFind.stage line '=')) .pending =
    .advance (.filled (some 2)) := rfl

example : RuleTask.apply (some (Transforms.TextFind.stage line 'x')) .pending =
    .advance (.filled none) := rfl

example : RuleTask.apply (some (Transforms.TextBinder.stage
    [.keyword .universal,.names [(4,some 7)],.dot,.expression 2])) .pending =
    .reject () := rfl

end

section
open Validity.PartLoan (allOf renewed)

example : RuleTask.apply (some (Transforms.PartProjection.stage (fun _ _ => false)
    ⟨.array 1 (.literal 3),.var 1,.part (.literal 0) (.literal 3),4⟩)) .pending =
    .reject () := rfl

example : RuleTask.apply (some (Transforms.PartAccess.stage (.elem false false)
    .exclusive .move)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PartAccess.stage .slice
    .exclusive (.pass .exclusive))) .pending =
    .advance (.filled (.pass .exclusive)) := rfl

example : RuleTask.apply (some (Transforms.PartState.stage ⟨.var 1,2,[]⟩
    ⟨4,[allOf (.literal 3)]⟩)) .pending =
    .advance (.filled (renewed ⟨.var 1,2,[]⟩ 4 (.literal 3))) := rfl

example : RuleTask.apply (some (Transforms.PartWrite.stage (.var 2) (.var 1)
    [.range (some (.literal 3)) (.literal 0) (.literal 2)])) .pending =
    .advance (.filled (.splice (.var 1) (.literal 0) (.literal 2) (.var 2))) := rfl

example : RuleTask.apply (some (Transforms.PartStack.stage 4
    [.fixed ⟨0,2⟩,.fixed ⟨2,4⟩] .dynamic)) .pending = .advance (.filled ()) := rfl

example : RuleTask.apply (some (Transforms.PartStack.stage 4
    [.fixed ⟨2,4⟩] .dynamic)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.PartInstall.stage (fun _ : Nat => true)
    ⟨some 1,2⟩)) .pending = .advance (.filled [.install 2,.drop 1]) := rfl

example : RuleTask.apply (some (Transforms.PartInstall.stage (fun _ : Nat => false)
    ⟨some 1,2⟩)) .pending = .reject () := rfl

end

section
open Proverb.CoreSpec
open Validity.ReplaceWitness (atSite input localState)

example {M L : Type} [DecidableEq M] (K : Logic M L) (D : Decls M L) (O : Oracle M L)
    (ctx : Validity.Write.Context D O) (x : M) (v : Bool) :
    RuleTask.apply (some (Transforms.ReplaceFlow.stage (Validity.ReplaceCore.effects K D O)
      (atSite K x v) (Validity.ReplaceCore.exactWrite K D O ctx) (input x v)))
      .pending = .advance (.filled ⟨.bool,x,localState (K.const (.bool v))⟩) := rfl

example {M L : Type} [DecidableEq M] (K : Logic M L) (x : M) :
    RuleTask.apply (some (Transforms.ReplaceGate.stage (Validity.ReplaceCore.access K) (fun _ _ _ => true)
      ⟨.bool,x,localState x⟩ ⟨⟨.loc "flag",[]⟩,.bool,.moved⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ReplaceHome.stage Nat
    ⟨⟨7,[.permission 3]⟩,some ⟨7,[.permission 4]⟩,none,[]⟩)) .pending =
    .advance (.filled ⟨⟨7,[.permission 4]⟩,none,some ⟨7,[.permission 3]⟩,[]⟩) := rfl

example : RuleTask.apply (some (Transforms.ReplaceHome.stage Nat
    ⟨⟨7,[]⟩,some ⟨9,[]⟩,some ⟨3,[]⟩,[]⟩)) .pending = .reject () := rfl

example : RuleTask.apply (some (Transforms.ReplaceForm.stage .pathRule .fields .plain))
    .pending = .advance (.filled .requireVacancy) := rfl

example : RuleTask.apply (some (Transforms.ReplaceForm.stage .initializedRow .fields .plain))
    .pending = .advance (.filled .exchange) := rfl

example : RuleTask.apply (some (Transforms.ReplaceForm.stage .pathRule .underElement .plain))
    .pending = .advance (.filled .exchange) := rfl

end

-- The existing Core state and judgment definitions use the standard
-- library's ordered String instances. Restrict additional dependencies
-- to Core, its existing correspondence proofs and these instances.
open Lean in
run_cmd do
  let env ← getEnv
  let links := [`Reference.Validity.ReplaceCore, `Reference.Validity.ReplaceAgreement,
    `Reference.Validity.ReplaceCases, `Reference.Validity.ReplaceWitness,
    `Reference.Validity.ReplaceEmpty]
  let mut checked : NameSet := {}
  for (n, val) in env.constants do
    let root := privateToUserName n
    if links.any (·.isPrefixOf root) then
      for dep in val.getUsedConstantsAsSet do
        if checked.contains dep then continue
        checked := checked.insert dep
        let d := privateToUserName dep
        unless links.any (·.isPrefixOf d) ||
            [`Proverb.CoreSpec, `Reference.Validity.Write, `Reference.Validity.Retention,
              `Reference.Validity.Access].any (·.isPrefixOf d) ||
            [`String.instLinearOrderPackage,`String.instTransOrd,`String.instLawfulOrderOrd].contains d do
          if (← collectAxioms dep).contains ``Classical.choice then
            throwError "{n} brings in classical choice through {dep}"

-- The existence of a semantic interpretation uses classical logic.
-- No other decision judgment may obtain it by choice.
open Lean in
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants do
    let user := privateToUserName name
    if [`Reference.Validity.DecisionFact, `Reference.Validity.LogicalIf,
        `Reference.Validity.ClassicalGuard, `Reference.Validity.DeciderReach,
        `Reference.Validity.DeciderSignature, `Reference.Validity.DecisionCases,
        `Reference.Validity.DecidableMember, `Reference.Validity.DecidableLibrary,
        `Reference.Validity.DecidableTuple, `Reference.Validity.DecidableCases,
        `Reference.Validity.DecidableDerive, `Reference.Validity.DecidableRequest,
        `Reference.Validity.DecidableInstance, `Reference.Validity.DeriveDecisionCases,
        `Reference.Validity.RangeBound, `Reference.Validity.RangePlan,
        `Reference.Validity.RangeRun, `Reference.Validity.RangeCases,
        `Reference.Validity.DecisionHeader, `Reference.Validity.DecisionCall,
        `Reference.Validity.NamedDecision, `Reference.Validity.NamedCases,
        `Reference.Validity.ArmParts, `Reference.Validity.PropOccurrence,
        `Reference.Validity.PartUse, `Reference.Validity.PartEvidence,
        `Reference.Validity.ProofExit, `Reference.Validity.ArmCases,
        `Reference.Validity.Smaller, `Reference.Validity.StructuralCalls,
        `Reference.Validity.CallTree, `Reference.Validity.CallMeasure,
        `Reference.Validity.RecursiveCall, `Reference.Validity.InductionCases,
        `Reference.Validity.NestedCases,
        `Reference.Validity.DecisionUses, `Reference.Validity.DecisionRecursion,
        `Reference.Validity.DecisionEquation, `Reference.Validity.SelfCases,
        `Reference.Validity.DecisionLogic, `Reference.Validity.DecisionAtom,
        `Reference.Validity.DecisionForm, `Reference.Validity.DecisionScan,
        `Reference.Validity.DecisionPrimitive, `Reference.Validity.FormCases,
        `Reference.Validity.DecisionInput, `Reference.Validity.DecisionRun,
        `Reference.Validity.DecisionFunction, `Reference.Validity.FunctionCases,
        `Reference.Validity.DecisionUse, `Reference.Validity.UseCases,
        `Reference.Validity.DecisionPrelude,
        `Reference.Validity.GeneratedBody, `Reference.Validity.GeneratedPlan,
        `Reference.Validity.GeneratedRun, `Reference.Validity.GeneratedExport,
        `Reference.Validity.GeneratedCases, `Reference.Validity.GeneratedGuards,
        `Reference.Validity.GeneratedList, `Reference.Validity.GeneratedBranches,
        `Reference.Validity.DecisionOpening,
        `Reference.Validity.OpeningCases, `Reference.Validity.KnownIdentity,
        `Reference.Validity.KnownValues, `Reference.Validity.EquationPattern,
        `Reference.Validity.StrategyEquation, `Reference.Validity.EquationLaw,
        `Reference.Validity.EquationCases, `Reference.Validity.EquationPremise,
        `Reference.Validity.StrategyTerm, `Reference.Validity.TermArms,
        `Reference.Validity.StrategyGoal, `Reference.Validity.StrategyAccess,
        `Reference.Validity.TermCases, `Reference.Validity.StrategyFind,
        `Reference.Validity.StrategySwap, `Reference.Validity.StrategyOpen,
        `Reference.Validity.StrategyEncoding, `Reference.Validity.StrategyFacts,
        `Reference.Validity.StrategyCases, `Reference.Validity.SplitOrder,
        `Reference.Validity.BranchReduce, `Reference.Validity.BranchGoals,
        `Reference.Validity.StrategyParts, `Reference.Validity.PartSound,
        `Reference.Validity.SplitCases, `Reference.Validity.PartCases,
        `Reference.Validity.StrategyDecided, `Reference.Validity.SimplifyChoice,
        `Reference.Validity.RewriteBudget, `Reference.Validity.StrategySimplify,
        `Reference.Validity.StrategyLearn, `Reference.Validity.LearnSound,
        `Reference.Validity.DirectDecision, `Reference.Validity.SimplifyCases,
        `Reference.Validity.BudgetCases,
        `Reference.Validity.SpecializeTerm, `Reference.Validity.BoundValue,
        `Reference.Validity.StrategySpecialize, `Reference.Validity.SpecializeCases,
        `Reference.Validity.SpecializeModel, `Reference.Validity.ForallIntro,
        `Reference.Validity.ForallUse, `Reference.Validity.ForallProof,
        `Reference.Validity.ForallCases,
        `Reference.Validity.StrategyBody, `Reference.Validity.StrategyEvent,
        `Reference.Validity.StrategyTrace, `Reference.Validity.StrategyDemand,
        `Reference.Validity.StrategyReport, `Reference.Validity.StrategyReads,
        `Reference.Validity.StrategyCycle, `Reference.Validity.StrategyRun,
        `Reference.Validity.RunIsolation, `Reference.Validity.RunDepth,
        `Reference.Validity.RunCases, `Reference.Validity.RunAttempts,
        `Reference.Validity.StoredProof, `Reference.Validity.StrategyStore,
        `Reference.Validity.StoreCases, `Reference.Validity.RunSchedule,
        `Reference.Validity.ProofDue, `Reference.Validity.DueUse,
        `Reference.Validity.DueCases, `Reference.Validity.ByArgument,
        `Reference.Validity.ByLookup, `Reference.Validity.ByDispatch,
        `Reference.Validity.ByCases, `Reference.Validity.BySearch,
        `Reference.Validity.ByClosures,
        `Reference.Validity.OpeningAccess, `Reference.Validity.NameGrant,
        `Reference.Validity.NameList, `Reference.Validity.NameGraph,
        `Reference.Validity.NameSite, `Reference.Validity.NameEffect,
        `Reference.Validity.NameCases, `Reference.Validity.NameExamples,
        `Reference.Validity.OpeningRecord, `Reference.Validity.ProofInputs,
        `Reference.Validity.ProofRecheck, `Reference.Validity.PublishedOpening,
        `Reference.Validity.ProofUpdate, `Reference.Validity.OpeningErasure,
        `Reference.Validity.DependencyCases,
        `Reference.Validity.DeclarationInputs,
        `Reference.Validity.OpeningAudience, `Reference.Validity.OpeningIdentity,
        `Reference.Validity.VisibleOpening, `Reference.Validity.OpeningScope,
        `Reference.Validity.PrivacyCases, `Reference.Validity.PrivateAccess,
        `Reference.Validity.SignatureOrder, `Reference.Validity.SignatureCycles,
        `Reference.Validity.SignatureSchedule, `Reference.Validity.SignatureJobs,
        `Reference.Validity.SignatureCall, `Reference.Validity.SignatureTree,
        `Reference.Validity.SignatureEntry, `Reference.Validity.SignatureFields,
        `Reference.Validity.SignatureProgram, `Reference.Validity.SignatureBatch,
        `Reference.Validity.SignatureView, `Reference.Validity.SignatureCases,
        `Reference.Validity.SignatureExamples,
        `Reference.Validity.WrittenEquality, `Reference.Validity.WrittenCheck,
        `Reference.Validity.WrittenEquation, `Reference.Validity.WrittenEvidence,
        `Reference.Validity.WrittenConversion, `Reference.Validity.WrittenStrategy,
        `Reference.Validity.WrittenCases, `Reference.Validity.WrittenExamples,
        `Reference.Validity.EquationValue, `Reference.Validity.ProofBoundary,
        `Reference.Validity.ProofBlock, `Reference.Validity.ProofUse,
        `Reference.Validity.ProofExampleModel, `Reference.Validity.HoleEquation,
        `Reference.Validity.HoleArguments, `Reference.Validity.HoleValue,
        `Reference.Validity.ScopeReduction, `Reference.Validity.ScopeSearch,
        `Reference.Validity.ScopeLinear, `Reference.Validity.ScopeCases,
        `Reference.Validity.ScopeNames, `Reference.Validity.HoleEqualityCases,
        `Reference.Validity.HoleArm, `Reference.Validity.HolePolicy,
        `Reference.Validity.BodyContext, `Reference.Validity.BodyDirection,
        `Reference.Validity.BodyLookup, `Reference.Validity.BodySite,
        `Reference.Validity.BodyCases, `Reference.Validity.HelperCases,
        `Reference.Validity.DefaultBody, `Reference.Validity.DefaultSchedule,
        `Reference.Validity.DefaultAccess, `Reference.Validity.GenericBody,
        `Reference.Validity.GenericAccess, `Reference.Validity.DefaultCases,
        `Reference.Validity.GenericCases,
        `Reference.Validity.EvidenceOrder, `Reference.Validity.EvidenceGraph,
        `Reference.Validity.EvidencePrior, `Reference.Validity.CheckedBody,
        `Reference.Validity.CheckedReplay, `Reference.Validity.CheckedUse,
        `Reference.Validity.CheckedRecursion, `Reference.Validity.CheckedCases,
        `Reference.Validity.EvidenceCases, `Reference.Validity.CheckedEquation,
        `Reference.Validity.OpeningFault, `Reference.Validity.OpeningAdvice,
        `Reference.Validity.OpeningReport, `Reference.Validity.ReportedUse,
        `Reference.Validity.OpaqueProof, `Reference.Validity.ReportCases,
        `Reference.Validity.WitnessRoute, `Reference.Validity.WitnessBinding,
        `Reference.Validity.LawTarget, `Reference.Validity.LawReference,
        `Reference.Validity.LawGraph, `Reference.Validity.LawTrace,
        `Reference.Validity.LawAdmission, `Reference.Validity.LawOrder,
        `Reference.Validity.LawClosure, `Reference.Validity.LawReview,
        `Reference.Validity.LawRecursion, `Reference.Validity.LawCases,
        `Reference.Validity.ProjectedCases, `Reference.Validity.LawComponent,
        `Reference.Validity.LawReport, `Reference.Validity.CycleCases,
        `Reference.Validity.OverrideContract, `Reference.Validity.OverrideMember,
        `Reference.Validity.OverrideCases,
        `Reference.Validity.MethodDefault, `Reference.Validity.MethodSchedule,
        `Reference.Validity.MethodInstance, `Reference.Validity.MethodReuse,
        `Reference.Validity.MethodCases, `Reference.Validity.MethodDependencies,
        `Reference.Validity.MemberKnowledge, `Reference.Validity.MemberAccess,
        `Reference.Validity.MemberExamples,
        `Reference.Validity.ContractAlign, `Reference.Validity.ContractNames,
        `Reference.Validity.ContractSyntax, `Reference.Validity.ContractRename,
        `Reference.Validity.RestateAccess, `Reference.Validity.RestateTerm,
        `Reference.Validity.RestateFields, `Reference.Validity.ContractPublish,
        `Reference.Validity.ContractPair, `Reference.Validity.ContractCheck,
        `Reference.Validity.ContractBody, `Reference.Validity.ContractExamples,
        `Reference.Validity.ContractRequirements, `Reference.Validity.RestateExamples,
        `Reference.Validity.RestateLaws, `Reference.Validity.RestateGuards,
        `Reference.Validity.IndexProof, `Reference.Validity.IndexUse,
        `Reference.Validity.IndexRoute, `Reference.Validity.IndexRequest,
        `Reference.Validity.IndexNormal, `Reference.Validity.IndexCases,
        `Reference.Validity.IndexViews,
        `Reference.Validity.LawApply, `Reference.Validity.LawMeaning,
        `Reference.Validity.LawSurface, `Reference.Validity.LawInvoke,
        `Reference.Validity.LawInstall, `Reference.Validity.LawDictionary,
        `Reference.Validity.LawProgram, `Reference.Validity.LawTotalOrder,
        `Reference.Validity.LawApplications, `Reference.Validity.LawExamples,
        `Reference.Validity.LawUses,
        `Reference.Validity.LogicalLift, `Reference.Validity.LogicalPlan,
        `Reference.Validity.LogicalEntry, `Reference.Validity.LogicalUse,
        `Reference.Validity.LogicalMembers, `Reference.Validity.LogicalExamples,
        `Reference.Validity.LogicalFields,
        `Reference.Validity.TupleCatalog, `Reference.Validity.LibraryBuild,
        `Reference.Validity.LibraryUse, `Reference.Validity.LibraryCode,
        `Reference.Validity.LibraryLink, `Reference.Validity.TupleLinks,
        `Reference.Validity.LibraryProgram, `Reference.Validity.TupleCode,
        `Reference.Validity.LibraryCases,
        `Reference.Validity.PointerSpace, `Reference.Validity.PointerOrder,
        `Reference.Validity.PointerCall, `Reference.Validity.PointerIdentity,
        `Reference.Validity.PointerCases, `Reference.Validity.AddressUse,
        `Reference.Validity.AddressWitness, `Reference.Validity.PointerReturn,
        `Reference.Validity.ReturnCases,
        `Reference.Validity.BlockMemory, `Reference.Validity.ClaimOffset,
        `Reference.Validity.OffsetRun, `Reference.Validity.BlockHistory,
        `Reference.Validity.PointerABI, `Reference.Validity.PlacedOrder,
        `Reference.Validity.CoreAddress, `Reference.Validity.PointerOperand,
        `Reference.Validity.PointerValue, `Reference.Validity.AddressExamples,
        `Reference.Validity.OperandCases,
        `Reference.Validity.RunPosition, `Reference.Validity.CorpOffset,
        `Reference.Validity.ForeignValue, `Reference.Validity.ForeignDeclaration,
        `Reference.Validity.RecordLayout, `Reference.Validity.EmptyLayout,
        `Reference.Validity.ForeignRecord, `Reference.Validity.TargetLayout,
        `Reference.Validity.ForeignCases, `Reference.Validity.CellLayout,
        `Reference.Validity.LinearHome, `Reference.Validity.HomeHistory,
        `Reference.Validity.PayloadEffects, `Reference.Validity.EmptyTicket,
        `Reference.Validity.EmptyProgram, `Reference.Validity.Reassembly,
        `Reference.Validity.ScopeEnd, `Reference.Validity.ScopeReturn,
        `Reference.Validity.FieldVisits, `Reference.Validity.ImplicitPack,
        `Reference.Validity.LoanRestore, `Reference.Validity.FieldCleanup,
        `Reference.Validity.CleanupRun, `Reference.Validity.CleanupEnd,
        `Reference.Validity.DropFields, `Reference.Validity.OpenedHome,
        `Reference.Validity.ExitExamples,
        `Reference.Validity.DropDeclaration, `Reference.Validity.DropPayload,
        `Reference.Validity.DropStatus, `Reference.Validity.CoreDrop,
        `Reference.Validity.DropAgreement, `Reference.Validity.DropTransfer,
        `Reference.Validity.DropExamples, `Reference.Validity.DropDischarge,
        `Reference.Validity.DropBound, `Reference.Validity.DropHeader,
        `Reference.Validity.DropInstance, `Reference.Validity.WrittenEnd,
        `Reference.Validity.DropUse, `Reference.Validity.DropGeneric,
        `Reference.Validity.DropMember, `Reference.Validity.DropCases,
        `Reference.Validity.MemberCases,
        `Reference.Validity.PermissionType, `Reference.Validity.PermissionParts,
        `Reference.Validity.PermissionNotation, `Reference.Validity.DropSignature,
        `Reference.Validity.DropHelper, `Reference.Validity.DropSupply,
        `Reference.Validity.DropMethodCases, `Reference.Validity.DropSupplyCases,
        `Reference.Validity.PermissionCases, `Reference.Validity.PermissionChoice,
        `Reference.Validity.PermissionPlan, `Reference.Validity.PermissionPlanCases,
        `Reference.Validity.PermissionInput,
        `Reference.Validity.ContractList, `Reference.Validity.ContractColumns,
        `Reference.Validity.ContractOutputs, `Reference.Validity.UnitOperand,
        `Reference.Validity.ContractRequest, `Reference.Validity.ContractFrame,
        `Reference.Validity.ContractCall, `Reference.Validity.ContractLifetime,
        `Reference.Validity.ContractPlan, `Reference.Validity.ContractTrial,
        `Reference.Validity.UnitCases, `Reference.Validity.SparseCases,
        `Reference.Validity.ContractBoundary,
        `Reference.Validity.MergedPlace, `Reference.Validity.MergedEffect,
        `Reference.Validity.MergedLoan, `Reference.Validity.MergedReturn,
        `Reference.Validity.MergedSchedule, `Reference.Validity.MergedCases,
        `Reference.Validity.BorrowParts, `Reference.Validity.BorrowSearch,
        `Reference.Validity.BorrowSequence, `Reference.Validity.BorrowSource,
        `Reference.Validity.BorrowGroup, `Reference.Validity.BorrowDispatch,
        `Reference.Validity.BorrowCall, `Reference.Validity.BorrowPaths,
        `Reference.Validity.BorrowSafety, `Reference.Validity.BorrowCases,
        `Reference.Validity.BorrowFields, `Reference.Validity.BorrowWritten,
        `Reference.Validity.BorrowReserve, `Reference.Validity.BorrowBlock,
        `Reference.Validity.BorrowExamples,
        `Reference.Validity.MergedKind, `Reference.Validity.MergedUse,
        `Reference.Validity.MergedExport, `Reference.Validity.MergedOperand,
        `Reference.Validity.MergedRuntime, `Reference.Validity.MergedSide,
        `Reference.Validity.MergedLookup, `Reference.Validity.MergedScope,
        `Reference.Validity.MergedShape, `Reference.Validity.MergedOrigin,
        `Reference.Validity.MergedFrame, `Reference.Validity.MergedPassing,
        `Reference.Validity.MergedExamples,
        `Reference.Validity.ModePair, `Reference.Validity.ModeMethod,
        `Reference.Validity.ModeLibrary, `Reference.Validity.ModeInvocation,
        `Reference.Validity.ModeAdapter, `Reference.Validity.ClosureParameter,
        `Reference.Validity.ClosureBlame, `Reference.Validity.ClosureLifetime,
        `Reference.Validity.AllocatorNeeds, `Reference.Validity.AllocatorSurface,
        `Reference.Validity.AllocatorUse, `Reference.Validity.ModeCases,
        `Reference.Validity.ClosureCases, `Reference.Validity.AllocatorCases,
        `Reference.Validity.ClosurePrefix, `Reference.Validity.ClosureBinders,
        `Reference.Validity.ClosureHeader, `Reference.Validity.ClosureCallers,
        `Reference.Validity.ClosureMentions, `Reference.Validity.ClosureEscape,
        `Reference.Validity.ClosureOwn, `Reference.Validity.ClosureMethod,
        `Reference.Validity.ClosureRoute, `Reference.Validity.ClosureFixed,
        `Reference.Validity.ClosureInference, `Reference.Validity.ClosureMapper,
        `Reference.Validity.ClosureScopeCases, `Reference.Validity.ClosureMethodCases,
        `Reference.Validity.ClosureTraitCases,
        `Reference.Validity.CaptureSyntax, `Reference.Validity.CaptureResolution,
        `Reference.Validity.ClosureBrace, `Reference.Validity.ClosureStart,
        `Reference.Validity.ClosureBody, `Reference.Validity.ClosureNames,
        `Reference.Validity.ClosureParseCases, `Reference.Validity.ClosureEntries,
        `Reference.Validity.ClosureInvocation, `Reference.Validity.ClosureStorage,
        `Reference.Validity.ClosureLocals, `Reference.Validity.ClosureNeedCases,
        `Reference.Validity.VersionPath, `Reference.Validity.VersionRead,
        `Reference.Validity.CaptureAnchor, `Reference.Validity.CaptureHistory,
        `Reference.Validity.CaptureEvidence, `Reference.Validity.CaptureTypes,
        `Reference.Validity.CaptureFacts, `Reference.Validity.CaptureBounds,
        `Reference.Validity.CaptureFactCases, `Reference.Validity.VersionLoop,
        `Reference.Validity.CaptureScope, `Reference.Validity.CaptureAccess,
        `Reference.Validity.CaptureContext, `Reference.Validity.CaptureScopeCases,
        `Reference.Validity.CaptureSchedule,
        `Reference.Validity.CaptureSearch, `Reference.Validity.CaptureSolve,
        `Reference.Validity.CaptureData, `Reference.Validity.CaptureParts,
        `Reference.Validity.CaptureAcquire, `Reference.Validity.CaptureRights,
        `Reference.Validity.CaptureInside, `Reference.Validity.CaptureLive,
        `Reference.Validity.CaptureCombined, `Reference.Validity.CaptureCases,
        `Reference.Validity.BarSyntax, `Reference.Validity.BarResolve,
        `Reference.Validity.BarArguments, `Reference.Validity.BarCases,
        `Reference.Validity.SignatureRefs, `Reference.Validity.SignatureRows,
        `Reference.Validity.CallbackScope, `Reference.Validity.SignatureValues,
        `Reference.Validity.CallbackSpecialize, `Reference.Validity.CallbackUses,
        `Reference.Validity.CallbackPass, `Reference.Validity.CallbackCheck,
        `Reference.Validity.CallbackCases,
        `Reference.Validity.TupleSyntax, `Reference.Validity.TupleBoundary,
        `Reference.Validity.TupleAlpha, `Reference.Validity.TupleFields,
        `Reference.Validity.TupleSyntaxCases, `Reference.Validity.SignatureConcat,
        `Reference.Validity.ContractScope, `Reference.Validity.ContractVisibility,
        `Reference.Validity.ContractScopeCases,
        `Reference.Validity.TupleReads, `Reference.Validity.TupleScope,
        `Reference.Validity.TupleDeclaration, `Reference.Validity.TupleValues,
        `Reference.Validity.TupleOperand, `Reference.Validity.TupleBuild,
        `Reference.Validity.TupleModel, `Reference.Validity.TupleClass,
        `Reference.Validity.TupleProgram, `Reference.Validity.TupleArithmetic,
        `Reference.Validity.TupleJoinCases, `Reference.Validity.TupleTimeCases,
        `Reference.Validity.FieldOpening, `Reference.Validity.FieldFreeze,
        `Reference.Validity.FieldIndices, `Reference.Validity.FieldClose,
        `Reference.Validity.FieldRepack, `Reference.Validity.FieldCases,
        `Reference.Validity.FieldAgreement,
        `Reference.Validity.LoanShape, `Reference.Validity.LoanSource,
        `Reference.Validity.LoanBoundary, `Reference.Validity.LoanRead,
        `Reference.Validity.LoanCheck, `Reference.Validity.LoanOrder,
        `Reference.Validity.LoanCore, `Reference.Validity.LoanAgreement,
        `Reference.Validity.LoanErase, `Reference.Validity.LoanTime,
        `Reference.Validity.LoanFacts, `Reference.Validity.LoanCases,
        `Reference.Validity.LoanGuards, `Reference.Validity.LoanReplay,
        `Reference.Validity.SepPath, `Reference.Validity.SepTyped,
        `Reference.Validity.SepFootprint, `Reference.Validity.SepPair,
        `Reference.Validity.SepPlan, `Reference.Validity.SepProof,
        `Reference.Validity.SepHoles, `Reference.Validity.SepSchedule,
        `Reference.Validity.SepPairs, `Reference.Validity.SepSafety,
        `Reference.Validity.SepGroups, `Reference.Validity.SepIndex,
        `Reference.Validity.SepEvidence, `Reference.Validity.SepCases,
        `Reference.Validity.SepOrder, `Reference.Validity.SepFields,
        `Reference.Validity.SepRecords,
        `Reference.Validity.YieldBase, `Reference.Validity.YieldOrigin,
        `Reference.Validity.YieldTrace, `Reference.Validity.YieldColumns,
        `Reference.Validity.YieldNames, `Reference.Validity.YieldApart,
        `Reference.Validity.YieldOwned, `Reference.Validity.YieldReturn,
        `Reference.Validity.YieldPick, `Reference.Validity.YieldConsumer,
        `Reference.Validity.YieldOrder, `Reference.Validity.YieldBind,
        `Reference.Validity.YieldExamples, `Reference.Validity.YieldAliases,
        `Reference.Validity.YieldMixed, `Reference.Validity.YieldPass,
        `Reference.Validity.YieldWrites, `Reference.Validity.YieldEnd,
        `Reference.Validity.YieldFacts, `Reference.Validity.YieldPublish,
        `Reference.Validity.YieldLife, `Reference.Validity.YieldReceipts,
        `Reference.Validity.YieldPublic, `Reference.Validity.YieldReads,
        `Reference.Validity.RestFrame, `Reference.Validity.RestGather,
        `Reference.Validity.RestLaw, `Reference.Validity.RestRelease,
        `Reference.Validity.RestTree, `Reference.Validity.RestNest,
        `Reference.Validity.RestTypes, `Reference.Validity.RestSlice,
        `Reference.Validity.RestBacking, `Reference.Validity.RestDefinition,
        `Reference.Validity.RestTransfer, `Reference.Validity.RestChecks,
        `Reference.Validity.RestDependent, `Reference.Validity.RestCases,
        `Reference.Validity.RestAccess, `Reference.Validity.RestSlots,
        `Reference.Validity.RestErase,
        `Reference.Validity.RestConnect,
        `Reference.Validity.BundleShape, `Reference.Validity.BundleBorrow,
        `Reference.Validity.BundleEnd, `Reference.Validity.BundleLive,
        `Reference.Validity.BundleFields, `Reference.Validity.BundleCases,
        `Reference.Validity.BundleExtent, `Reference.Validity.BundleExit,
        `Reference.Validity.BundleWhole, `Reference.Validity.BundleIndex,
        `Reference.Validity.BundleAlias, `Reference.Validity.BundleNamed,
        `Reference.Validity.BundleArray, `Reference.Validity.BundlePattern,
        `Reference.Validity.BundleCall, `Reference.Validity.BundleLower,
        `Reference.Validity.BundleAgreement, `Reference.Validity.BundleGroups,
        `Reference.Validity.BundleReaders, `Reference.Validity.BundleEdges,
        `Reference.Validity.BundleRepair,
        `Reference.Validity.AliasValue, `Reference.Validity.AliasType,
        `Reference.Validity.AliasPosition, `Reference.Validity.AliasCell,
        `Reference.Validity.AliasGuard, `Reference.Validity.AliasFocus,
        `Reference.Validity.AliasBind, `Reference.Validity.AliasStep,
        `Reference.Validity.AliasBody, `Reference.Validity.AliasProgram,
        `Reference.Validity.AliasExecute, `Reference.Validity.AliasCall,
        `Reference.Validity.AliasStore, `Reference.Validity.AliasReach,
        `Reference.Validity.AliasChild, `Reference.Validity.AliasNormal,
        `Reference.Validity.AliasCases, `Reference.Validity.AliasFrozen,
        `Reference.Validity.AliasAccess, `Reference.Validity.AliasKeys,
        `Reference.Validity.AliasBinder, `Reference.Validity.AliasEscape,
        `Reference.Validity.AliasKeyCases, `Reference.Validity.AliasFields,
        `Reference.Validity.PeriodAs, `Reference.Validity.PeriodChoice,
        `Reference.Validity.PeriodOnly, `Reference.Validity.PeriodContract,
        `Reference.Validity.PeriodGuard, `Reference.Validity.PeriodVersions,
        `Reference.Validity.PeriodHold, `Reference.Validity.PeriodRun,
        `Reference.Validity.PeriodStore, `Reference.Validity.PeriodSlots,
        `Reference.Validity.PeriodSchedule, `Reference.Validity.PeriodLaws,
        `Reference.Validity.PeriodAccess, `Reference.Validity.PeriodTake,
        `Reference.Validity.PeriodPayments, `Reference.Validity.PeriodCleanup,
        `Reference.Validity.PeriodFlow, `Reference.Validity.PeriodStack,
        `Reference.Validity.PeriodCases, `Reference.Validity.PeriodUse,
        `Reference.Validity.PeriodTuple, `Reference.Validity.PeriodExitCases,
        `Reference.Validity.PeriodPattern, `Reference.Validity.PeriodCalls,
        `Reference.Validity.AuxSignature, `Reference.Validity.AuxLookup,
        `Reference.Validity.AuxHead, `Reference.Validity.AuxRights,
        `Reference.Validity.AuxExit, `Reference.Validity.AuxFlow,
        `Reference.Validity.AuxPins, `Reference.Validity.AuxBlock,
        `Reference.Validity.AuxCases, `Reference.Validity.AuxBody,
        `Reference.Validity.AuxTuple, `Reference.Validity.AuxMixed,
        `Reference.Validity.AuxNormalize, `Reference.Validity.AuxSides,
        `Reference.Validity.AuxRender, `Reference.Validity.AuxAbstract,
        `Reference.Validity.AuxProjectionCases,
        `Reference.Validity.EntryValue, `Reference.Validity.EntryMethod,
        `Reference.Validity.EntryOpen, `Reference.Validity.EntryClose,
        `Reference.Validity.EntryStep, `Reference.Validity.EntryTrace,
        `Reference.Validity.EntryMerge, `Reference.Validity.EntryReturn,
        `Reference.Validity.EntryPair, `Reference.Validity.EntryStore,
        `Reference.Validity.EntryPaths, `Reference.Validity.EntryCases,
        `Reference.Validity.EntryPeriod, `Reference.Validity.EntryControl,
        `Reference.Validity.EntryRecord,
        `Reference.Validity.ScopeTupleTree, `Reference.Validity.ScopeTupleDerive,
        `Reference.Validity.ScopeTupleSubstitute, `Reference.Validity.ScopeTupleLocate,
        `Reference.Validity.ScopeTupleResults, `Reference.Validity.ScopeTupleCall,
        `Reference.Validity.ScopeTupleExpand, `Reference.Validity.ScopeTupleProgram,
        `Reference.Validity.ScopeTupleLoans, `Reference.Validity.ScopeTupleMode,
        `Reference.Validity.ScopeTupleDebit, `Reference.Validity.ScopeTupleOwned,
        `Reference.Validity.ScopeTupleCases, `Reference.Validity.ScopeTupleWitness,
        `Reference.Validity.ScopeTupleShared, `Reference.Validity.ScopeTupleCharter,
        `Reference.Validity.ScopeTupleDispatch, `Reference.Validity.ScopeTupleConflict,
        `Reference.Validity.ScopeTupleLaw, `Reference.Validity.ScopeTupleSame,
        `Reference.Validity.ScopeTupleCoexists, `Reference.Validity.ScopeTupleShares,
        `Reference.Validity.ScopeTupleExclusive, `Reference.Validity.ScopeTupleJoined,
        `Reference.Validity.ScopeTupleEntries, `Reference.Validity.ScopeTupleRecords,
        `Reference.Validity.ScopeTupleAgreement,
        `Reference.Validity.StakeEmpty, `Reference.Validity.StakeOccurrence,
        `Reference.Validity.StakeStore, `Reference.Validity.StakePlan,
        `Reference.Validity.StakeCheck, `Reference.Validity.StakePreserve,
        `Reference.Validity.StakeEvent, `Reference.Validity.StakeTrace,
        `Reference.Validity.StakeCertificate, `Reference.Validity.StakeGhost,
        `Reference.Validity.StakeAsset, `Reference.Validity.StakeRename,
        `Reference.Validity.StakeProof, `Reference.Validity.StakeHistory,
        `Reference.Validity.StakeBoundary, `Reference.Validity.StakeDeclaration,
        `Reference.Validity.CharterLaws, `Reference.Validity.CharterInstall,
        `Reference.Validity.CharterSurface, `Reference.Validity.CharterMeaning,
        `Reference.Validity.CharterAdmission, `Reference.Validity.CharterReader,
        `Reference.Validity.DetermineTree, `Reference.Validity.DetermineInputs,
        `Reference.Validity.DetermineAgreement, `Reference.Validity.DetermineChoice,
        `Reference.Validity.DetermineSubstitute, `Reference.Validity.DetermineSignature,
        `Reference.Validity.DetermineScope, `Reference.Validity.DeterminePlan,
        `Reference.Validity.DetermineCases, `Reference.Validity.DetermineTypes,
        `Reference.Validity.DetermineGives, `Reference.Validity.DetermineReader,
        `Reference.Validity.CharterResults, `Reference.Validity.CharterReplay,
        `Reference.Validity.CharterPaths, `Reference.Validity.CharterCapture,
        `Reference.Validity.CharterRecord, `Reference.Validity.CharterAccess,
        `Reference.Validity.CharterExamples, `Reference.Validity.CharterCount,
        `Reference.Validity.CharterClients, `Reference.Validity.CharterConfirm,
        `Reference.Validity.SealSite, `Reference.Validity.SealDefault,
        `Reference.Validity.SealLayout, `Reference.Validity.SealBoundary,
        `Reference.Validity.SealAgreement, `Reference.Validity.SealField,
        `Reference.Validity.SealValue, `Reference.Validity.SealOrigin,
        `Reference.Validity.SealDestruct, `Reference.Validity.SealCases,
        `Reference.Validity.RootKind, `Reference.Validity.RootPower,
        `Reference.Validity.RootDuplicate, `Reference.Validity.RootEffects,
        `Reference.Validity.RootWait, `Reference.Validity.RootOrder,
        `Reference.Validity.RootLaunch, `Reference.Validity.RootGive,
        `Reference.Validity.RootGrant, `Reference.Validity.RootPlace,
        `Reference.Validity.RootFrame, `Reference.Validity.RootHistory,
        `Reference.Validity.RootCases,
        `Reference.Validity.GrantShare, `Reference.Validity.GrantSource,
        `Reference.Validity.GrantLibrary, `Reference.Validity.GrantFamily,
        `Reference.Validity.GrantBundle, `Reference.Validity.GrantTransfer,
        `Reference.Validity.GrantOrder, `Reference.Validity.GrantRecord,
        `Reference.Validity.GrantLife, `Reference.Validity.GrantView,
        `Reference.Validity.GrantCases,
        `Reference.Validity.ElideClass, `Reference.Validity.ElideSlots,
        `Reference.Validity.ElideBody, `Reference.Validity.ElideGraph,
        `Reference.Validity.ElideReturns, `Reference.Validity.ElideCode,
        `Reference.Validity.ElideRun, `Reference.Validity.ElidePipeline,
        `Reference.Validity.ElideCases,
        `Reference.Validity.EnumMarker, `Reference.Validity.EnumLayout,
        `Reference.Validity.EnumExamples,
        `Reference.Validity.EntryRequirements, `Reference.Validity.EntrySignature,
        `Reference.Validity.EntryBody, `Reference.Validity.EntryRoute,
        `Reference.Validity.EntryIssue, `Reference.Validity.EntryHistory,
        `Reference.Validity.EntryExamples,
        `Reference.Validity.StmtUse, `Reference.Validity.StmtPaths,
        `Reference.Validity.StmtGate, `Reference.Validity.StmtCheck,
        `Reference.Validity.StmtRun, `Reference.Validity.StmtExamples,
        `Reference.Validity.StmtBinding, `Reference.Validity.StmtRelay,
        `Reference.Validity.StmtFinish, `Reference.Validity.StmtBlock,
        `Reference.Validity.StmtMixed,
        `Reference.Validity.JoinFactFresh, `Reference.Validity.JoinFactPath,
        `Reference.Validity.JoinFactMerge, `Reference.Validity.JoinFactLoop,
        `Reference.Validity.JoinFactWhile, `Reference.Validity.JoinFactExamples,
        `Reference.Validity.LoopExitGuard, `Reference.Validity.LoopExitGoal,
        `Reference.Validity.LoopExitUse, `Reference.Validity.LoopExitGives,
        `Reference.Validity.LoopExitOrder, `Reference.Validity.LoopExitCases,
        `Reference.Validity.LoopExitPromises, `Reference.Validity.LoopExitKept,
        `Reference.Validity.LoopExitCarry, `Reference.Validity.LoopExitEarlier,
        `Reference.Validity.LoopExitBindings, `Reference.Validity.LoopExitIterations,
        `Reference.Validity.LoopExitLocals,
        `Reference.Validity.KeptDeedIndex, `Reference.Validity.KeptDeedBind,
        `Reference.Validity.KeptDeedTerms, `Reference.Validity.KeptDeedCheck,
        `Reference.Validity.KeptDeedLoop, `Reference.Validity.KeptDeedExamples,
        `Reference.Validity.KeptDeedTransport, `Reference.Validity.KeptDeedWritten,
        `Reference.Validity.KeptProofSupply, `Reference.Validity.KeptProofInit,
        `Reference.Validity.KeptProofWalk, `Reference.Validity.KeptProofHistory,
        `Reference.Validity.KeptProofJoin, `Reference.Validity.KeptProofProgram,
        `Reference.Validity.KeptProofCases, `Reference.Validity.KeptProofArms,
        `Reference.Validity.KeptProofGives,
        `Reference.Validity.CarryParameter, `Reference.Validity.CarryGate,
        `Reference.Validity.CarryLayout, `Reference.Validity.CarryHistory,
        `Reference.Validity.CarryFlow, `Reference.Validity.CarryPermission,
        `Reference.Validity.CarrySchedule, `Reference.Validity.CarryCases,
        `Reference.Validity.WrittenEffect, `Reference.Validity.WrittenRoute,
        `Reference.Validity.WrittenRepeat, `Reference.Validity.WrittenBlock,
        `Reference.Validity.WrittenVisits, `Reference.Validity.WrittenExit,
        `Reference.Validity.WrittenLoop, `Reference.Validity.WrittenStatus,
        `Reference.Validity.WrittenTrace, `Reference.Validity.WrittenBridge,
        `Reference.Validity.WrittenCarry, `Reference.Validity.WrittenLoopCases,
        `Reference.Validity.WrittenExtra,
        `Reference.Validity.ArrivalShape, `Reference.Validity.ArrivalMerge,
        `Reference.Validity.ArrivalPlan, `Reference.Validity.ArrivalCalls,
        `Reference.Validity.ArrivalLaw, `Reference.Validity.ArrivalAccess,
        `Reference.Validity.ArrivalStack, `Reference.Validity.ArrivalExamples,
        `Reference.Validity.ArrivalModels, `Reference.Validity.ArrivalCleanup,
        `Reference.Validity.MatchMove, `Reference.Validity.MatchPlan,
        `Reference.Validity.MatchLinear, `Reference.Validity.MatchChoice,
        `Reference.Validity.MatchArrival, `Reference.Validity.MatchCases,
        `Reference.Validity.JoinValue, `Reference.Validity.JoinValuePlan,
        `Reference.Validity.JoinValueTruth, `Reference.Validity.JoinValueSchedule,
        `Reference.Validity.JoinValueAvailable, `Reference.Validity.JoinValueCases,
        `Reference.Validity.TailEntry, `Reference.Validity.TailRefill,
        `Reference.Validity.TailBlock, `Reference.Validity.TailCompare,
        `Reference.Validity.TailJoin, `Reference.Validity.TailColumns,
        `Reference.Validity.TailBody, `Reference.Validity.TailBind,
        `Reference.Validity.TailPipeline, `Reference.Validity.TailFact,
        `Reference.Validity.TailCases, `Reference.Validity.TailDisputes,
        `Reference.Validity.TailControls, `Reference.Validity.TailGate,
        `Reference.Validity.JoinRegion, `Reference.Validity.JoinCover,
        `Reference.Validity.JoinTarget, `Reference.Validity.JoinFrame,
        `Reference.Validity.JoinSubstitute, `Reference.Validity.JoinArguments,
        `Reference.Validity.JoinJump, `Reference.Validity.JoinHead,
        `Reference.Validity.JoinBoundary, `Reference.Validity.JoinView,
        `Reference.Validity.JoinState, `Reference.Validity.JoinRows,
        `Reference.Validity.JoinChecked, `Reference.Validity.JoinLoop,
        `Reference.Validity.JoinPiece, `Reference.Validity.JoinResume,
        `Reference.Validity.JoinSynthesis, `Reference.Validity.JoinCoupling,
        `Reference.Validity.JoinCases, `Reference.Validity.JoinLoopCases,
        `Reference.Validity.JoinTargetCases, `Reference.Validity.JoinSeparation,
        `Reference.Validity.JoinReach,
        `Reference.Validity.JoinCandidates, `Reference.Validity.JoinOrigin,
        `Reference.Validity.JoinSaved, `Reference.Validity.JoinParameter,
        `Reference.Validity.JoinSignature, `Reference.Validity.JoinSend,
        `Reference.Validity.JoinSource, `Reference.Validity.JoinBridge,
        `Reference.Validity.JoinHistoryCases, `Reference.Validity.JoinRepeated,
        `Reference.Validity.JoinResultCases, `Reference.Validity.JoinPermissionCases,
        `Reference.Validity.JoinBlockCases,
        `Reference.Validity.ViewOrigin, `Reference.Validity.ViewReference,
        `Reference.Validity.ViewSnapshot, `Reference.Validity.ViewRange,
        `Reference.Validity.ViewDecode, `Reference.Validity.ViewText,
        `Reference.Validity.ViewEdit, `Reference.Validity.ViewLength,
        `Reference.Validity.ViewScalar, `Reference.Validity.ViewCases,
        `Reference.Validity.TextPoint, `Reference.Validity.TextInterval,
        `Reference.Validity.TextLead, `Reference.Validity.TextRune,
        `Reference.Validity.TextFind, `Reference.Validity.TextCompare,
        `Reference.Validity.TextBinder, `Reference.Validity.TextCases,
        `Reference.Validity.PartCover, `Reference.Validity.PartContent,
        `Reference.Validity.PartProjection, `Reference.Validity.PartAccess,
        `Reference.Validity.PartWrite, `Reference.Validity.PartReturn,
        `Reference.Validity.PartState, `Reference.Validity.PartHistory,
        `Reference.Validity.PartWidth, `Reference.Validity.PartLoan,
        `Reference.Validity.PartLoanCases, `Reference.Validity.PartStack,
        `Reference.Validity.PartInstall, `Reference.Validity.PartExchange,
        `Reference.Validity.PartCleanup,
        `Reference.Validity.ReplaceGate, `Reference.Validity.ReplaceFlow,
        `Reference.Validity.ReplaceHome, `Reference.Validity.ReplaceForm].any
        (·.isPrefixOf user) && !user.isInternal && user != ``Validity.ClassicalGuard.satisfiable then
      for ax in ← collectAxioms name do
        unless #[``propext, ``Quot.sound].contains ax do
          throwError "{name} unexpectedly uses {ax} in a decision, proposition or recursion judgment"

open Lean in
run_cmd do
  for proof in [``Validity.ModelOrder.directions, ``Validity.OrderMember.call,
      ``Validity.OrderMember.key_cases, ``Validity.TupleOrder.all,
      ``Validity.SequenceOrder.cases_le, ``Validity.SequenceOrder.comparable,
      ``Validity.VariantOrder.sum_total, ``Validity.LogicalScalar.laws,
      ``Validity.LogicalCarrier.total_possible] do
    for ax in ← collectAxioms proof do
      unless #[``propext, ``Quot.sound].contains ax do
        throwError "{proof} must obtain comparison cases from the order, found {ax}"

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
