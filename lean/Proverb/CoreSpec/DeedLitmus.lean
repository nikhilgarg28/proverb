import Proverb.CoreSpec.Deeds
import Proverb.GenericLitmus

/-!
# Deed litmus programs in chapter 13 form

`GenericLitmus.deedStepProgram` and `GenericLitmus.deedPairProgram` build
the model's litmus programs for the deed rules in the model's own syntax,
with a `deedStep` form for each rule. These are the same programs, case for
case and statement for statement, as steps of `CoreSpec.Syntax` over the
signatures of `CoreSpec.Deeds`. What the old forms leave to the checker is
written here: the asset and stakes of each step are its generic arguments,
and a proof is named, not counted from the end of the context.

`CoreSpecKernelTests.lean` runs both checkers on every case and requires
the same verdict.
-/
namespace Proverb.CoreSpec.Kernel.DeedLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.Deeds
open Proverb.GenericLitmus (DeedStepCase DeedPairCase)

abbrev S := Stmt KTm KTy

private def witness (w : Except String ProofKernel.Term) : KTm :=
  match w with
  | .ok t => embed t
  | .error e => .unrepresented e

private def v (x : String) : KTm := .var x
private def own (name : String) : LArg KTm KTy := .perm name .val
private def borrow (name : String) : LArg KTm KTy := .perm name .shr

/-- `fn main() -> u32` -/
def mainSig : FnSig KTm KTy := { params := [], ret := .owned (.int 32 false) }

private def finish : S := .ret (.const (.int 42 32 false)) []
private def seq (steps : List (S → S)) : S := steps.foldr (· ·) finish

/-- The rules at one charter. -/
private structure At where
  C : KTm
  W : KTm

private def At.rule (c : At) (name : String) (rest : List KTm) : Target KTm KTy :=
  { callee := .fn name, indices := [c.C, c.W] ++ rest }
private def At.create (c : At) (value proof : KTm) (asset deed : String) : S → S :=
  .step [asset, deed] (c.rule "create" [value]) [.term proof]
private def At.split (c : At) (asset : String) (a b : KTm) (deed first second : String) : S → S :=
  .step [first, second] (c.rule "split" [v asset, a, b]) [own deed]
private def At.join (c : At) (asset : String) (a b : KTm) (first second deed : String) : S → S :=
  .step [deed] (c.rule "join" [v asset, a, b]) [own first, own second]
private def At.validate (c : At) (asset : String) (a : KTm) (deed proof : String) : S → S :=
  .step [proof] (c.rule "validate" [v asset, a]) [borrow deed]

/-- `GenericLitmus.deedStepProgram`, over the one-point charter. -/
def stepProgram (test : DeedStepCase) : S :=
  let c : At := { C := Kernel.c "PUnit" [1], W := witness GenericLitmus.unitCharterWitness }
  let star := Kernel.c "PUnit.unit" [1]
  let first := c.create (if test == .wrongCarrier then Kernel.c "Bool.true" else star)
    (refl c.C star) "asset" "deed"
  let splitThenJoin := test == .roundTrip || test == .consumed || test == .wrongSplit
  let splitSteps :=
    if test == .alias then [c.join "asset" star star "deed" "deed" "joined"]
    else if splitThenJoin then
      [c.split "asset" (if test == .wrongSplit then Kernel.c "Bool.true" else star) star
        "deed" "first" "second",
       c.join "asset" star star "first" "second" "joined"]
    else []
  let proof :=
    if test == .missing then c.validate "asset" star "asset" "valid"
    else if test == .roundTrip then c.validate "asset" (join c.C c.W star star) "joined" "valid"
    else c.validate "asset" star "deed" "valid"
  let second := c.create star (if test == .unrelatedProof then Kernel.c "True.intro" else v "valid")
    (if test == .duplicateAsset then "asset" else "new asset")
    (if test == .duplicateDeed then "deed" else "new deed")
  let finalSteps :=
    if test == .differentAssets then [c.join "asset" star star "deed" "new deed" "joined"] else []
  seq ([first] ++ splitSteps ++ [proof, second] ++ finalSteps)

/-- `GenericLitmus.deedPairProgram`, over the charter of `bool`. -/
def pairProgram (test : DeedPairCase) : S :=
  let c : At := { C := boolTy, W := witness GenericLitmus.boolCharterWitness }
  let yes := Kernel.c "Bool.true"
  let no := Kernel.c "Bool.false"
  let create (value : KTm) := c.create value (refl boolTy value)
  let leftStake := if test == .equalStakes then yes else no
  let splitBody := [create yes "asset" "whole", c.split "asset" leftStake yes "whole" "left" "right"]
  let verify (value : KTm) (proof : String) := c.create value (v proof) "another asset" "another deed"
  let frame : KTm :=
    if test == .noFrame then refl boolTy yes
    else .lam boolTy (.lam
      (if test == .wrongOld then eq boolTy yes yes else eq boolTy (.bound 0) (.bound 0))
      (if test == .wrongNew then .bound 0 else refl boolTy yes))
  let update : S → S :=
    .step ["updated"]
      (c.rule "update" [v "asset", no, if test == .wrongCarrier then Kernel.c "PUnit.unit" [1] else yes])
      [own "left", .term frame]
  let pair : S → S :=
    .step ["combined"]
      (c.rule "validate_two" [v "asset", leftStake, if test == .alias then leftStake else yes])
      [borrow "left", borrow (if test == .alias then "left" else "right"),
       .term (if test == .wrongProof then Kernel.c "True.intro" else embed GenericLitmus.falseNotTrue)]
  seq (match test with
    | .pair | .alias | .equalStakes | .wrongProof | .wrongConclusion =>
      splitBody ++ [pair, verify (if test == .wrongConclusion then no else yes) "combined",
        c.join "asset" leftStake yes "left" "right" "joined"]
    | .differentAssets => [create no "asset" "left", create yes "other" "right", pair]
    | .preservesAsset =>
      splitBody ++ [update, c.join "asset" yes yes "updated" "right" "joined",
        c.validate "asset" (join c.C c.W yes yes) "joined" "valid", verify yes "valid"]
    | _ =>
      [create no "asset" "left", c.validate "asset" no "left" "before", update,
       (if test == .stale then c.validate "asset" no "left" "valid"
        else c.validate "asset" yes "updated" "valid"),
       verify yes "valid"])

def stepCases : List (String × DeedStepCase) :=
  [("accept", .accept), ("missing", .missing), ("duplicateAsset", .duplicateAsset),
   ("duplicateDeed", .duplicateDeed), ("unrelatedProof", .unrelatedProof),
   ("wrongCarrier", .wrongCarrier), ("roundTrip", .roundTrip),
   ("differentAssets", .differentAssets), ("alias", .alias), ("consumed", .consumed),
   ("wrongSplit", .wrongSplit)]

def pairCases : List (String × DeedPairCase) :=
  [("update", .update), ("noFrame", .noFrame), ("wrongOld", .wrongOld), ("wrongNew", .wrongNew),
   ("stale", .stale), ("wrongCarrier", .wrongCarrier), ("pair", .pair), ("alias", .alias),
   ("equalStakes", .equalStakes), ("differentAssets", .differentAssets),
   ("wrongProof", .wrongProof), ("wrongConclusion", .wrongConclusion),
   ("preservesAsset", .preservesAsset)]

end Proverb.CoreSpec.Kernel.DeedLitmus
