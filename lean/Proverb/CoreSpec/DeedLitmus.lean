import Proverb.CoreSpec.Deeds
import Proverb.GenericLitmus

/-!
# Deed litmus programs in chapter 13 form

`GenericLitmus.deedStepProgram`, `deedPairProgram`, `deedCallProgram`,
`runtimeDeedProgram` and `deedResultProgram` build the model's litmus programs for the deed rules in the model's own
syntax, with a `deedStep` form for each rule and a `deedContract` on a
step that has a body. These are the same programs, case for
case and statement for statement, as steps of `CoreSpec.Syntax` over the
signatures of `CoreSpec.Deeds`. What the old forms leave to the checker is
written here: the asset and stakes of each step are its generic arguments,
and a proof is named, not counted from the end of the context.

`CoreSpecKernelTests.lean` runs both checkers on every case and requires
the same verdict.
-/
namespace Proverb.CoreSpec.Kernel.DeedLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.Deeds
open Proverb.GenericLitmus (DeedStepCase DeedPairCase DeedCallCase RuntimeDeedCase DeedResultCase
  DeedTransferCase DeedRecordCase RuntimeDeedResultCase RecordCallCase
  RuntimeDeedInstanceCase RecordCarrierCase RecordBorrowCase
  GenericDeedCallCase)

abbrev S := Stmt KTm KTy

/-- The model's implementations of `Charter` for `bool` and the unit, as
kernel definitions. The programs here name them, so `withWitnesses` must
have been applied to the base program. -/
def withWitnesses (P : Program) : Program :=
  let charterAt (carrier : KTerm) : KTerm := .app (.constant "Charter.interface" []) carrier
  let bool : KTerm := .constant "Bool" []
  let unit : KTerm := .constant "PUnit" [1]
  { P with definitions := P.definitions ++
      [Deeds.named P.env "Charter.bool" (.ok (Deeds.charterWitness bool GenericLitmus.boolCharterFields))
         (some (charterAt bool)),
       Deeds.named P.env "Charter.unit" (.ok (Deeds.charterWitness unit GenericLitmus.unitCharterFields))
         (some (charterAt unit))] }

private def boolCharter : KTm := Kernel.c "Charter.bool"
private def unitCharter : KTm := Kernel.c "Charter.unit"

private def v (x : String) : KTm := .var x
private def own (name : String) : LArg KTm KTy := .perm name .val
private def borrow (name : String) : LArg KTm KTy := .perm name .shr

/-- `fn main() -> u32` -/
def mainSig : FnSig KTm KTy := { params := [], ret := .owned (.int 32 false false) }

private def finish : S := .ret (.const (.int 42 32 false false)) []
private def seq (steps : List (S → S)) : S := steps.foldr (· ·) finish

/-- The rules at one charter. -/
private structure At where
  C : KTm
  W : KTm

private def At.rule (c : At) (name : String) (rest : List KTm) : Target KTm KTy :=
  { callee := .fn ("Deed::" ++ name), indices := [c.C, c.W] ++ rest }
/-- A step the program declares, called at its own generic arguments. -/
private def At.declared (_ : At) (name : String) (indices : List KTm) : Target KTm KTy :=
  { callee := .fn name, indices }
private def At.create (c : At) (value proof : KTm) (asset deed : String) : S → S :=
  .erasedCall [asset, deed] (c.rule "create" [value]) [.term proof]
private def At.split (c : At) (asset : String) (a b : KTm) (deed first second : String) : S → S :=
  .erasedCall [first, second] (c.rule "split" [v asset, a, b]) [own deed]
private def At.join (c : At) (asset : String) (a b : KTm) (first second deed : String) : S → S :=
  .erasedCall [deed] (c.rule "join" [v asset, a, b]) [own first, own second]
private def At.validate (c : At) (asset : String) (a : KTm) (deed proof : String) : S → S :=
  .erasedCall [proof] (c.rule "validate" [v asset, a]) [borrow deed]

/-- `GenericLitmus.deedStepProgram`, over the one-point charter. -/
def stepProgram (test : DeedStepCase) : S :=
  let c : At := { C := Kernel.c "PUnit" [1], W := unitCharter }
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
  let c : At := { C := boolTy, W := boolCharter }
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
    .erasedCall ["updated"]
      (c.rule "update" [v "asset", no, if test == .wrongCarrier then Kernel.c "PUnit.unit" [1] else yes])
      [own "left", .term frame]
  let pair : S → S :=
    .erasedCall ["combined"]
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

/-- `GenericLitmus.deedCallProgram`: `main` calls the permission step
`worker`, whose `deedContract` is here the one signature of a step. -/
def callProgram (base : Program) (which : DeedCallCase) : Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let no := Kernel.c "Bool.false"
  let proofArg := which == .dependent || which == .wrongProof
  let ty (stake : KTm) : KTy := deed c.C c.W (v "x") stake
  let borrowed := [DeedCallCase.borrow, .borrowedAlias, .borrowedReturn, .borrowedSplit,
    .sharedThenOwned].contains which
  let twice := [DeedCallCase.borrowedAlias, .duplicateInput, .sharedThenOwned].contains which
  let input : NeedsParam KTy :=
    { name := "input", mode := if borrowed then .shr else .val, ty := ty (v "s"), perm := true }
  let needs := input :: if twice then
    [{ input with name := "other", mode := if which == .sharedThenOwned then .val else input.mode }]
    else []
  let gives : List (String × KTy) :=
    if borrowed && which != .borrowedReturn && which != .sharedThenOwned then []
    else if which == .duplicateReturn then [("out", ty (v "s")), ("other out", ty (v "s"))]
    else if which == .wrongReturn then [("out", ty no)] else [("out", ty (v "s"))]
  let ret (names : List String) : S := .ret (.const .unit) (names.map own)
  let workerBody : S := match which with
    | .forward | .cycle =>
      .erasedCall ["output"] (c.declared (if which == .cycle then "worker" else "relay") [v "x", v "s"])
        [own "input"] (ret ["output"])
    | .borrow | .borrowedAlias => c.validate "x" (v "s") "input" "valid" (ret [])
    | .borrowedSplit => c.split "x" no yes "input" "left" "right" (ret [])
    | .duplicateReturn => ret ["input", "input"]
    | .sharedThenOwned => ret ["other"]
    | _ => ret ["input"]
  let sig : FnSig KTm KTy :=
    { generic := [("x", .ty (asset c.C)), ("s", .ty c.C)] ++
        (if proofArg then [("p", .ty (eq boolTy (v "s") yes))] else [])
      erased := true
      needs := needs, gives }
  let worker := ("worker", sig, if which == .bodyless then none else some workerBody)
  let relay := ("relay", sig, some (ret ["input"]))
  let create (asset deed : String) := c.create yes (refl boolTy yes) asset deed
  let returned := gives.map fun e => e.1
  let operand := if borrowed then borrow "whole" else own "whole"
  let stake : KTm := if which == .wrongStake then no else .letE boolTy yes (.bound 0)
  let asset := if which == .wrongAsset then "second asset" else "asset"
  let args := [if which == .wrongArgument then yes else v asset, stake] ++
    (if which == .dependent then [refl boolTy yes]
     else if which == .wrongProof then [Kernel.c "True.intro"] else [])
  let invoke : S → S :=
    if which == .bypass then .erasedCall [] { callee := .fn "worker" } []
    else if which == .address then fun rest =>
      .var "address" (.fnPtr [] [] (.tuple []))
        (.assign (.loc "address") (.use (.fnAddr "worker" [] [])) rest)
    else .erasedCall returned { callee := .fn "worker", indices := args }
      (operand :: if which == .sharedThenOwned then [own "whole"]
        else if twice then [operand] else [])
  let validated := if borrowed || which == .useAfterMove then "whole" else "out"
  let mainBody := seq ([create "asset" (if which == .forward then "all" else "whole")] ++
    (if which == .wrongAsset then [create "second asset" "wrong"]
     else if which == .forward then [c.split "asset" no yes "all" "kept" "whole"] else []) ++
    [invoke] ++
    (if which == .forward then
      [c.join "asset" no yes "kept" "out" "joined",
       c.validate "asset" (join c.C c.W no yes) "joined" "result validity"]
     else if which == .bypass || which == .address then []
     else [c.validate asset yes validated "result validity"]))
  { base with
    fns := [("main", mainSig)]
    bodies := [("main", mainBody)]
    erasedFns := (if which == .forward then [relay] else []) ++ [worker] }

/-- `GenericLitmus.runtimeDeedProgram`: `main` calls the runtime function
`forward(number: u32; owned: Deed(x, ())) -> (u32; Deed(x, ()))`. The
model writes the call as a `runtimeCall` deed step and the callee's
contract as a `deedContract`; here they are a call and a signature.

Two of the model's nine cases are not here. `erasedReturn` plants the
model's erased return form in a runtime function, and chapter 13 has one
`return`. `entry` gives the program's entry a deed contract, which no rule
of chapter 13 concerns. -/
def runtimeProgram (base : Program) (test : RuntimeDeedCase) : Program :=
  let c : At := { C := Kernel.c "PUnit" [1], W := unitCharter }
  let star := Kernel.c "PUnit.unit" [1]
  let u32 : Ty := .int 32 false false
  let deedTy : KTy := deed c.C c.W (v "x") star
  let forward : FnSig KTm KTy :=
    { generic := [("x", .ty (asset c.C))]
      params := [("number", .val, u32)]
      needs := [{ name := "owned", ty := deedTy, perm := true }]
      ret := .owned u32
      gives := [("out", deedTy)] }
  let forwardBody : S := .ret (.copy (.loc "number")) [own "owned"]
  let create := c.create star (refl c.C star)
  let setup := [create "asset" "deed"] ++
    if test == .wrongAsset then [create "other asset" "other deed"] else []
  let asset := if test == .wrongAsset then "other asset" else "asset"
  let input : Arg KTm KTy :=
    .val (.const (if test == .wrongRuntimeArgument then .bool true else .int 42 32 false false))
  let target : Target KTm KTy := { callee := .fn "forward", indices := [v asset] }
  let call : S → S := match test with
    | .address => .assign (.loc "answer") (.use (.fnAddr "forward" [] []))
    | .untyped => .assign (.loc "answer") (.call { callee := .fn "forward" } [input] [] [] [])
    | .erased => .erasedCall ["forwarded"] target [own "deed"]
    | _ => .assign (.loc "answer") (.call target [input] [own "deed"] ["forwarded"] [])
  let inspect := match test with
    | .correct => [c.validate "asset" star "forwarded" "valid"]
    | .useAfterMove => [c.validate "asset" star "deed" "invalid reuse"]
    | _ => []
  let outputType : Ty := if test == .address then .fnPtr [.val] [u32] u32 else u32
  let last : S :=
    if test == .address then finish else .ret (.copy (.loc "answer")) []
  let mainBody := (setup ++ [.var "answer" outputType, call] ++ inspect).foldr (· ·) last
  { base with
    fns := [("main", mainSig), ("forward", forward)]
    bodies := [("main", mainBody), ("forward", forwardBody)] }

def runtimeCases : List (String × RuntimeDeedCase) :=
  [("correct", .correct), ("wrongAsset", .wrongAsset), ("useAfterMove", .useAfterMove),
   ("untyped", .untyped), ("erased", .erased), ("address", .address),
   ("wrongRuntimeArgument", .wrongRuntimeArgument)]

/-- `GenericLitmus.deedResultProgram`: the steps `make` and `validate`
give logical values with their deeds and proofs.

`untypedReturn` is not here: it plants the model's erased return form in
`main`, and chapter 13 has one `return`. -/
def resultProgram (base : Program) (which : DeedResultCase) : Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let no := Kernel.c "Bool.false"
  let ret (gs : List (LArg KTm KTy)) : S := .ret (.const .unit) gs
  let createsProof :=
    [DeedResultCase.validate, .wrongProof, .missingProof, .malformedDomain].contains which
  let wrong := which == .wrongAsset
  -- `make<; s, h: @valid(s)>() -> (at: Asset, out: Deed(at, s))`
  let make : FnSig KTm KTy :=
    { generic := [("s", .ty boolTy), ("h", .ty (eq boolTy (v "s") (v "s")))]
      erased := true
      needs := []
      gives := [("at", .ty (asset c.C)), ("out", deed c.C c.W (v "at") (v "s"))] }
  let makeBody : S :=
    c.create (v "s") (v "h") "asset" "deed"
      ((if wrong then c.create (v "s") (v "h") "other asset" "other deed" else id)
        (ret [.term (v (if wrong then "other asset" else "asset")), own "deed"]))
  -- `validate<; x, s>(&borrowed: Deed(x, s)) -> (value: bool, proof: @valid(value))`
  let validate : FnSig KTm KTy :=
    { generic := [("x", .ty (asset c.C)), ("s", .ty boolTy)]
      erased := true
      needs := [{ name := "borrowed", mode := .shr, ty := deed c.C c.W (v "x") (v "s"), perm := true }]
      gives := [("value", .ty boolTy),
        ("proof", .ty (if which == .malformedDomain then .bound 100
                       else eq boolTy (v "value") (v "value")))] }
  let validateBody : S :=
    c.validate "x" (v "s") "borrowed" "valid"
      (if which == .missingProof then ret []
       else ret [.term (if which == .wrongProof then no else v "s"), .term (v "valid")])
  let callMake (asset deed : String) : S → S :=
    .erasedCall [asset, deed] (c.declared "make" [yes, refl boolTy yes]) []
  let makeFirst := callMake "first asset" (if which == .reusedName then "first asset" else "first")
  let run : List (S → S) :=
    if createsProof then
      [makeFirst,
       .erasedCall ["value", "its proof"] (c.declared "validate" [v "first asset", yes]) [borrow "first"],
       c.create (v "value") (v "its proof") "second asset" "second",
       c.validate "first asset" yes "first" "still live"]
    else if which == .separateAssets then
      [makeFirst, callMake "second asset" "second",
       c.join "first asset" yes yes "first" "second" "merged"]
    else [makeFirst, c.validate "first asset" yes "first" "valid"]
  { base with
    fns := [("main", mainSig)]
    bodies := [("main", seq run)]
    erasedFns := [("make", make, some makeBody)] ++
      if createsProof then [("validate", validate, some validateBody)] else [] }

def resultCases : List (String × DeedResultCase) :=
  [("create", .create), ("validate", .validate), ("wrongAsset", .wrongAsset),
   ("separateAssets", .separateAssets), ("wrongProof", .wrongProof),
   ("missingProof", .missingProof), ("reusedName", .reusedName),
   ("malformedDomain", .malformedDomain)]

/-- `GenericLitmus.deedTransferProgram`: the model's `transfer` deed step
with index equalities is `cast` on a deed (`perm.index-eq`). Where the
model's form leaves an equality out and falls back on reflexivity, the
proof written here is `refl`. -/
def transferProgram (base : Program) (which : DeedTransferCase) : Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let loc := asset c.C
  let borrowed := which == .borrowed
  let cast (x a y b : KTm) (deed : String) (pa ps : KTm) (out : String) : S → S :=
    .erasedCall [out] (c.rule "cast" [x, a, y, b]) [own deed, .term pa, .term ps]
  -- `transfer<; x1, x2, e: @(x1 === x2), s1, s2, es: @(s1 === s2)>(input: Deed(x1, s1)) -> Deed(x2, s2)`
  let helper : FnSig KTm KTy :=
    { generic := [("x1", .ty loc), ("x2", .ty loc), ("e", .ty (eq loc (v "x1") (v "x2"))),
        ("s1", .ty boolTy), ("s2", .ty boolTy), ("es", .ty (eq boolTy (v "s1") (v "s2")))]
      erased := true
      needs := [{ name := "input", mode := if borrowed then .shr else .val
                  ty := deed c.C c.W (v "x1") (v "s1"), perm := true }]
      gives := [("out", deed c.C c.W (v "x2") (v "s2"))] }
  let helperBody : S :=
    cast (v "x1") (v "s1") (v "x2") (v "s2") "input"
      (if which == .missingAssetEquality then refl loc (v "x1") else v "e")
      (if which == .wrongStakeProof then v "e" else v "es") "moved"
      ((if which == .moved then c.validate "x1" (v "s1") "input" "stale" else id)
        (.ret (.const .unit) [own "moved"]))
  let a := v "asset"
  let run : List (S → S) :=
    [c.create yes (refl boolTy yes) "asset" "deed",
     .erasedCall ["output"] (c.declared "transfer" [a, a, refl loc a, yes, yes, refl boolTy yes])
       [if borrowed then borrow "deed" else own "deed"],
     cast a yes a yes "output" (refl loc a) (refl boolTy yes) "renamed",
     c.validate "asset" yes "renamed" "valid"]
  { base with
    fns := [("main", mainSig)]
    bodies := [("main", seq run)]
    erasedFns := [("transfer", helper, some helperBody)] }

def transferCases : List (String × DeedTransferCase) :=
  [("correct", .correct), ("missingAssetEquality", .missingAssetEquality),
   ("wrongStakeProof", .wrongStakeProof), ("borrowed", .borrowed), ("moved", .moved)]

/-- `GenericLitmus.deedRecordProgram`: the model's local record of deeds,
built with `declare`, `put`, `take`, `pack`, `unpack` and `move` deed
steps. In chapter 13 it is a local of a struct type whose one field is a
permission, `struct Holder<; x> { owned: Deed(x, true) }`, and the same
statements are `var` with `unpack`, `put`, `take`, `pack`, `unpack`, and an
assignment of `move`. `Holder` declares no cleanup, but it holds a
permission, so it is not plain: where the model lets a holder go, the
translation unpacks it and takes the deed out first, as the drop of its
fields does (`core.check.end`).

One case is not statement for statement. `reusedAfterMove` has the model
`unpack` the record after moving it, which the model rejects. In chapter 13
`unpack` of a moved-out local opens it as a destination
(`core.check.unpack`), so that statement alone is no mistake; the case
here takes the field of the moved record instead, which is the use the
model's case stands for. -/
def recordProgram (base : Program) (which : DeedRecordCase) : Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let no := Kernel.c "Bool.false"
  let holderTy : Ty := .named "Holder" [] [v "first"]
  let owned (record : String) : Place KTm KTy := .field (.loc record) "owned"
  let declare (record : String) : S → S := fun rest =>
    .var record holderTy (.unpack (.loc record) rest)
  let setup : List (S → S) :=
    [c.create yes (refl boolTy yes) "first" "original",
     c.create no (refl boolTy no) "second" "different",
     declare "holder"]
  let put (deed : String) : S → S := .put (owned "holder") deed
  let take (deed : String) : S → S := .take deed (owned "holder")
  let pack : S → S := .pack (.loc "holder") []
  let move (target : String) : S → S := fun rest =>
    .var target holderTy (.assign (.loc target) (.use (.move (.loc "holder"))) rest)
  let operations : List (S → S) := match which with
    | .stale => [put "different", pack]
    | .empty => [pack]
    | .filled => [put "different", put "original"]
    | .alreadyTaken => [put "original", take "first take", take "second take"]
    | .packed => [put "original", pack, take "first take"]
    | .moved =>
      [put "original", pack, move "forwarded", .unpack (.loc "forwarded"),
       .take "restored" (owned "forwarded"),
       c.validate "first" yes "restored" "valid",
       c.create yes (v "valid") "third" "third deed"]
    | .reusedAfterMove => [put "original", pack, move "forwarded", take "stale"]
    | .movedWhileOpen => [put "original", move "forwarded"]
    | .moveIntoUsedBinding => [put "original", pack, move "different"]
    | .localArms | .escaped => []
    | .correct =>
      [put "different", take "actual", c.validate "second" no "actual" "valid",
       c.create no (v "valid") "third" "third deed",
       put "original", pack, .unpack (.loc "holder"), take "restored"]
  let body : S :=
    if which == .localArms || which == .escaped then
      let arm : S := (setup ++ [put "original", pack, .unpack (.loc "holder"), take "let go",
        .endE "holder"]).foldr (· ·) (.jump "after" [])
      .join "after" [] []
        ((if which == .escaped then .unpack (.loc "holder") else id) finish)
        (.case (.const (.bool true)) "which" [("true", none, arm), ("false", none, arm)])
    else seq (setup ++ operations)
  { base with
    structs := [{ name := "Holder", indices := ["x"], plain := true
                  fields := [("owned", .logical (deed c.C c.W (v "x") yes))] }]
    fns := [("main", mainSig)]
    bodies := [("main", body)] }

def recordCases : List (String × DeedRecordCase) :=
  [("correct", .correct), ("stale", .stale), ("empty", .empty), ("filled", .filled),
   ("alreadyTaken", .alreadyTaken), ("packed", .packed), ("localArms", .localArms),
   ("escaped", .escaped), ("moved", .moved), ("reusedAfterMove", .reusedAfterMove),
   ("movedWhileOpen", .movedWhileOpen), ("moveIntoUsedBinding", .moveIntoUsedBinding)]

/-- `GenericLitmus.exclusiveRecordFieldCases`, in its order: loans of the
deed fields of a packed local record. The model's `borrow`, `borrowMut` and
`release` deed steps are `hold x = & p`, `hold x = &mut p` and `release x`
(`core.check.hold`). -/
def fieldLoanPrograms (base : Program) : List Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let pairTy : Ty := .named "Record" [] [v "first", v "second"]
  let field (f : String) : Place KTm KTy := .field (.loc "record") f
  let create (asset deed : String) := c.create yes (refl boolTy yes) asset deed
  let setup : List (S → S) :=
    [create "first" "left", create "second" "right",
     fun rest => .var "record" pairTy (.unpack (.loc "record") rest),
     .put (field "left") "left", .put (field "right") "right", .pack (.loc "record") []]
  let left : S → S := .hold "exclusive left" true (field "left") []
  let right : S → S := .hold "exclusive right" true (field "right") []
  let shared : S → S := .hold "shared left" false (field "left") []
  let closeLeft : S → S := .release "exclusive left" []
  let closeShared : S → S := .release "shared left" []
  let program (rest : List (S → S)) : Program :=
    { base with
      structs := [{ name := "Record", indices := ["x", "y"], plain := true
                    fields := [("left", .logical (deed c.C c.W (v "x") yes)),
                               ("right", .logical (deed c.C c.W (v "y") yes))] }]
      fns := [("main", mainSig)]
      bodies := [("main", seq (setup ++ rest))] }
  [program [left, right, closeLeft, shared, closeShared, .release "exclusive right" [],
      .unpack (.loc "record"), .take "returned" (field "left"),
      c.validate "first" yes "returned" "valid", .take "let go" (field "right")],
   program [shared, left, closeLeft, closeShared],
   program [left, shared, closeShared, closeLeft],
   program [left, .hold "overlapping" true (field "left") [], .release "overlapping" [], closeLeft],
   program [left, .unpack (.loc "record"), closeLeft],
   program [left]]

/-- `GenericLitmus.runtimeDeedResultProgram`: the runtime function
`forward(number: u32; borrowed: Deed(x, s)) -> (u32; value: bool, proof: @valid(value), out: Deed(x, value))`
returns data, a logical value, its proof and a deed. The model's
`runtimeReturn` deed step is `return`. -/
def runtimeResultProgram (base : Program) (which : RuntimeDeedResultCase) : Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let no := Kernel.c "Bool.false"
  let u32 : Ty := .int 32 false false
  let make : FnSig KTm KTy :=
    { generic := [("s", .ty boolTy), ("h", .ty (eq boolTy (v "s") (v "s")))]
      erased := true
      needs := []
      gives := [("at", .ty (asset c.C)), ("out", deed c.C c.W (v "at") (v "s"))] }
  let makeBody : S :=
    c.create (v "s") (v "h") "asset" "deed" (.ret (.const .unit) [.term (v "asset"), own "deed"])
  let forward : FnSig KTm KTy :=
    { generic := [("x", .ty (asset c.C)), ("s", .ty boolTy)]
      params := [("number", .val, u32)]
      needs := [{ name := "borrowed", ty := deed c.C c.W (v "x") (v "s"), perm := true }]
      ret := .owned u32
      gives := [("value", .ty boolTy), ("proof", .ty (eq boolTy (v "value") (v "value"))),
        ("out", deed c.C c.W (v "x") (v "value"))] }
  let data : Operand KTm KTy :=
    if which == .wrongData then .const (.bool true) else .copy (.loc "number")
  let forwardBody : S :=
    c.validate "x" (v "s") "borrowed" "valid"
      (if which == .missingProof then .ret data [own "borrowed"]
       else .ret data [.term (v "s"),
         .term (if which == .wrongProof then refl boolTy no else v "valid"), own "borrowed"])
  let run : List (S → S) :=
    [.erasedCall ["loc", "first"] (c.declared "make" [yes, refl boolTy yes]) [],
     .var "answer" u32,
     .assign (.loc "answer")
       (.call { callee := .fn "forward", indices := [v "loc", yes] }
         [.val (.const (.int 42 32 false false))] [own "first"] ["value", "valid", "returned"] []),
     c.create (v "value") (v "valid") "next loc" "next",
     c.validate "loc" (v "value") "returned" "still valid"]
  { base with
    fns := [("main", mainSig), ("forward", forward)]
    bodies := [("main", run.foldr (· ·) (.ret (.copy (.loc "answer")) [])), ("forward", forwardBody)]
    erasedFns := [("make", make, some makeBody)] }

def runtimeResultCases : List (String × RuntimeDeedResultCase) :=
  [("correct", .correct), ("wrongProof", .wrongProof), ("missingProof", .missingProof),
   ("wrongData", .wrongData)]

/-- `GenericLitmus.recordCallProgram` with a `u32` payload: a call moves a
linear record `Wrapped { number: u32 }` and, with it, the deed that the
caller keeps in a local record of deeds. As in `recordProgram`, the local
record of deeds is a local of the struct type
`struct Fields<; x, s> { permission: Deed(x, s) }`, and the model's
`runtimeCall` and `runtimeReturn` deed steps are a call and `return`.

With `genericPayload` the record is `Wrapped<T> { number: T }` and the
function is `forward<T>`, called at `u32`. -/
def recordCallProgram (base : Program) (which : RecordCallCase) (genericPayload := false) :
    Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let no := Kernel.c "Bool.false"
  let u32 : Ty := .int 32 false false
  let wrappedAt (payload : Ty) : Ty := .named "Wrapped" (if genericPayload then [payload] else []) []
  let wrapped : Ty := wrappedAt u32
  let formal : Ty := wrappedAt (.param "T")
  let typeParams : List TyParam := if genericPayload then [{ name := "T" }] else []
  let fieldsTy (x s : KTm) : Ty := .named "Fields" [] [x, s]
  let permission (record : String) : Place KTm KTy := .field (.loc record) "permission"
  let declare (record : String) (x s : KTm) : S → S := fun rest =>
    .var record (fieldsTy x s) (.unpack (.loc record) rest)
  let make : FnSig KTm KTy :=
    { generic := [("s", .ty boolTy), ("h", .ty (eq boolTy (v "s") (v "s")))]
      erased := true
      needs := []
      gives := [("at", .ty (asset c.C)), ("out", deed c.C c.W (v "at") (v "s"))] }
  let makeBody : S :=
    c.create (v "s") (v "h") "asset" "deed" (.ret (.const .unit) [.term (v "asset"), own "deed"])
  let forward : FnSig KTm KTy :=
    { typeParams
      generic := [("x", .ty (asset c.C)), ("s", .ty boolTy)]
      params := [("value", .val, formal)]
      needs := [{ name := "borrowed", ty := deed c.C c.W (v "x") (v "s"), perm := true }]
      ret := .owned formal
      gives := [("r", .ty (asset c.C)), ("out", deed c.C c.W (v "r") (v "s"))] }
  let forwardBody : S := .ret (.move (.loc "value")) [.term (v "x"), own "borrowed"]
  let run : List (S → S) :=
    [.erasedCall ["asset", "first"] (c.declared "make" [yes, refl boolTy yes]) [],
     .var "initial" wrapped, .unpack (.loc "initial"),
     .assign (.field (.loc "initial") "number") (.use (.const (.int 42 32 false false))),
     .pack (.loc "initial") [],
     declare "initial fields" (v "asset") yes,
     .put (permission "initial fields") "first", .pack (.loc "initial fields") [],
     .unpack (.loc "initial fields"), .take "passed" (permission "initial fields"),
     .var "result" (if which == .wrongPayload then wrappedAt (.int 32 true false) else wrapped),
     .assign (.loc "result")
       (.call { callee := .fn "forward", types := if genericPayload then [u32] else []
                indices := [v "asset", yes] }
         [.val (.move (.loc "initial"))] (if which == .omittedDeed then [] else [own "passed"])
         ["result asset", "returned"] []),
     declare "result fields" (v "result asset") (if which == .wrongStake then no else yes),
     .put (permission "result fields") "returned", .pack (.loc "result fields") [],
     .destruct (.loc "result"), .unpack (.loc "result fields"),
     .take "recovered" (permission "result fields"),
     c.validate "result asset" yes "recovered" "valid"]
  { base with
    structs := [{ name := "Wrapped", typeParams
                  fields := [("number", if genericPayload then .param "T" else u32)] },
                { name := "Fields", indices := ["x", "s"], plain := true
                  fields := [("permission", .logical (deed c.C c.W (v "x") (v "s")))] }]
    fns := [("main", mainSig), ("forward", forward)]
    bodies := [("main", run.foldr (· ·)
                 (.ret (if which == .wrongPayload then .const (.int 42 32 false false)
                        else .copy (.field (.loc "result") "number")) [])),
               ("forward", forwardBody)]
    erasedFns := [("make", make, some makeBody)] }

def recordCallCases : List (String × RecordCallCase × Bool) :=
  [("correct", .correct, false), ("omittedDeed", .omittedDeed, false),
   ("wrongStake", .wrongStake, false), ("generic correct", .correct, true),
   ("generic wrongPayload", .wrongPayload, true)]

/-- The one-point charter as a type argument, with its implementation of
`Charter`. -/
private def unitCarrier : Ty := .logical (.ty (Kernel.c "PUnit" [1]))
private def unitImpl : Impl :=
  { ty := unitCarrier, trait := "Charter", witness := unitCharter }
/-- The rules at the type parameter `R: Charter`: the charter is `R`'s model
(`core.check.trait`). -/
private def atR : At := { C := v (modelName "R"), W := v (dictName "R" "Charter") }
private def charterParam : List TyParam := [{ name := "R", bounds := ["Charter"] }]

/-- `GenericLitmus.runtimeDeedInstanceProgram`: the generic function
`forward<R: Charter; x: Asset<R>, s: R>(number: u32; owned: Deed<R>(x, s)) -> (u32; out: Deed<R>(x, s))`
called at the one-point charter. The model's `runtimeCallInstance` deed
step is a call with a type argument. In `untyped` the call has no logical
arguments, and in `erased` a `step` names the runtime function. -/
def instanceProgram (base : Program) (test : RuntimeDeedInstanceCase) : Program :=
  let c : At := { C := Kernel.c "PUnit" [1], W := unitCharter }
  let star := Kernel.c "PUnit.unit" [1]
  let u32 : Ty := .int 32 false false
  let owned := deed atR.C atR.W (v "x") (v "s")
  let forward : FnSig KTm KTy :=
    { typeParams := charterParam
      generic := [("x", .ty (asset atR.C)), ("s", .ty atR.C)]
      params := [("number", .val, u32)]
      needs := [{ name := "owned", ty := owned, perm := true }]
      ret := .owned u32
      gives := [("out", owned)] }
  let first := c.create star (refl c.C star) "asset" "deed"
  let setup := if test == .wrongAsset then
    [first, c.create star (refl c.C star) "other asset" "other deed"] else [first]
  let latest := if test == .wrongAsset then "other asset" else "asset"
  let target : Target KTm KTy :=
    { callee := .fn "forward", types := [if test == .missingWitness then .bool else unitCarrier]
      indices := [v latest, star] }
  let input : List (Arg KTm KTy) := [.val (.const (.int 42 32 false false))]
  let call : S → S := match test with
    | .untyped => .assign (.loc "answer") (.call { target with indices := [] } input [] [] [])
    | .erased => .erasedCall ["forwarded"] target [own "deed"]
    | _ => .assign (.loc "answer") (.call target input [own "deed"] ["forwarded"] [])
  let inspect : List (S → S) := match test with
    | .correct => [c.validate "asset" star "forwarded" "valid"]
    | .useAfterMove => [c.validate "asset" star "deed" "invalid reuse"]
    | _ => []
  let body := (setup ++ [.var "answer" u32, call] ++ inspect).foldr (· ·)
    (.ret (.copy (.loc "answer")) [])
  { base with
    impls := [unitImpl]
    fns := [("main", mainSig), ("forward", forward)]
    bodies := [("main", body), ("forward", .ret (.copy (.loc "number")) [own "owned"])] }

def instanceCases : List (String × RuntimeDeedInstanceCase) :=
  [("correct", .correct), ("wrongAsset", .wrongAsset), ("useAfterMove", .useAfterMove),
   ("untyped", .untyped), ("erased", .erased), ("missingWitness", .missingWitness)]

/-- `GenericLitmus.recordCarrierProgram`: the linear record
`WrappedCarrier<R: Charter> { value: u32 }` moves through
`forward<R: Charter>` with a deed of the charter `R`, and in two cases
with a proof of `True`. In `missingWitness` the record's type is written at
`bool`, which does not implement `Charter`. -/
def carrierProgram (base : Program) (test : RecordCarrierCase) : Program :=
  let c : At := { C := Kernel.c "PUnit" [1], W := unitCharter }
  let star := Kernel.c "PUnit.unit" [1]
  let u32 : Ty := .int 32 false false
  let withProof := test == .withProof || test == .wrongProof
  let wrapped (charter : Ty) : Ty := .named "WrappedCarrier" [charter] []
  let formal := wrapped (.param "R")
  let owned := deed atR.C atR.W (v "x") (v "s")
  let forward : FnSig KTm KTy :=
    { typeParams := charterParam
      generic := [("x", .ty (asset atR.C)), ("s", .ty atR.C)]
      params := [("record", .val, formal)]
      needs := [{ name := "owned", ty := owned, perm := true }]
      ret := .owned formal
      gives := (if withProof then [("proof", .ty (Kernel.c "True"))] else []) ++ [("out", owned)] }
  let forwardBody : S :=
    .ret (.move (.loc "record"))
      ((if withProof then
          [.term (Kernel.c (if test == .wrongProof then "False" else "True.intro"))] else []) ++
        [own "owned"])
  let holder (x : String) : Ty := .named "Fields" [] [v x]
  let permission (record : String) : Place KTm KTy := .field (.loc record) "permission"
  let declare (record x : String) : S → S := fun rest =>
    .var record (holder x) (.unpack (.loc record) rest)
  let input (charter : Ty) : List (S → S) :=
    [.var "input" (wrapped charter), .unpack (.loc "input"),
     .assign (.field (.loc "input") "value") (.use (.const (.int 42 32 false false))),
     .pack (.loc "input") []]
  let setup : List (S → S) :=
    [c.create star (refl c.C star) "asset" "deed"] ++ input unitCarrier ++
    [declare "in fields" "asset", .put (permission "in fields") "deed",
     .pack (.loc "in fields") [], .unpack (.loc "in fields"),
     .take "passed" (permission "in fields"),
     .var "output" (wrapped unitCarrier),
     .assign (.loc "output")
       (.call { callee := .fn "forward", types := [unitCarrier], indices := [v "asset", star] }
         [.val (.move (.loc "input"))] [own "passed"]
         (if withProof then ["proof", "returned"] else ["returned"]) [])]
  let other : List (S → S) := if test == .wrongAsset then
    [c.create star (refl c.C star) "other asset" "other deed"] else []
  let expected := if test == .wrongAsset then "other asset" else "asset"
  let finish : List (S → S) :=
    [declare "out fields" expected, .put (permission "out fields") "returned",
     .pack (.loc "out fields") [], .destruct (.loc "output"), .unpack (.loc "out fields"),
     .take "recovered" (permission "out fields"),
     c.validate expected star "recovered" "valid"]
  let body : S :=
    if test == .missingWitness then
      (input .bool ++ [(.destruct (.loc "input") : S → S)]).foldr (· ·)
        (.ret (.copy (.field (.loc "input") "value")) [])
    else (setup ++ other ++ finish).foldr (· ·) (.ret (.copy (.field (.loc "output") "value")) [])
  { base with
    impls := [unitImpl]
    structs := [{ name := "WrappedCarrier", typeParams := charterParam, fields := [("value", u32)] },
                { name := "Fields", indices := ["x"], plain := true
                  fields := [("permission", .logical (deed c.C c.W (v "x") star))] }]
    fns := [("main", mainSig), ("forward", forward)]
    bodies := [("main", body), ("forward", forwardBody)] }

def carrierCases : List (String × RecordCarrierCase) :=
  [("correct", .correct), ("missingWitness", .missingWitness), ("wrongAsset", .wrongAsset),
   ("withProof", .withProof), ("wrongProof", .wrongProof)]

/-- `GenericLitmus.sharedRecordProgram`: `inspect<R: Charter>` reads a
record by `&` with the deed its owner keeps in a local record of deeds,
lent by `&`. The model's `borrow` and `release` deed steps on the field are
`hold x = & fields.permission` and `release x`, a use of the loan is the
logical argument `& x`, and the model's `case`, `loop`, `break` and
`continue` are the chapter's, with a join after a `case` whose arms go
on. No loop here carries a value, so no loop has parameters.

`matchedRelease` is not in `sharedCases`. Both arms of its `case` release
a hold made before it and go on to one join. The relation takes the holds
at a jump to be those at the `join` statement (reading 15 of
`issues/core-relations-readings.md`), so the program is rejected here and
accepted by the model. In it and in `asymmetricRelease` the model writes
`output` after the `case`; here it is written before the hold, so that the
join lists a whole place. -/
def sharedProgram (base : Program) (test : RecordBorrowCase) : Program :=
  let c : At := { C := Kernel.c "PUnit" [1], W := unitCharter }
  let star := Kernel.c "PUnit.unit" [1]
  let u32 : Ty := .int 32 false false
  let number : Operand KTm KTy := .const (.int 42 32 false false)
  let wrapped (charter : Ty) : Ty := .named "WrappedCarrier" [charter] []
  let inspect : FnSig KTm KTy :=
    { typeParams := charterParam
      generic := [("x", .ty (asset atR.C)), ("s", .ty atR.C)]
      params := [("record", .shr, wrapped (.param "R"))]
      needs := [{ name := "owned", mode := .shr, ty := deed atR.C atR.W (v "x") (v "s"), perm := true }]
      ret := .owned u32 }
  let inspectBody : S :=
    (if test == .badCallee then
        .erasedCall ["stolen"] (atR.rule "cast" [v "x", v "s", v "x", v "s"])
          [own "owned", .term (refl (asset atR.C) (v "x")), .term (refl atR.C (v "s"))]
      else atR.validate "x" (v "s") "owned" "valid")
      (.ret (.copy (.field (.loc "record") "value")) [])
  let permission : Place KTm KTy := .field (.loc "fields") "permission"
  let start : List (S → S) :=
    [c.create star (refl c.C star) "asset" "deed",
     .var "input" (wrapped unitCarrier), .unpack (.loc "input"),
     .assign (.field (.loc "input") "value") (.use number), .pack (.loc "input") [],
     fun rest => .var "fields" (.named "Fields" [] [v "asset"]) (.unpack (.loc "fields") rest),
     .put permission "deed", .pack (.loc "fields") []]
  let loan (name : String) : LArg KTm KTy := .place (.loc name) false
  let read (deed : LArg KTm KTy) (record := "input") : S → S :=
    .assign (.loc "output")
      (.call { callee := .fn "inspect", types := [unitCarrier], indices := [v "asset", star] }
        [.shr (.loc record)] [deed] [] [])
  let hold (name : String) : S → S := .hold name false permission []
  let release (name : String) : S → S := .release name []
  let validate (name : String) : S → S :=
    .erasedCall [name ++ " validity"] (c.rule "validate" [v "asset", star]) [loan name]
  let output : S → S := .var "output" u32
  let constant : S → S := .assign (.loc "output") (.use number)
  let arms (yes no : S) : S :=
    .case (.const (.bool true)) "which" [("true", none, yes), ("false", none, no)]
  let on (steps : List (S → S)) (last : S := .jump "after" []) : S := steps.foldr (· ·) last
  -- `output` is written on a path to the join, so the join lists it.
  let choose (yes no : S) : S → S := fun rest =>
    .join "after" [("output", "merged")] [] rest (arms yes no)
  let loop (body : S) : S → S := .loop "again" [] [] [] [] [] body
  let moveOwner : List (S → S) := if test == .heldMove then [.destruct (.loc "input")] else []
  let readRecord : List (S → S) := match test with
    | .straight | .badCallee =>
      [.unpack (.loc "fields"), .take "loan" permission, output, read (borrow "loan"),
       .put permission "loan", .pack (.loc "fields") []]
    | .branch | .escapeArm =>
      [output, choose
        (on ([hold "loan", read (loan "loan")] ++ if test == .branch then [release "loan"] else []))
        (on [constant])]
    | .loop | .escapeLoop =>
      [output, loop (arms
        (on [hold "exit", validate "exit", release "exit"] (.break "again" []))
        (on ([hold "next", validate "next"] ++ if test == .loop then [release "next"] else [])
          (.continue "again" []))),
       constant]
    | .active =>
      [output, hold "first", hold "second", read (loan "first"), release "first",
       .unpack (.loc "fields"), .pack (.loc "fields") [], release "second"]
    | .consumeLoan =>
      [output, hold "loan", read (loan "loan"),
       .erasedCall ["stolen"] (c.rule "cast" [v "asset", star, v "asset", star])
         [own "loan", .term (refl (asset c.C) (v "asset")), .term (refl c.C star)],
       release "loan"]
    | .named | .heldMove =>
      [output, choose
        (on ([.hold "view" false (.loc "input") [], hold "loan", read (loan "loan") "view",
              release "loan"] ++ moveOwner ++ [release "view"]))
        (on ([constant] ++ moveOwner))]
    | .earlyRelease =>
      [output, hold "loan", choose
        (on [validate "loan", release "loan", .destruct (.loc "input"),
             .unpack (.loc "fields"), .take "let go" permission] (.ret number []))
        (on [validate "loan", constant]),
       release "loan"]
    | .abortLoan =>
      [output, hold "loan", choose (Deeds.abortCall "ab") (on [validate "loan", constant]), release "loan"]
    | .matchedRelease | .asymmetricRelease =>
      [output, constant, hold "loan", choose (on [release "loan"])
        (on (if test == .matchedRelease then [release "loan"] else []))]
    | .jumpRelease =>
      [output, loop (hold "loan" (arms
        (on [release "loan"] (.break "again" []))
        (on [release "loan"] (.continue "again" [])))),
       constant]
  let finish : List (S → S) :=
    (if test == .heldMove then [] else [.destruct (.loc "input")]) ++
    [.unpack (.loc "fields"), .take "recovered" permission,
     c.validate "asset" star "recovered" "still valid"]
  { base with
    impls := [unitImpl]
    structs := [{ name := "WrappedCarrier", typeParams := charterParam, fields := [("value", u32)] },
                { name := "Fields", indices := ["x"], plain := true
                  fields := [("permission", .logical (deed c.C c.W (v "x") star))] },
                Deeds.abortDecl]
    -- The abort borrows `std`'s root `Abort` (RFC 0080 D24).
    fns := [("main", if test == .abortLoan then
                { mainSig with params := mainSig.params ++ [("ab", .shr, Deeds.abortTy)] }
              else mainSig), ("inspect", inspect), ("abort", Deeds.abortSig)]
    bodies := [("main", (start ++ readRecord ++ finish).foldr (· ·) (.ret (.copy (.loc "output")) [])),
               ("inspect", inspectBody)] }

def sharedCases : List (String × RecordBorrowCase) :=
  [("straight", .straight), ("badCallee", .badCallee), ("branch", .branch), ("loop", .loop),
   ("active", .active), ("escapeArm", .escapeArm), ("escapeLoop", .escapeLoop),
   ("consumeLoan", .consumeLoan), ("named", .named), ("heldMove", .heldMove),
   ("earlyRelease", .earlyRelease),
   ("asymmetricRelease", .asymmetricRelease), ("jumpRelease", .jumpRelease),
   ("abortLoan", .abortLoan)]

/-- `GenericLitmus.genericDeedCallProgram`: the permission step
`make<R: Charter; s: R, h: @valid(s)>() -> (at: Asset<R>, out: Deed<R>(at, s))`
has a body, and in two cases a second step `relay` calls it, or itself, at
its own type parameter. `main` calls one of them at `bool`. -/
def genericCallProgram (base : Program) (which : GenericDeedCallCase) : Program :=
  let c : At := { C := boolTy, W := boolCharter }
  let yes := Kernel.c "Bool.true"
  let sig : FnSig KTm KTy :=
    { typeParams := charterParam
      generic := [("s", .ty atR.C), ("h", .ty (Deeds.valid atR.C atR.W (v "s")))]
      erased := true
      needs := []
      gives := [("at", .ty (asset atR.C)), ("out", deed atR.C atR.W (v "at") (v "s"))] }
  let give : S := .ret (.const .unit) [.term (v "asset"), own "deed"]
  let makeBody : S := atR.create (v "s") (v "h") "asset" "deed" give
  let useRelay := which == .forward || which == .cycle
  let relayBody : S :=
    .erasedCall ["asset", "deed"]
      { callee := .fn (if which == .cycle then "relay" else "make"), types := [.param "R"]
        indices := [v "s", v "h"] } [] give
  let target : Target KTm KTy :=
    { callee := .fn (if useRelay then "relay" else "make")
      types := if which == .wrongArity then [] else if which == .missingCharter then [.tuple []]
        else [.bool]
      indices := if which == .untypedCall then []
        else [yes, if which == .incorrectProof then Kernel.c "True.intro" else refl boolTy yes] }
  let call : S → S := .erasedCall (if which == .untypedCall then [] else ["asset", "deed"]) target []
  let body : S :=
    call ((if which == .untypedCall then id else c.validate "asset" yes "deed" "valid") finish)
  { base with
    impls := [{ ty := .bool, trait := "Charter", witness := c.W }]
    fns := [("main", mainSig)]
    bodies := [("main", body)]
    erasedFns := [("make", sig, some makeBody)] ++
      if useRelay then [("relay", sig, some relayBody)] else [] }

def genericCallCases : List (String × GenericDeedCallCase) :=
  [("create", .create), ("forward", .forward), ("missingCharter", .missingCharter),
   ("incorrectProof", .incorrectProof), ("wrongArity", .wrongArity),
   ("untypedCall", .untypedCall), ("cycle", .cycle)]

def callCases : List (String × DeedCallCase) :=
  [("forward", .forward), ("borrow", .borrow), ("borrowedAlias", .borrowedAlias),
   ("wrongAsset", .wrongAsset), ("wrongStake", .wrongStake), ("wrongArgument", .wrongArgument),
   ("useAfterMove", .useAfterMove), ("duplicateInput", .duplicateInput),
   ("duplicateReturn", .duplicateReturn), ("borrowedReturn", .borrowedReturn),
   ("borrowedSplit", .borrowedSplit), ("bypass", .bypass), ("cycle", .cycle),
   ("bodyless", .bodyless), ("address", .address), ("wrongReturn", .wrongReturn),
   ("dependent", .dependent), ("wrongProof", .wrongProof), ("sharedThenOwned", .sharedThenOwned)]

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

/-- Every program of this file, named by its generator and case. -/
def programs (base : Program) : List (String × Program) :=
  let named {α : Type} (group : String) (cases : List (String × α)) (program : α → Program) :
      List (String × Program) :=
    cases.map fun (name, t) => (s!"{group}, {name}", program t)
  let entry (body : S) : Program := { base with fns := [("main", mainSig)], bodies := [("main", body)] }
  named "deed steps" stepCases (entry ∘ stepProgram) ++
  named "deed pairs" pairCases (entry ∘ pairProgram) ++
  named "deed calls" callCases (callProgram base) ++
  named "runtime deed calls" runtimeCases (runtimeProgram base) ++
  named "deed results" resultCases (resultProgram base) ++
  named "deed transfers" transferCases (transferProgram base) ++
  named "deed records" recordCases (recordProgram base) ++
  (fieldLoanPrograms base).mapIdx (fun i P => (s!"deed field loans, {i}", P)) ++
  named "runtime deed results" runtimeResultCases (runtimeResultProgram base) ++
  named "record calls" recordCallCases (fun t => recordCallProgram base t.1 t.2) ++
  named "generic runtime deed calls" instanceCases (instanceProgram base) ++
  named "records with a generic charter" carrierCases (carrierProgram base) ++
  named "shared record loans" sharedCases (sharedProgram base) ++
  named "generic permission steps" genericCallCases (genericCallProgram base)

end Proverb.CoreSpec.Kernel.DeedLitmus
