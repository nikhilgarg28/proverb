/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on the
programs of `CoreSpec.KernelLitmus`, each against the rule it expects.

  lake env lean --run CoreSpecKernelTests.lean
-/
import Proverb.CoreSpec.Syntax
import Proverb.CoreSpec.Context
import Proverb.CoreSpec.Rules
import Proverb.CoreSpec.Lemmas
import Proverb.CoreSpec.Examples
import Proverb.CoreSpec.Exec
import Proverb.CoreSpec.ExecExamples
import Proverb.CoreSpec.Kernel
import Proverb.CoreSpec.Prim
import Proverb.CoreSpec.Run
import Proverb.CoreSpec.Erase
import Proverb.CoreSpec.Layout
import Proverb.CoreSpec.IRRun
import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.KernelLitmus
import Proverb.CoreSpec.PrimRunLitmus
import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.TraitValueLitmus
import Proverb.CoreSpec.Export
import Proverb.CoreSpec.Print
import Proverb.CoreSpec.TermStore
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

-- A projection can recover its field shape from a fully applied element
-- read. An unapplied bound, unrelated function or missing field cannot.
private def indexedRow (name : String) (args : List KTm) : KTm :=
  let row := Shape.record "Row" (.ofList [("value", .scalar (intTy 32 false))])
  apps (c name) ([.shapeTy row, .var "xs", .nat 0] ++ args)

private def fieldKnown (row : KTm) (field : String) : Bool :=
  match shapeOf [] [] (.field row field) with
  | .ok s => s == Shape.scalar (intTy 32 false)
  | .error _ => false

#guard fieldKnown (indexedRow "List.get" [.var "h"]) "value"
#guard !fieldKnown (indexedRow "List.get" []) "value"
#guard !fieldKnown (indexedRow "List.get" [.var "h"]) "missing"
#guard !fieldKnown (indexedRow "List.modify" [.var "h"]) "value"

-- Float bit conversion has no proof parameter and never changes width.
private def bitsOK (a b : Ty) : Bool :=
  intrinsicOk .floatBits (primSig .floatBits [a] b)

#guard [32, 64].all fun w =>
  bitsOK (.float w) (.int w false false) && bitsOK (.int w false false) (.float w)
#guard !bitsOK (.float 32) (.int 64 false false)
#guard !bitsOK (.int 32 true false) (.float 32)
#guard !bitsOK (.float 64) (.int 64 false true)
#guard !bitsOK (.float 16) (.int 16 false false)
#guard !bitsOK (.float 32) (.float 32)

-- A write through a payload (`core.check.call.part`): a case on the value
-- whose arm for the variant written rebuilds it from the written payload,
-- every other arm rebuilding its variant unchanged; a field of a value
-- with that field replaced is the new value.
private def payloadShape : Shape :=
  let u32s := Shape.scalar (intTy 32 false)
  .enum "Slot" (.ofList [("Empty", .record "Slot::Empty" (.ofList [])),
    ("Full", .record "Slot::Full" (.ofList [("0", u32s)]))])

#guard withPayload payloadShape (.var "p") "Full" (fun x => .setField x "0" (.var "n")) ==
  .cases payloadShape (.var "p") (.lam (.shapeTy payloadShape) (.shapeTy payloadShape)) 1 (.ofList
    [.variant payloadShape "Empty" (.ofList []),
     .lam (.shapeTy (.scalar (intTy 32 false))) (.variant payloadShape "Full" (.ofList [.var "n"]))])
#guard withPayload payloadShape (.var "p") "Empty" id ==
  .cases payloadShape (.var "p") (.lam (.shapeTy payloadShape) (.shapeTy payloadShape)) 1 (.ofList
    [.variant payloadShape "Empty" (.ofList []),
     .lam (.shapeTy (.scalar (intTy 32 false))) (.variant payloadShape "Full" (.ofList [.bound 0]))])
#guard partOf (.setField (.var "r") "0" (.var "n")) (.field "0") == .var "n"
#guard partOf (.setField (.var "r") "1" (.var "n")) (.field "0") == .field (.var "r") "0"

-- Only a length bound by this signature defers automatic root selection.
-- An unbound name must still reach layout validation.
private def lengthSig : FnSig KTm KTy :=
  { generic := [("N", .ty (.const "Nat" []))], ret := .owned .bool }

#guard !Erase.hasOpenLength lengthSig
#guard Erase.hasOpenLength { lengthSig with params := [("xs", .val, .array .bool (.param "N"))] }
#guard !Erase.hasOpenLength { lengthSig with params := [("xs", .val, .array .bool (.lit 3))] }
#guard !Erase.hasOpenLength { lengthSig with params := [("xs", .val, .array .bool (.param "M"))] }
#guard Erase.hasOpenLength
  { lengthSig with ret := .places [(false, .tuple [.array .bool (.param "N")])] }

-- Evidence at a logical type (`core.check.evidence`): the implementation
-- `impl<T> Law for ModelOf<Box<T>>` with `T := u32` is for `Box.model Nat`,
-- never for the model of a `Box` of a parameter in scope that is also `T`.
private def boxModel (t : KTm) : Ty := .logical (.ty (.app (.const "Box.model" []) t))
private def lawProgram (env : Lean.Environment) : Program :=
  let P : Program := { env := env }
  { P with
    traits := [{ name := "Law", interface := .const "Law.interface" [] }]
    impls := [{ name := "law#1", trait := "Law", ty := boxModel (.var "T::model")
                typeParams := [{ name := "T" }], witness := .const "w" [] }]
    scope := [{ name := "T" }] }
run_cmd do
  let P := lawProgram (← Lean.getEnv)
  let at_ (arg : Ty) (t : KTm) := checkEvidence P (.impl "law#1" [arg] [] []) (boxModel t) { trait := "Law" }
  let nat : KTm := .const "Nat" []
  unless at_ (.int 32 false false) nat && at_ (.param "T") (.var "T::model") do
    throwError "evidence at a logical type is rejected"
  if at_ (.int 32 false false) (.var "T::model") || at_ (.param "T") nat then
    throwError "evidence proves a trait at another type's model"

-- Each endpoint has its own kernel-checked bounds proof. Only the relation
-- between the two intervals distinguishes the overlap case.
private def splitRange (lo hi : Nat) : Place KTm KTy :=
  .range (loc "a") (ixc lo) (ixc hi)
    (apps (c "And.intro") [natLe (.nat lo) (.nat hi), natLe (.nat hi) (.nat 4),
      embed (numeralLe lo hi), embed (numeralLe hi 4)])

section
open Proverb.CoreSpec.ListLemmas
private def four : PList Nat := .Cons 1 (.Cons 2 (.Cons 3 (.Cons 4 .Nil)))
example : splice four 1 3 (.Cons 7 (.Cons 8 .Nil)) =
    .Cons 1 (.Cons 7 (.Cons 8 (.Cons 4 .Nil))) := rfl
example : splice four 2 2 (.Cons 7 .Nil) = four := rfl
example : splice four 1 2 (.Cons 7 (.Cons 8 .Nil)) =
    .Cons 1 (.Cons 7 (.Cons 3 (.Cons 4 .Nil))) := rfl
example : splice (splice four 0 2 (.Cons 9 (.Cons 8 .Nil))) 2 4 (.Cons 7 (.Cons 6 .Nil)) =
    .Cons 9 (.Cons 8 (.Cons 7 (.Cons 6 .Nil))) := rfl
end

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters { env }))))
  let P := withDecls base
  let mut bad := 0
  -- A generic iterator item can pair a position with an element whose
  -- own model differs from its representation. Check both field orders.
  let wrapped := { base with structs := [ownWrap], definitions := wrapModelDef :: base.definitions }
  for item in ([.tuple [u8, wrapOf u8], .tuple [wrapOf u8, u8]] : List Ty) do
    if let .error e := typeOfIn wrapped [] (modelFn wrapped item) then
      IO.println s!"FAIL tuple containing an own model: {e}"
      bad := bad + 1
  -- A nested shared loan keeps each original place in the overlap check.
  -- The postcondition observes the second leaf inside the first component.
  let nested : Sig := { params := [("t", .shr, .tuple [boolPair, .bool])], ret := .owned .bool
                        gives := [("pf", .ty (eq boolTy (v "result") (.field (.field (v "t") "0") "1")))] }
  let grouped := { P with fns := ("nested", nested) :: P.fns }
  for (shape, expected) in [([0,0,2,0,2], "ok"), ([0,0,0,2,2], "core.check.call"),
                            ([0,0,2], "core.check.place-tuple"), ([0,0,4], "core.check.place-tuple")] do
    let arg := Arg.group [loc "a", loc "b", loc "a"] shape
    let got := match checkFn grouped (tupleMainSig (v "y")) (tupleMainBody "nested" arg "r") with
      | .ok _ => "ok"
      | .error e => e.rule
    unless got == expected do
      IO.println s!"FAIL nested shared places {shape}: expected {expected}, got {got}"
      bad := bad + 1
  -- The grouped places remain distinct through execution and erasure.
  let nestedRead : Sig := { params := [("g", .shr, .tuple [boolPair, .bool])], ret := .owned .bool }
  let leaf : S := .ret (.copy (.field (.field (loc "g") "0") "1")) []
  let entry : Sig := { ret := .owned .bool }
  let entryBody : S :=
    .var "a" .bool <| .var "b" .bool <| .var "r" .bool <|
    .assign (loc "a") (.use (.const (.bool false))) <|
    .assign (loc "b") (.use (.const (.bool true))) <|
    .assign (loc "r") (.call { callee := .fn "nested" }
      [.group [loc "a", loc "b", loc "a"] [0,0,2,0,2]] [] [] []) <|
    .ret (.copy (loc "r")) []
  let sample : Program := { env, fns := [("main",entry), ("nested",nestedRead)]
                            bodies := [("main",entryBody), ("nested",leaf)] }
  let good : Run.Outcome → Bool
    | .returned [.bool true] => true
    | _ => false
  unless sample.check.isOk && good (Run.run sample "main") &&
      (match Erase.link sample with | .ok ir => good (IRRun.run ir) | .error _ => false) do
    IO.println "FAIL nested shared tuple execution"
    bad := bad + 1
  let locked : StructDecl := { name := "Locked", fields := [("x", .bool)], sealed := some "app::vault", linear := true }
  let access := oracle { P with structs := locked :: P.structs }
  let canOpen := access.destructible (.named "Locked" [] [] [])
  unless canOpen (some "app::vault") && canOpen (some "app::vault::child") &&
      !canOpen (some "app::vault2") && !canOpen none &&
      !access.destructible .bool none && access.destructible (.tuple []) none do
    IO.println "FAIL destruct visibility"
    bad := bad + 1
  -- Unit is allowed as a result only. Check the oracle directly, since
  -- a separate check at the entry could otherwise mask a constant answer.
  unless (oracle P).complete .bool && !(oracle P).complete (.tuple []) do
    IO.println "FAIL foreign completeness"
    bad := bad + 1
  for target in [32, 64] do
    for width in [32, 64] do
      let test := sliceLengthAt width
      let program := traitProgram { P with pointerWidth? := some target } test
      let ok := match program.check with
        | .ok _ => target == width
        | .error e => target != width && e.rule == "core.check.assign"
      unless ok do bad := bad + 1
      IO.println s!"{if ok then "ok  " else "FAIL"} {test.name} on a {target}-bit target"
  let split : Sig := { params := [("a", .mut, .array u32 (.lit 4))]
                       ret := .places [(true, .slice u32), (true, .slice u32)] }
  for (mid, start) in [(0, 0), (2, 2), (4, 4), (3, 2)] do
    let pieces := [splitRange 0 mid, splitRange start 4]
    for ps in [pieces, pieces.reverse] do
      let ok := match checkFn P split (.retPlaces ps []) with
        | .ok _ => mid == start
        | .error e => mid > start && e.rule == "core.check.accessor-def"
      unless ok do bad := bad + 1
      IO.println s!"{if ok then "ok  " else "FAIL"} split [0,{mid}) [{start},4)"
  for (i, lo, hi, expected) in [(0, 1, 4, true), (3, 0, 3, true), (0, 0, 4, false), (2, 0, 3, false)] do
    let e : Place KTm KTy := .elem (loc "a") (ixc i) (embed (numeralLe (i + 1) 4))
    let mixed := { split with ret := .places [(true, u32), (true, .slice u32)] }
    let ok := match checkFn P mixed (.retPlaces [e, splitRange lo hi] []) with
      | .ok _ => expected
      | .error err => !expected && err.rule == "core.check.accessor-def"
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} element {i} and [{lo},{hi})"
  for t in cases ++ arithCases ++ elemCases do
    let (got, rule) := match checkFn P t.sig t.body with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {t.name}: {got}"
  -- A Phantom type has no runtime representation (`erase.phantom`); a
  -- struct not declared Phantom keeps its own, even with only unit fields.
  let tokP (phantom : Bool) : Kernel.Program :=
    { P with structs := P.structs ++ [{ name := "Tok0", fields := [("_seal", .tuple [])], plain := true, phantom }] }
  let tok : Kernel.Ty := .named "Tok0" [] [] []
  for (name, ok) in [
      ("a Phantom struct erases", match Erase.rty (tokP true) tok with
        | .ok .erased => true | _ => false),
      ("a struct not declared Phantom keeps its type", match Erase.rty (tokP false) tok with
        | .ok (.named "Tok0" []) => true | _ => false),
      ("a Phantom struct in a tuple erases", match Erase.rty (tokP true) (.tuple [tok, .bool]) with
        | .ok (.tuple [.erased, .bool]) => true | _ => false)] do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} erasure, {name}"
  -- Mutate all uses of the tuple type together so ordinary type equality
  -- cannot detect an omitted, misclassified, duplicate or out-of-range position.
  for ps in [[], [0, 2], [1, 2], [2, 2], [2, 3]] do
    let some t := (depTupleCasesAt ps)[1]? | throw (IO.userError "missing tuple proof case")
    let ok := match Kernel.checkFn (traitProgram P t) t.sig t.body with
      | .error e => e.rule == "types.tuple.dependent"
      | .ok _ => false
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} tuple proof positions {ps}"
  -- The body never inspects p. Its signature alone must be checked.
  for ps in [[], [0], [1]] do
    let t : TraitCase := { name := "tuple parameter", expect := if ps.isEmpty then "ok" else "types.tuple.dependent"
                           sig := { params := [("p", .val, .tuple [.bool] ps)] }
                           body := .ret (.const .unit) [] }
    let rule := match (traitProgram P t).check with
      | .error e => e.rule
      | .ok _ => "ok"
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} tuple parameter proof positions {ps}: {rule}"
  for ps in [[2], [], [0], [0, 2]] do
    let some t := (depTupleCasesAt ps)[5]? | throw (IO.userError "missing tuple parameter case")
    let t := { t with body := .ret (.const .unit) [] }
    let rule := match (traitProgram P t).check with
      | .error e => e.rule
      | .ok _ => "ok"
    let ok := rule == (if ps == [2] then "ok" else "types.tuple.dependent")
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} unused dependent tuple {ps}: {rule}"
  for t in traitCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} trait members, {t.name}: {got}"
  for t in layoutCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} layout, {t.name}: {got}"
  for t in staticCases ++ primCases ++ joinCases ++ keepCases ++ dropCases ++ foreignCases ++ scopeCases ++ signatureNameCases ++ exclusiveScopeCases ++ clearCases ++ fieldNameCases ++ consumeCases ++ copyCases ++ permStructCases ++ transportCases ++ erasedPhantomCases ++ bindCases ++ returnedResultCases ++ depTupleCases ++ dropDefCases ++ listCases ++ propCases ++ lengthCases ++ boundCases ++ seqCases ++ replaceCases ++ unionCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} statics and primitives, {t.name}: {got}"
  for t in filledCases do
    let (got, rule) := match checkFn P t.sig t.body with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} holes filled, {t.name}: {got}"
  for t in fillCases do
    let got := fillFn P t.sig t.body
    let ok := match got, t.expect with
      | .ok fs, .ok want => fs.length == want.length && (fs.zip want).all fun ((a, b) : (Nat × KTm) × (Nat × KTm)) => a.1 == b.1 && toString (Lean.toJson a.2) == toString (Lean.toJson b.2)
      | .error e, .error r => e.rule == r
      | _, _ => false
    unless ok do bad := bad + 1
    let shown := match got with
      | .ok fs => s!"fills {fs.map fun (e : Nat × KTm) => (e.1, toString (Lean.toJson e.2))}"
      | .error e => toString e
    IO.println s!"{if ok then "ok  " else "FAIL"} holes, {t.name}: {shown}"
  -- A substituted method bound can still contain a projection. Only
  -- the implementation at the projected argument supplies evidence.
  let srcTy : Ty := .named "Origin" [] [] []
  let worker : Ty := .named "Worker" [] [] []
  let srcEv : Ev := .impl "src" [] [] []
  let workEv : Ev := .impl "work" [] [] []
  let proj : Ty := .assoc "Source" "Value" [srcTy] [] [srcEv]
  for width in [8, 16, 32, 64] do
    let value : Ty := .int width false false
    let program := { P with impls := [
        { name := "src", ty := srcTy, trait := "Source", witness := .var "s", assocTys := [("Value", value)] },
        { name := "work", ty := worker, trait := "Operation", args := [value], witness := .var "w" }] }
    -- A caller cannot supply an unrelated type for a projection, even
    -- if that type satisfies all of the method's own bounds; nor leave out
    -- the evidence for what the default asks beyond the trait.
    let hidden : TyParam := { name := "$where0" }
    let member : FnSig KTm KTy := { typeParams := [hidden] }
    let source : TraitDecl :=
      { name := "Source", interface := .var "source", assocs := ["Value"], members := [("get", member)],
        defaults := [("get", "defaultGet")] }
    let own : Bound := { trait := "Source", bindings := [("Value", .param "$where0")] }
    let get (more : List Bound) : FnSig KTm KTy :=
      { typeParams := [{ name := "Self", maybeLinear := true, bounds := own :: more }, hidden] }
    let refined (more : List Bound) := { program with traits := [source], fns := [("defaultGet", get more)] }
    let call (actual : Ty) (evidence : List Ev) : Target KTm KTy :=
      { callee := .member "Source" [srcTy] "get" [], types := [actual], evidence }
    for actual in [value, worker] do
      unless (oracle (refined [])).memberBounds (call actual [srcEv]) == (actual == value) do
        IO.println s!"FAIL receiver equality at width {width}"
        bad := bad + 1
    let marked := refined [{ trait := "Marked" }]
    let marked := { marked with impls := marked.impls ++
      [{ name := "mark", ty := srcTy, trait := "Marked", witness := .var "m" }] }
    for (evidence, want) in [([srcEv, .impl "mark" [] [] []], true), ([srcEv], false),
        ([srcEv, workEv], false), ([], false)] do
      unless (oracle marked).memberBounds (call value evidence) == want do
        IO.println s!"FAIL evidence for a default's own requirement at width {width}"
        bad := bad + 1
    let member : FnSig KTm KTy := { typeParams := [{ name := "F", bounds := [
      { trait := "Operation", args := [.assoc "Source" "Value" [.param "Self"] [] []] }] }] }
    let applied := substSig program [("Self", srcTy)] [{ name := "Self", bounds := [{ trait := "Source" }] }]
      member [] [("Self", [srcEv])]
    unless (applied.typeParams.flatMap (·.bounds) |>.flatMap (·.args)) == [value] do
      IO.println s!"FAIL member substitution at width {width}"
      bad := bad + 1
    for arg in [proj, .int width true false] do
      let accepted := (oracle program).proves workEv worker { trait := "Operation", args := [arg] }
      unless accepted == (arg == proj) do
        IO.println s!"FAIL projected method bound at width {width}"
        bad := bad + 1
  -- termination by form (RFC 0044) and finite types (RFC 0045), each
  -- check on its own: not exported, since the compiler's chapter 13
  -- checker does not run them yet
  let wrap (T : Ty) : Ty := .named "Wrap" [T] [] []
  let tp : Ty := .param "T"
  let src : Bound := { trait := "Src" }
  let impl0 : Impl := { ty := wrap tp, trait := "Tr", witness := .var "w" }
  let formCases : List (String × Program × String) := [
    ("bound on a part", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("bound on a fresh parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T" }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("bound on a parameter a binding fixes", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .param "U")] }] }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("bound on an associated type through two bindings", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .param "U")] }] }, { name := "U", bounds := [{ trait := "Src", bindings := [("Item", .param "V")] }] }, { name := "V", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("binding to a type over a fresh parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", wrap (.param "U"))] }] }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("binding to an associated type", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .assoc "Src" "Item" [tp] [] [])] }] }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("associated type of a fixed parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Src", bindings := [("Item", .param "U")] }] }, { name := "U", bounds := [{ trait := "Tr" }] }], assocTys := [("N", .assoc "Src" "Item" [.param "U"] [] [])] }] }, "core.check.impl.founded.assoc"),
    ("head names an associated type", { P with impls := [{ impl0 with ty := .assoc "Src" "Item" [tp] [] [], typeParams := [{ name := "T" }] }] }, "core.check.impl.founded"),
    ("associated type of a part", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [src] }], assocTys := [("N", .assoc "Src" "Item" [tp] [] [])] }] }, "ok"),
    ("associated type of a larger type", { P with impls := [{ impl0 with typeParams := [{ name := "T" }], assocTys := [("N", .assoc "Tr" "N" [wrap (wrap tp)] [] [])] }] }, "core.check.impl.founded.assoc"),
    ("nested associated type", { P with impls := [{ impl0 with typeParams := [{ name := "T" }], assocTys := [("N", .assoc "Tr" "N" [.assoc "Src" "Item" [tp] [] []] [] [])] }] }, "core.check.impl.founded.assoc")]
  for (name, Q, want) in formCases do
    let rule := match Q.foundedOk with | .ok _ => "ok" | .error e => e.rule
    let ok := rule == want
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} termination by form, {name}: {rule}"
  let chain (held : Ty) : StructDecl := { name := "Chain", fields := [("next", held)] }
  let pairDecl : StructDecl := { name := "Pair", typeParams := [{ name := "A" }, { name := "B" }], fields := [("a", .param "A"), ("b", .param "B")] }
  let boxed : StructDecl := { name := "Boxed", typeParams := [{ name := "T" }], fields := [("at", .ptr (.param "T"))] }
  let holder : StructDecl := { name := "Holder", typeParams := [{ name := "T" }], fields := [("out", .assoc "Shape" "Out" [.param "T"] [] [])] }
  let finiteCases : List (String × Program × String) := [
    ("holds itself", { P with structs := [chain (.named "Chain" [] [] [])] }, "types.decl.finite"),
    ("behind a pointer", { P with structs := [chain (.ptr (.named "Chain" [] [] []))] }, "ok"),
    ("through an argument", { P with structs := [pairDecl, chain (.named "Pair" [u8, .named "Chain" [] [] []] [] [])] }, "types.decl.finite"),
    ("argument behind a pointer", { P with structs := [boxed, chain (.named "Boxed" [.named "Chain" [] [] []] [] [])] }, "ok"),
    ("through an associated type", { P with structs := [holder], impls := [{ ty := u8, trait := "Shape", witness := .var "w", assocTys := [("Out", .named "Holder" [u8] [] [])] }] }, "types.decl.finite"),
    ("associated type elsewhere", { P with structs := [holder], impls := [{ ty := u8, trait := "Shape", witness := .var "w", assocTys := [("Out", u8)] }] }, "ok")]
  for (name, Q, want) in finiteCases do
    let rule := match Q.finiteOk with | .ok _ => "ok" | .error e => e.rule
    let ok := rule == want
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} finite types, {name}: {rule}"
  -- `cases` on an enum value reduces to its variant's arm on the payload,
  -- and on a variable it is a term of the result type.
  let nat := KTm.const "Nat" []
  let opt := Shape.enum "Opt" (.cons "None" (.record "Opt::None" .nil)
    (.cons "Some" (.record "Opt::Some" (.cons "0" (.scalar nat) .nil)) .nil))
  let casesOf (t : KTm) := KTm.cases opt t (.lam (.shapeTy opt) nat) 1
    (.cons (.nat 0) (.cons (.lam nat (.app (.app (.const "Nat.add" []) (.bound 0)) (.nat 1))) .nil))
  let eqTy (a b : KTm) := KTy.ty (.app (.app (.app (.const "Eq" [1]) nat) a) b)
  let refl (a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) nat) a
  let some5 := KTm.variant opt "Some" (.cons (.nat 5) .nil)
  let none := KTm.variant opt "None" .nil
  let casesChecks : List (String × Bool) := [
    ("cases on Some", (check P [] (refl (.nat 6)) (eqTy (casesOf some5) (.nat 6))).toBool),
    ("cases on None", (check P [] (refl (.nat 0)) (eqTy (casesOf none) (.nat 0))).toBool),
    ("cases on Some is not 5", !(check P [] (refl (.nat 5)) (eqTy (casesOf some5) (.nat 5))).toBool),
    ("cases on a variable", (check P [("o", .snap opt)] (casesOf (.var "o")) (.ty nat)).toBool)]
  -- `model t : R` of struct and enum values reduces to the model
  -- inductive's constructors at the fields' models, nested ones too.
  let kpi (d b : Proverb.ProofKernel.Term) := Proverb.ProofKernel.Term.pi d b
  let kapp (f a : Proverb.ProofKernel.Term) := Proverb.ProofKernel.Term.app f a
  let kc (n : String) := Proverb.ProofKernel.Term.constant n []
  let optT (t : Proverb.ProofKernel.Term) := kapp (kc "Opt.model") t
  let Pm := { P with inductives := P.inductives ++ [
    { name := "Opt.model", params := 1, type := kpi (.sort 1) (.sort 1),
      ctors := [{ name := "Opt.model.None", type := kpi (.sort 1) (optT (.bound 0)) },
        { name := "Opt.model.Some", type := kpi (.sort 1) (kpi (.bound 0) (optT (.bound 1))) }] },
    { name := "Pair.model", params := 0, type := .sort 1,
      ctors := [{ name := "Pair.model.mk", type := kpi (kc "Nat") (kpi (optT (kc "Nat")) (kc "Pair.model")) }] },
    { name := "Grid.model", params := 0, type := .sort 1,
      ctors := [{ name := "Grid.model.mk", type := kpi (kapp (kc "List") (kc "Pair.model")) (kc "Grid.model") }] }] }
  let pair := Shape.record "Pair" (.cons "a" (.scalar nat) (.cons "b" opt .nil))
  let optNat := KTm.app (.const "Opt.model" []) nat
  let pairM := KTm.const "Pair.model" []
  let someM (v : KTm) := KTm.app (.app (.const "Opt.model.Some" []) nat) v
  let eqAt (T a b : KTm) := KTy.ty (.app (.app (.app (.const "Eq" [1]) T) a) b)
  let reflAt (T a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) T) a
  let pairV := KTm.record pair (.cons (.nat 1) (.cons some5 .nil))
  let pairWant := KTm.app (.app (.const "Pair.model.mk" []) (.nat 1)) (someM (.nat 5))
  -- a struct with an array field: the list of its elements' models
  -- (`types.logical.model.structural`)
  let pairS := KTm.shapeTy pair
  let grid := Shape.record "Grid" (.cons "rows" (.scalar (arrayTy pairS (.nat 1))) .nil)
  let gridM := KTm.const "Grid.model" []
  let rowsV := apps (c "PSigma.mk" [1, 0]) [listTy pairS, arrayRange pairS (.nat 1),
    apps (c "List.Cons") [pairS, pairV, .app (c "List.Nil") pairS], reflAt nat (.nat 1)]
  let gridV := KTm.record grid (.cons rowsV .nil)
  let gridWant := KTm.app (.const "Grid.model.mk" [])
    (apps (c "List.Cons") [pairM, pairWant, .app (c "List.Nil") pairM])
  let casesChecks := casesChecks ++ [
    ("model of an array field", (check Pm [] (reflAt gridM gridWant) (eqAt gridM (.model gridV gridM) gridWant)).toBool),
    ("model of an array field of a variable", (check Pm [("g", .snap grid)] (.model (.var "g") gridM) (.ty gridM)).toBool),
    ("model of an array field is not the empty list", !(check Pm [] (reflAt gridM (.app (.const "Grid.model.mk" []) (.app (c "List.Nil") pairM))) (eqAt gridM (.model gridV gridM) (.app (.const "Grid.model.mk" []) (.app (c "List.Nil") pairM)))).toBool),
    ("model of Some", (check Pm [] (reflAt optNat (someM (.nat 5))) (eqAt optNat (.model some5 optNat) (someM (.nat 5)))).toBool),
    ("model of a nested struct", (check Pm [] (reflAt pairM pairWant) (eqAt pairM (.model pairV pairM) pairWant)).toBool),
    ("model of a variable", (check Pm [("o", .snap pair)] (.model (.var "o") pairM) (.ty pairM)).toBool),
    ("model under a binder", (check Pm [] (.lam (.shapeTy pair) (.model (.bound 0) pairM)) (.ty (.pi (.shapeTy pair) pairM))).toBool),
    ("model at the wrong type", !(check Pm [("o", .snap pair)] (.model (.var "o") optNat) (.ty optNat)).toBool)]
  -- a record with a proof field that mentions the field before it, as a
  -- bound variable: the snapshot is a dependent product, the proof in
  -- `Prop` (`types.logical.snapshot`)
  let eqNat (a b : KTm) := KTm.app (.app (.app (.const "Eq" [1]) nat) a) b
  let checked := Shape.record "Checked"
    (.cons "count" (.scalar nat) (.cons "check" (.proof (eqNat (.bound 0) (.nat 42))) .nil))
  let checkedV (n : Nat) := KTm.record checked (.cons (.nat n) (.cons (refl (.nat 42)) .nil))
  let r := KTm.var "r"
  let casesChecks := casesChecks ++ [
    ("a record with a proof field", (check P [] (checkedV 42) (.snap checked)).toBool),
    ("a record whose proof is of another value", !(check P [] (checkedV 41) (.snap checked)).toBool),
    ("a proof field proves its proposition at the record's fields",
      (check P [("r", .snap checked)] (.field r "check") (eqTy (.field r "count") (.nat 42))).toBool),
    ("a proof field under a binder", (check P [] (.lam (.shapeTy checked) (.field (.bound 0) "check"))
      (.ty (.pi (.shapeTy checked) (eqNat (.field (.bound 0) "count") (.nat 42))))).toBool),
    ("a field's name is its record's, not a variable's",
      (check P [("count", .ty nat), ("r", .snap checked)] (.field r "check") (eqTy (.field r "count") (.nat 42))).toBool),
    ("a field's name does not prove a variable's proposition",
      !(check P [("count", .ty nat), ("r", .snap checked)] (.field r "check") (eqTy (.var "count") (.nat 42))).toBool),
    ("a variable named as a field is not the field",
      let near := Shape.record "Near"
        (.cons "count" (.scalar nat) (.cons "check" (.proof (eqNat (.bound 0) (.var "count"))) .nil))
      (check P [("count", .ty nat), ("r", .snap near)] (.field r "check")
        (eqTy (.field r "count") (.var "count"))).toBool),
    ("a record with a proof field is its fields rebuilt",
      (check P [("r", .snap checked)] (.app (.app (.const "Eq.refl" [1]) (.shapeTy checked)) r)
        (.ty (.app (.app (.app (.const "Eq" [1]) (.shapeTy checked)) r)
          (.record checked (.cons (.field r "count") (.cons (.field r "check") .nil)))))).toBool)]
  -- `cases` into a family over the value: a proof by cases on a run-time
  -- value, each arm proving the proposition at its variant.
  let boolT := KTm.const "Bool" []
  let tt := KTm.const "Bool.true" []
  let ff := KTm.const "Bool.false" []
  let eqB (a b : KTm) := KTm.app (.app (.app (.const "Eq" [1]) boolT) a) b
  let reflB (a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) boolT) a
  let isSome (t : KTm) := KTm.cases opt t (.lam (.shapeTy opt) boolT) 1
    (.cons ff (.cons (.lam nat tt) .nil))
  let either (b : KTm) := KTm.app (.app (.const "Or" []) (eqB b tt)) (eqB b ff)
  let orIn (side : String) (b : KTm) (h : KTm) :=
    KTm.app (.app (.app (.const side []) (eqB b tt)) (eqB b ff)) h
  let byCases (noneArm someArm : KTm) (u : Nat) (t : KTm) :=
    KTm.cases opt t (.lam (.shapeTy opt) (either (isSome (.bound 0)))) u
      (.cons noneArm (.cons someArm .nil))
  let noneArm := orIn "Or.inr" ff (reflB ff)
  let someArm := KTm.lam nat (orIn "Or.inl" tt (reflB tt))
  let casesChecks := casesChecks ++ [
    ("cases into a family over the value proves a proposition at each variant",
      (check P [("o", .snap opt)] (byCases noneArm someArm 0 (.var "o")) (.ty (either (isSome (.var "o"))))).toBool),
    ("cases into a family over the value: an arm proving another variant's case",
      !(check P [("o", .snap opt)] (byCases (orIn "Or.inl" tt (reflB tt)) someArm 0 (.var "o")) (.ty (either (isSome (.var "o"))))).toBool),
    ("cases into a family of propositions at the sort of types",
      !(check P [("o", .snap opt)] (byCases noneArm someArm 1 (.var "o")) (.ty (either (isSome (.var "o"))))).toBool)]
  for (name, ok) in casesChecks do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
  let total := filledCases.length + fillCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + layoutCases.length + staticCases.length + primCases.length + joinCases.length + keepCases.length + dropCases.length + foreignCases.length + scopeCases.length + signatureNameCases.length + exclusiveScopeCases.length + clearCases.length + fieldNameCases.length + consumeCases.length + copyCases.length + permStructCases.length + transportCases.length + erasedPhantomCases.length + bindCases.length + returnedResultCases.length + depTupleCases.length + dropDefCases.length + listCases.length + propCases.length + lengthCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length + 20
  IO.println s!"\n{total - bad} of {total} programs behave as specified"
  let verdict {ε : Type} [ToString ε] (e : Except ε Unit) : String := match e with
    | .ok _ => "accept"
    | .error e => s!"reject ({e})"
  -- The JSON form: each program read back from its text is the same
  -- program and gets the same result, message included.
  let shared := Lists.withLists (Integers.withIntegers (Pointers.withPointers (Shares.withWitnesses (Shares.withCharters { env }))))
  let all := KernelLitmus.programs shared
  let base := shared.exported
  -- each program independently, in parallel; the results read in order
  let survives (P : Program) : Bool :=
    match P.reread base with
    | .ok Q =>
      let e := P.exported
      (Lean.toJson Q.exported).compress == (Lean.toJson e).compress &&
        verdict Q.check == verdict P.check
    | .error _ => false
  let tasks := all.map fun (name, P) => (name, Task.spawn fun _ => survives P)
  let mut lost := 0
  for (name, t) in tasks do
    let same := t.get
    unless same do
      lost := lost + 1
      IO.println s!"FAIL {name}: the program read back from JSON differs"
  IO.println s!"{all.length - lost} of {all.length} programs survive the JSON form"
  pure (if bad == 0 && lost == 0 && all.length == filledCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + layoutCases.length + staticCases.length + primCases.length + joinCases.length + keepCases.length + dropCases.length + foreignCases.length + scopeCases.length + signatureNameCases.length + exclusiveScopeCases.length + clearCases.length + fieldNameCases.length + consumeCases.length + copyCases.length + permStructCases.length + transportCases.length + erasedPhantomCases.length + bindCases.length + returnedResultCases.length + depTupleCases.length + dropDefCases.length + listCases.length + propCases.length + lengthCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length then 0 else 1)
