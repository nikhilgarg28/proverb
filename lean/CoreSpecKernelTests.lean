/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on the
programs of `CoreSpec.KernelLitmus`, each against the rule it expects, and
on the model's deed litmus programs (`CoreSpec.DeedLitmus`), against the
model's own checker on the same programs in its own syntax.

  lake env lean --run CoreSpecKernelTests.lean
-/
import Proverb
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := Lists.withLists (Integers.withIntegers (Pointers.withPointers (DeedLitmus.withWitnesses (Deeds.withDeeds { env }))))
  let P := withDecls base
  let mut bad := 0
  for target in [32, 64] do
    for width in [32, 64] do
      let test := sliceLengthAt width
      let program := traitProgram { P with pointerWidth? := some target } test
      let ok := match program.check with
        | .ok _ => target == width
        | .error e => target != width && e.rule == "core.check.assign"
      unless ok do bad := bad + 1
      IO.println s!"{if ok then "ok  " else "FAIL"} {test.name} on a {target}-bit target"
  -- A projection of Same.same must relate the fields of that exact
  -- snapshot, even with an unrelated local of the same name in scope.
  let projection := fun (f : String) (expect : String) =>
    let sig : KernelLitmus.Sig :=
      { params := [("a", .val, .bool), ("t", .shr, .named "Same" [] [])], ret := .owned .bool
        gives := [("pf", .ty (eq boolTy (v "result") (.field (v "t") f)))] }
    let body : S :=
      .ret (.copy (.field (loc "t") "a")) [.term (.field (v "t") "same")]
    (⟨s!"a proof field relating a to {f}", sig, body, expect⟩ : KernelLitmus.Case)
  let write := fun (f : String) (expect : String) =>
    let sig : KernelLitmus.Sig :=
      { params := [("t", .mut, .named "Same" [] [])], ret := .owned .bool }
    let body : S := .var "old" .bool
      (.assign (loc "old") (.replace (.field (loc "t") f) (.const (.bool true))) (retBool true))
    (⟨s!"a write through field {f} of a whole value", sig, body, expect⟩ : KernelLitmus.Case)
  let snapshots := [projection "b" "ok", projection "c" "core.check.join",
    write "c" "ok", write "b" "core.check.call.part"]
  -- An opened aggregate may be reused only after its remaining components
  -- are discardable. Assignment still needs the explicit clear step.
  let overwrite := fun (take clear : Bool) (expect : String) =>
    let part : Ty := .param "T"
    let pair : Ty := .tuple [part, .bool]
    let sig : KernelLitmus.Sig :=
      { typeParams := [{ name := "T" }]
        params := [("p", .mut, pair), ("next", .val, pair)], ret := .owned part }
    let store : S := .assign (loc "p") (.use (.move (loc "next"))) (.ret (.move (loc "old")) [])
    let replace : S := if clear then .clear (loc "p") store else store
    let body : S := .var "old" part (.unpack (loc "p")
      (if take then .assign (loc "old") (.use (.move (.field (loc "p") "0"))) replace else replace))
    (⟨s!"overwrite an open pair, transfer {take}, clear {clear}", sig, body, expect⟩ : KernelLitmus.Case)
  let replacements := [overwrite true true "ok", overwrite false true "core.check.clear",
    overwrite true false "core.check.assign"]
  -- A repair is an ordinary checked reconstruction over the current
  -- fields. Opening does not change the proposition of the old proof.
  let repair := fun (fresh : Bool) (expect : String) =>
    let ty : Ty := .named "Same" [] []
    let sig : KernelLitmus.Sig :=
      { params := [("t", .mut, ty)], ret := .owned .bool }
    let field := fun f => Place.field (loc "t") f
    let proof := if fresh then refl boolTy (.field (v "t") "c") else .field (v "t") "same"
    let newValue := RVal.struct ty [("a", .copy (field "a")), ("b", .copy (field "b")),
      ("c", .copy (field "c"))] [("same", proof)]
    let store : S := .clear (loc "t")
      (.assign (loc "t") (.use (.move (loc "new"))) (retBool true))
    let body : S := .var "old" .bool (.var "new" ty (.unpack (loc "t")
      (.assign (loc "old") (.replace (field "a") (.copy (field "c")))
        (.assign (loc "old2") (.replace (field "b") (.copy (field "c")))
          (.assign (loc "new") newValue store)))))
    (⟨s!"repair a dependent proof with fresh evidence {fresh}", sig, .var "old2" .bool body, expect⟩ :
      KernelLitmus.Case)
  let repairs := [repair true "ok", repair false "core.check.construct"]
  for t in repairs ++ replacements ++ snapshots ++ cases ++ arithCases ++ elemCases do
    let (got, rule) := match checkFn P t.sig t.body with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {t.name}: {got}"
  -- A dictionary-free call also has to satisfy the callee's classes.
  -- Discard on T cannot discharge Discard on an untagged Slot<T>.
  let viaDiscard := fun (name : String) (t : Ty) (expect : String) =>
    let body : S := .var "u" (.tuple []) (.assign (loc "u")
      (.call { callee := .fn "discard", types := [t] } [.val (.move (loc "x"))] [] [] [])
      (.ret (.const .unit) []))
    ({ name, enums := [slotDecl true], sig := ignoreSig false t, body, expect
       fns := [("pair_get", pairGetSig), ("drop", dropPrimSig), ("discard", ignoreSig false)]
       bodies := [("pair_get", pairGetBody), ("discard", ignoreBody)] } : TraitCase)
  let discardCalls := [
    viaDiscard "plain slot" (slot .bool) "ok",
    viaDiscard "possibly nonplain slot" (slot (.param "T")) "core.check.trait",
    viaDiscard "nested possibly nonplain slot" (.tuple [.bool, slot (.param "T")]) "core.check.trait"]
  -- Repetition builds independent empty values. An unknown union tag,
  -- live payload or separate obligation cannot authorize a repetition.
  let repeatCase := fun (name : String) (plain : Bool) (tag : String) (n : Nat) (expect : String) =>
    let t : Ty := .param "T"
    let params : List (String × Mode × Ty) :=
      if tag == "unknown" then [("s", .val, slot t)] else
      if tag == "Full" then [("x", .val, t)] else []
    let sig : KernelLitmus.Sig :=
      { typeParams := [{ name := "T", maybeLinear := true }], params, ret := .owned .bool }
    let rest : S := .var "a" (.array (slot t) (.lit n))
      (.assign (loc "a") (.repeated (.move (loc "s")) (.lit n)) (.endE "a" (retBool true)))
    let fields := if tag == "Full" then [Operand.move (loc "x")] else []
    let body : S := if tag == "unknown" then rest else
      .var "s" (slot t) (.assign (loc "s") (.variant (slot t) tag fields []) rest)
    ({ name, enums := [slotDecl plain], sig, body, expect } : TraitCase)
  let repetitions := [
    repeatCase "empty slots at zero" true "Empty" 0 "ok",
    repeatCase "one million empty slots" true "Empty" 1000000 "ok",
    repeatCase "a live slot cannot be copied" true "Full" 2 "core.syntax.statements",
    repeatCase "a live slot cannot disappear" true "Full" 0 "core.syntax.statements",
    repeatCase "a live singleton cannot end" true "Full" 1 "core.check.end",
    repeatCase "unknown tag" true "unknown" 10 "core.syntax.statements",
    repeatCase "independent obligation" false "Empty" 10 "core.syntax.statements"]
  -- A length proof for a different array, a strict prefix or the
  -- other tag does not describe the slots being disposed of.
  let atLength := fun (array : String) (n : Nat) (tag : String) (expect : String) =>
    let item := slot (.param "T")
    let ty : Ty := .array item (.lit 2048)
    let scope : List (Proverb.CoreSpec.TyParam KTm KTy) :=
      [{ name := "T", maybeLinear := true }]
    let K := logic { P with enums := slotDecl true :: P.enums, scope }
    let entry := K.elem ty (v array) (.bound 1) (.bound 0)
    let goal := match K.isVariant item entry tag with
      | .ty t => KTy.ty (.pi (c "Nat") (.pi (natLt (.bound 0) (.nat n)) t))
      | _ => KTy.none
    let sig : KernelLitmus.Sig :=
      { typeParams := scope, params := [("a", .val, ty), ("b", .shr, ty)]
        needs := [{ name := "empty", ty := goal }], ret := .owned .bool }
    ({ name := s!"dispose by a quantified {tag} fact about {array} at {n}",
       enums := [slotDecl true], sig, body := .endE "a" (retBool true), expect } : TraitCase)
  let matrix := fun (array : String) (m : Nat) (plain : Bool) (expect : String) =>
    let item := slot (.param "T")
    let row : Ty := .array item (.lit 2048)
    let ty : Ty := .array row (.param "N")
    let scope : List (Proverb.CoreSpec.TyParam KTm KTy) :=
      [{ name := "T", maybeLinear := true }, { name := "N", lengthParam := true }]
    let K := logic { P with enums := slotDecl plain :: P.enums, scope }
    let outer := K.elem ty (v array) (.bound 3) (.bound 2)
    let entry := K.elem row outer (.bound 1) (.bound 0)
    let all := fun n b => KTm.pi (c "Nat") (.pi (natLt (.bound 0) n) b)
    let goal := match K.isVariant item entry "Empty" with
      | .ty t => KTy.ty (all (v "N") (all (.nat m) t))
      | _ => KTy.none
    let sig : KernelLitmus.Sig :=
      { typeParams := scope, params := [("a", .val, ty), ("b", .shr, ty)]
        needs := [{ name := "empty", ty := goal }], ret := .owned .bool }
    ({ name := s!"nested empty proof for {array} width {m} plain {plain}",
       enums := [slotDecl plain], sig, body := .endE "a" (retBool true), expect } : TraitCase)
  let byProof := [
    matrix "a" 2048 true "ok",
    matrix "a" 2047 true "core.check.end",
    matrix "b" 2048 true "core.check.end",
    matrix "a" 2048 false "core.check.end",
    atLength "a" 2048 "Empty" "ok",
    atLength "b" 2048 "Empty" "core.check.end",
    atLength "a" 2047 "Empty" "core.check.end",
    atLength "a" 2048 "Full" "core.check.end"]
  -- Lengths in type argument lists must never be confused with ordinary
  -- types. Equal layouts alone cannot witness a different length.
  let sized := fun n => (CTy.array .bool n : Ty)
  let lenCase := fun (name : String) (n : Len) (arg : Ty) (res : Len) (expect : String) =>
    let formal := sized (.param "N")
    let keep : KernelLitmus.Sig :=
      { typeParams := [{name := "N", lengthParam := true}],
        params := [("a", .val, formal)], ret := .owned formal }
    let target := sized res
    let sig : KernelLitmus.Sig :=
      { typeParams := if n == .param "M" then [{name := "M", lengthParam := true}] else []
        params := [("a", .val, sized n)], ret := .owned target }
    let body : S := .var "r" target
      (.assign (loc "r") (.call {callee := .fn "keep", types := [arg]}
        [.val (.copy (loc "a"))] [] [] []) (.ret (.copy (loc "r")) []))
    ({ name, sig, body, expect
       fns := [("pair_get", pairGetSig), ("keep", keep)]
       bodies := [("pair_get", pairGetBody), ("keep", .ret (.copy (loc "a")) [])] } : TraitCase)
  let repeatN := fun (name : String) (tag : String) (n : Len) (expect : String) =>
    let t : Ty := .param "T"
    let sig : KernelLitmus.Sig :=
      { typeParams := [{name := "T", maybeLinear := true}, {name := "N", lengthParam := true}]
        params := if tag == "Full" then [("x", .val, t)] else [], ret := .owned .bool }
    let fields := if tag == "Full" then [Operand.move (loc "x")] else []
    let body : S := .var "s" (slot t) (.assign (loc "s") (.variant (slot t) tag fields [])
      (.var "a" (.array (slot t) (.param "N"))
        (.assign (loc "a") (.repeated (.move (loc "s")) n) (.endE "a" (retBool true)))))
    ({name, enums := [slotDecl true], sig, body, expect} : TraitCase)
  let badTy := fun (name : String) (ty : Ty) =>
    let sig : KernelLitmus.Sig :=
      { typeParams := [{name := "N", lengthParam := true}]
        params := [("x", .shr, ty)], ret := .owned .bool }
    ({name, sig, body := retBool true, expect := "core.syntax.types"} : TraitCase)
  let on32 := {P with pointerWidth? := some 32}
  for n in [2^32 - 1, 2^32] do
    let ok := validLayout on32 (sized (.lit n)) == decide (n < 2^32)
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} length {n} on a 32-bit target"
  let valueCase := fun (name : String) (n : Len) (expect : String) =>
    let t : Ty := .int 64 false true
    let sig : KernelLitmus.Sig :=
      { typeParams := [{name := "N", lengthParam := true}], ret := .owned t }
    let body : S := .var "r" t (.assign (loc "r") (.constLen n) (.ret (.copy (loc "r")) []))
    ({name, sig, body, expect} : TraitCase)
  let lengthOf : TraitCase := {
    name := "length of an array at its const binder"
    sig := { typeParams := [{name := "N", lengthParam := true}]
             params := [("a", .shr, sized (.param "N"))]
             ret := .owned (.int 64 false true) }
    body := .var "r" (.int 64 false true)
      (.assign (loc "r") (.len (loc "a")) (.ret (.copy (loc "r")) []))
    expect := "ok" }
  let lengths := [
    lengthOf,
    valueCase "length in a runtime expression" (.param "N") "ok",
    valueCase "length expression has no binder" (.param "missing") "core.check.len",
    valueCase "length expression overflows" (.lit (2^64)) "core.check.len",
    badTy "length as a runtime argument" (.constLen (.lit 0)),
    badTy "length as a type" (.param "N"),
    badTy "length nested in a tuple" (.tuple [.bool, .constLen (.param "N")]),
    badTy "length undeclared on input" (sized (.param "unknown")),
    repeatN "length empty construction" "Empty" (.param "N") "ok",
    repeatN "length live construction" "Full" (.param "N") "core.syntax.statements",
    repeatN "length misplaced parameter" "Empty" (.param "T") "core.syntax.statements",
    repeatN "length is not a literal" "Empty" (.lit 0) "core.check.assign",
    lenCase "length zero" (.lit 0) (.constLen (.lit 0)) (.lit 0) "ok",
    lenCase "length two" (.lit 2) (.constLen (.lit 2)) (.lit 2) "ok",
    lenCase "length passed through" (.param "M") (.constLen (.param "M")) (.param "M") "ok",
    lenCase "length wrong input" (.lit 2) (.constLen (.lit 1)) (.lit 1) "core.check.call",
    lenCase "length wrong result" (.lit 2) (.constLen (.lit 2)) (.lit 1) "core.check.assign",
    lenCase "length unknown" (.lit 2) (.constLen (.param "foreign")) (.lit 2) "core.check.trait",
    lenCase "length expects a number" (.lit 2) .bool (.lit 2) "core.check.trait",
    lenCase "length overflows" (.lit 2) (.constLen (.lit (2^64))) (.lit 2) "core.check.trait"]
  -- Symbolic slot conversions must consume exactly one whole operand
  -- and prove fullness of the current array up to the declared length.
  let slotCase := fun (name : String) (opening : Bool) (plain : Bool) (src : String)
      (n : Len) (m : Len) (xs : Ty) (expect : String) =>
    let item := slot (.param "T")
    let ss : Ty := .array item n
    let vs : Ty := .array xs m
    let scope : List (Proverb.CoreSpec.TyParam KTm KTy) :=
      [{ name := "T", maybeLinear := true }, {name := "N", lengthParam := true}]
    let K := logic { P with enums := slotDecl plain :: P.enums, scope }
    let entry := K.elem ss (v src) (.bound 1) (.bound 0)
    let goal := match K.isVariant item entry "Full" with
      | .ty t => KTy.ty (.pi (c "Nat") (.pi (natLt (.bound 0) (lenTm n)) t))
      | _ => KTy.none
    let (a, b) := if opening then (vs, ss) else (ss, vs)
    let sig : KernelLitmus.Sig :=
      { typeParams := scope, params := [("a", .val, a), ("b", .shr, ss)]
        needs := if opening then [] else [{ name := "full", ty := goal }], ret := .owned b }
    let pr := if opening then none else some (v "full")
    let input := if opening && xs == .bool then Operand.copy (loc "a") else .move (loc "a")
    let body : S := .var "r" b (.assign (loc "r") (.slotArray input b pr)
      (.ret (.move (loc "r")) []))
    ({name, enums := [slotDecl plain], sig, body, expect} : TraitCase)
  let cap := Len.param "N"
  let child := (CTy.param "T" : Ty)
  let slotArrays := [
    slotCase "open all slots" true true "a" cap cap child "ok",
    slotCase "finish all slots" false true "a" cap cap child "ok",
    slotCase "wrong snapshot" false true "b" cap cap child "core.check.select",
    slotCase "wrong length" true true "a" cap (.lit 2) child "core.check.select",
    slotCase "wrong payload even at zero" true true "a" (.lit 0) (.lit 0) .bool "core.check.select",
    slotCase "independent obligation at finish" false false "a" cap cap child "core.check.select"]
  let iface : TraitDecl :=
    { name := partibleTrait, assocs := ["Partial"]
      interface := .lam (.sort 1) (.lam (.sort 1) boolTy) }
  let abstractCase := fun (name : String) (opening : Bool) (src expect : String) =>
    let scope : List (Proverb.CoreSpec.TyParam KTm KTy) :=
      [{ name := "T", maybeLinear := true, bounds := [{trait := partibleTrait}] }]
    let b : Ty := .param "T"
    let a : Ty := .assoc partibleTrait "Partial" [b] []
    let p := assocName "T" partibleTrait "Partial"
    -- The caller supplies the predicate of the chosen companion at
    -- precisely the snapshot being moved, as in a T::full contract.
    let full := KTy.ty (.app (v (p ++ "::full")) (v src))
    let (fromTy, toTy) := if opening then (b,a) else (a,b)
    let sig : KernelLitmus.Sig :=
      { typeParams := scope, params := [("x", .val, fromTy), ("y", .shr, a)]
        needs := if opening then [] else [{ name := "full", ty := full }], ret := .owned toTy }
    let pr := if opening then none else some (v "full")
    let body : S := .var "r" toTy (.assign (loc "r") (.partible (.move (loc "x")) toTy pr)
      (.ret (.move (loc "r")) []))
    ({name,traits := [iface], sig,body,expect} : TraitCase)
  let direct := abstractCase "open a parameter" true "x" "ok"
  let leaf := fun (n : String) (plain : Bool) (payload : Ty) (expect : String) =>
    let d := {slotDecl plain with name := "std::partial::Slot"}
    let i : Impl :=
      { ty := .bool, trait := partibleTrait, witness := star
        assocTys := [("Partial", .named d.name [payload] [])]}
    {direct with name := n, impls := [i, flagImpl], enums := [d], expect}
  let partialCases := [
    direct, abstractCase "finish a full projection" false "x" "ok",
    abstractCase "a different full projection" false "y" "core.check.select",
    leaf "an exact associated slot" true .bool "ok",
    leaf "another slot payload" true u32 "core.check.trait",
    leaf "a linear slot wrapper" false .bool "core.check.trait"]
  for t in partialCases ++ slotArrays ++ lengths ++ byProof ++ repetitions ++ discardCalls ++ traitCases do
    let (got, rule) := match (traitProgram P t).check with
      | .ok _ => ("ok", "ok")
      | .error e => (toString e, e.rule)
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} trait members, {t.name}: {got}"
  let pat : Ty := .array .bool (.param "N")
  let two : Ty := .array .bool (.lit 2)
  let three : Ty := .array .bool (.lit 3)
  let σ := [("N", (CTy.constLen (.lit 2) : Ty))]
  unless matchTy ["N"] [] pat two == some σ &&
      (matchTy ["N"] σ pat three).isNone &&
      unifyTy ["N"] [] two pat == some σ &&
      (unifyTy ["N"] σ three pat).isNone &&
      (unifyTy ["N"] [] (.param "N") (.constLen (.lit 2))).isNone do
    IO.println "FAIL length pattern consistency"
    bad := bad + 1
  for t in staticCases ++ primCases ++ joinCases ++ dropCases ++ clearCases ++ consumeCases ++ copyCases ++ dropDefCases ++ listCases ++ boundCases ++ seqCases ++ replaceCases ++ unionCases ++ wrappedCases do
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
  -- termination by form (RFC 0044) and finite types (RFC 0045), each
  -- check on its own: not exported, since the compiler's chapter 13
  -- checker does not run them yet
  let wrap (T : Ty) : Ty := .named "Wrap" [T] []
  let tp : Ty := .param "T"
  let src : Bound := { trait := "Src" }
  let impl0 : Impl := { ty := wrap tp, trait := "Tr", witness := .var "w" }
  let formCases : List (String × Program × String) := [
    ("bound on a part", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [{ trait := "Tr" }] }] }] }, "ok"),
    ("bound on a fresh parameter", { P with impls := [{ impl0 with typeParams := [{ name := "T" }, { name := "U", bounds := [{ trait := "Tr" }] }] }] }, "core.check.impl.founded"),
    ("head names an associated type", { P with impls := [{ impl0 with ty := .assoc "Src" "Item" [tp] [], typeParams := [{ name := "T" }] }] }, "core.check.impl.founded"),
    ("associated type of a part", { P with impls := [{ impl0 with typeParams := [{ name := "T", bounds := [src] }], assocTys := [("N", .assoc "Src" "Item" [tp] [])] }] }, "ok"),
    ("associated type of a larger type", { P with impls := [{ impl0 with typeParams := [{ name := "T" }], assocTys := [("N", .assoc "Tr" "N" [wrap (wrap tp)] [])] }] }, "core.check.impl.founded.assoc"),
    ("nested associated type", { P with impls := [{ impl0 with typeParams := [{ name := "T" }], assocTys := [("N", .assoc "Tr" "N" [.assoc "Src" "Item" [tp] []] [])] }] }, "core.check.impl.founded.assoc")]
  for (name, Q, want) in formCases do
    let rule := match Q.foundedOk with | .ok _ => "ok" | .error e => e.rule
    let ok := rule == want
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} termination by form, {name}: {rule}"
  let chain (held : Ty) : StructDecl := { name := "Chain", fields := [("next", held)] }
  let pairDecl : StructDecl := { name := "Pair", typeParams := [{ name := "A" }, { name := "B" }], fields := [("a", .param "A"), ("b", .param "B")] }
  let boxed : StructDecl := { name := "Boxed", typeParams := [{ name := "T" }], fields := [("at", .ptr (.param "T"))] }
  let holder : StructDecl := { name := "Holder", typeParams := [{ name := "T" }], fields := [("out", .assoc "Shape" "Out" [.param "T"] [])] }
  let finiteCases : List (String × Program × String) := [
    ("holds itself", { P with structs := [chain (.named "Chain" [] [])] }, "types.decl.finite"),
    ("behind a pointer", { P with structs := [chain (.ptr (.named "Chain" [] []))] }, "ok"),
    ("through an argument", { P with structs := [pairDecl, chain (.named "Pair" [u8, .named "Chain" [] []] [])] }, "types.decl.finite"),
    ("argument behind a pointer", { P with structs := [boxed, chain (.named "Boxed" [.named "Chain" [] []] [])] }, "ok"),
    ("through an associated type", { P with structs := [holder], impls := [{ ty := u8, trait := "Shape", witness := .var "w", assocTys := [("Out", .named "Holder" [u8] [])] }] }, "types.decl.finite"),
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
  let casesOf (t : KTm) := KTm.cases opt t nat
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
      ctors := [{ name := "Pair.model.mk", type := kpi (kc "Nat") (kpi (optT (kc "Nat")) (kc "Pair.model")) }] }] }
  let pair := Shape.record "Pair" (.cons "a" (.scalar nat) (.cons "b" opt .nil))
  let optNat := KTm.app (.const "Opt.model" []) nat
  let pairM := KTm.const "Pair.model" []
  let someM (v : KTm) := KTm.app (.app (.const "Opt.model.Some" []) nat) v
  let eqAt (T a b : KTm) := KTy.ty (.app (.app (.app (.const "Eq" [1]) T) a) b)
  let reflAt (T a : KTm) := KTm.app (.app (.const "Eq.refl" [1]) T) a
  let pairV := KTm.record pair (.cons (.nat 1) (.cons some5 .nil))
  let pairWant := KTm.app (.app (.const "Pair.model.mk" []) (.nat 1)) (someM (.nat 5))
  -- Instantiate Opt<T> with a record. A scalar parameter now contains
  -- the snapshot type of the record, whose fields still have models.
  let genericOpt := Shape.enum "Opt" (.cons "None" (.record "Opt::None" .nil)
    (.cons "Some" (.record "Opt::Some" (.cons "0" (.scalar (.var "T")) .nil)) .nil))
  let somePair := KTm.variant (genericOpt.subst [("T", .shapeTy pair)]) "Some" (.cons pairV .nil)
  let optPair := KTm.app (.const "Opt.model" []) pairM
  let wantPair := KTm.app (.app (.const "Opt.model.Some" []) pairM) pairWant
  let casesChecks := casesChecks ++ [
    ("model of Some", (check Pm [] (reflAt optNat (someM (.nat 5))) (eqAt optNat (.model some5 optNat) (someM (.nat 5)))).toBool),
    ("model of a substituted record payload",
      (check Pm [] (reflAt optPair wantPair) (eqAt optPair (.model somePair optPair) wantPair)).toBool),
    ("substituted record at the wrong payload type", !(check Pm [] (.model somePair optNat) (.ty optNat)).toBool),
    ("model of a nested struct", (check Pm [] (reflAt pairM pairWant) (eqAt pairM (.model pairV pairM) pairWant)).toBool),
    ("model of a variable", (check Pm [("o", .snap pair)] (.model (.var "o") pairM) (.ty pairM)).toBool),
    ("model under a binder", (check Pm [] (.lam (.shapeTy pair) (.model (.bound 0) pairM)) (.ty (.pi (.shapeTy pair) pairM))).toBool),
    ("model at the wrong type", !(check Pm [("o", .snap pair)] (.model (.var "o") optNat) (.ty optNat)).toBool)]
  for (name, ok) in casesChecks do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
  let total := replacements.length + filledCases.length + fillCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + staticCases.length + primCases.length + joinCases.length + dropCases.length + clearCases.length + consumeCases.length + copyCases.length + dropDefCases.length + listCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length + 9
  IO.println s!"\n{total - bad} of {total} programs behave as specified"
  -- The model's deed litmus programs: its checker on its own syntax, and
  -- this checker on the same programs in chapter 13 form.
  let verdict {ε : Type} [ToString ε] (e : Except ε Unit) : String := match e with
    | .ok _ => "accept"
    | .error e => s!"reject ({e})"
  let agree (name : String) (old : Except String Unit) (new : Except CoreError Unit) : IO Bool := do
    let same := accepted old == (new matches .ok _)
    IO.println s!"{if same then "ok  " else "FAIL"} {name}\n       model:      {verdict old}\n       chapter 13: {verdict new}"
    pure same
  let mut differ := 0
  for (name, t) in DeedLitmus.stepCases do
    unless ← agree s!"deed steps, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.deedStepProgram t) (some env))
        (checkFn base DeedLitmus.mainSig (DeedLitmus.stepProgram t)) do
      differ := differ + 1
  for (name, t) in DeedLitmus.pairCases do
    unless ← agree s!"deed pairs, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.deedPairProgram t) (some env))
        (checkFn base DeedLitmus.mainSig (DeedLitmus.pairProgram t)) do
      differ := differ + 1
  for (name, t) in DeedLitmus.callCases do
    unless ← agree s!"deed calls, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.deedCallProgram t) (some env))
        (DeedLitmus.callProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.runtimeCases do
    unless ← agree s!"runtime deed calls, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.runtimeDeedProgram t) (some env))
        (DeedLitmus.runtimeProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.resultCases do
    unless ← agree s!"deed results, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.deedResultProgram t) (some env))
        (DeedLitmus.resultProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.transferCases do
    unless ← agree s!"deed transfers, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.deedTransferProgram t) (some env))
        (DeedLitmus.transferProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.recordCases do
    unless ← agree s!"deed records, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.deedRecordProgram t) (some env))
        (DeedLitmus.recordProgram base t).check do
      differ := differ + 1
  let loans := Proverb.GenericLitmus.exclusiveRecordFieldCases
  for (t, P) in loans.zip (DeedLitmus.fieldLoanPrograms base) do
    unless ← agree s!"deed field loans, {t.name}" (Proverb.checkProgram t.prog (some env)) P.check do
      differ := differ + 1
  for (name, t) in DeedLitmus.runtimeResultCases do
    unless ← agree s!"runtime deed results, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.runtimeDeedResultProgram t) (some env))
        (DeedLitmus.runtimeResultProgram base t).check do
      differ := differ + 1
  for (name, t, genericPayload) in DeedLitmus.recordCallCases do
    unless ← agree s!"record calls, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.recordCallProgram t genericPayload) (some env))
        (DeedLitmus.recordCallProgram base t genericPayload).check do
      differ := differ + 1
  let old (p : Except String Proverb.Program) : Except String Unit :=
    p.bind fun p => Proverb.checkProgram p (some env)
  for (name, t) in DeedLitmus.instanceCases do
    unless ← agree s!"generic runtime deed calls, {name}"
        (old (Proverb.GenericLitmus.runtimeDeedInstanceProgram t))
        (DeedLitmus.instanceProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.carrierCases do
    unless ← agree s!"records with a generic charter, {name}"
        (old (Proverb.GenericLitmus.recordCarrierProgram t))
        (DeedLitmus.carrierProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.sharedCases do
    unless ← agree s!"shared record loans, {name}"
        (old (Proverb.GenericLitmus.sharedRecordProgram t))
        (DeedLitmus.sharedProgram base t).check do
      differ := differ + 1
  for (name, t) in DeedLitmus.genericCallCases do
    unless ← agree s!"generic permission steps, {name}"
        (Proverb.checkProgram (Proverb.GenericLitmus.genericDeedCallProgram t) (some env))
        (DeedLitmus.genericCallProgram base t).check do
      differ := differ + 1
  let total := DeedLitmus.genericCallCases.length + DeedLitmus.sharedCases.length + DeedLitmus.instanceCases.length + DeedLitmus.carrierCases.length + DeedLitmus.recordCallCases.length + DeedLitmus.runtimeResultCases.length + loans.length + DeedLitmus.recordCases.length + DeedLitmus.stepCases.length + DeedLitmus.pairCases.length +
    DeedLitmus.callCases.length + DeedLitmus.runtimeCases.length + DeedLitmus.resultCases.length +
    DeedLitmus.transferCases.length
  IO.println s!"\n{total - differ} of {total} deed litmus programs get the model's verdict in chapter 13 form"
  -- The JSON form: each program read back from its text is the same
  -- program and gets the same result, message included.
  let shared := Lists.withLists (Integers.withIntegers (Pointers.withPointers (DeedLitmus.withWitnesses (Deeds.withDeeds { env }))))
  let all := DeedLitmus.programs shared ++ KernelLitmus.programs shared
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
  pure (if bad == 0 && differ == 0 && lost == 0 && all.length == total + filledCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + staticCases.length + primCases.length + joinCases.length + dropCases.length + clearCases.length + consumeCases.length + copyCases.length + dropDefCases.length + listCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length then 0 else 1)
