/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on the
programs of `CoreSpec.KernelLitmus`, each against the rule it expects, and
on the model's deed litmus programs (`CoreSpec.DeedLitmus`), against the
model's own checker on the same programs in its own syntax.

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
import Proverb.CoreSpec.Deeds
import Proverb.CoreSpec.DeedLitmus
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
  .cases payloadShape (.var "p") (.shapeTy payloadShape) (.ofList
    [.variant payloadShape "Empty" (.ofList []),
     .lam (.shapeTy (.scalar (intTy 32 false))) (.variant payloadShape "Full" (.ofList [.var "n"]))])
#guard withPayload payloadShape (.var "p") "Empty" id ==
  .cases payloadShape (.var "p") (.shapeTy payloadShape) (.ofList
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

/-- A partial instantiation that still names a type parameter agrees
with applying both substitutions at once, for every final subject,
including a permission. Both stages use the model's substitution. -/
theorem instantiateNeed_parameter (name a b : String) (mode : Mode) (m : KTm)
    (σ τ : List (String × KTm)) (f g : Ty → Ty) (h : f (.param a) = .param b) :
    let n : NeedsParam KTy := { name, mode, ty := .held m, perm := true }
    let step := instantiateNeed f (KTy.subst σ) n (some (.param a))
    instantiateNeed g (KTy.subst τ) step.1 step.2 =
      instantiateNeed (g ∘ f) (KTy.subst τ ∘ KTy.subst σ) n (some (.param a)) := by
  simp only [instantiateNeed, Function.comp_apply, h]
  rfl

/-- An unresolved associated type keeps its model, subject and mode.
The caller supplies the normalized type after any further substitution. -/
theorem instantiateNeed_associated (name I N : String) (args : List Ty) (is : List KTm)
    (mode : Mode) (m : KTm) :
    let n : NeedsParam KTy := { name, mode, ty := .held m, perm := true }
    let T : Ty := .assoc I N args is
    instantiateNeed id id n (some T) = (n, some T) := by
  rfl

example (m : KTm) (mode : Mode) :
    instantiateNeed id id { name := "x", mode, ty := .held m, perm := true }
      (some (.logical (.root .abort))) =
        ({ name := "x", mode, ty := .root .abort, perm := true }, none) := by
  rfl

example (m : KTm) (mode : Mode) :
    instantiateNeed id id { name := "x", mode, ty := .held m, perm := true }
      (some (.tuple [])) = ({ name := "x", mode, ty := .ty m }, none) := by
  rfl

example (A B : KTy) (lt : KTy → KTy) :
    instantiateNeed id lt { name := "x", mode := .mut, ty := A, perm := true, after := some B } none =
      ({ name := "x", mode := .mut, ty := lt A, perm := true, after := some (lt B) }, none) := by
  rfl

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
    { P with structs := P.structs ++ [{ name := "Tok", fields := [("_seal", .tuple [])], plain := true, phantom }] }
  let tok : Kernel.Ty := .named "Tok" [] []
  for (name, ok) in [
      ("a Phantom struct erases", match Erase.rty (tokP true) tok with
        | .ok .erased => true | _ => false),
      ("a struct not declared Phantom keeps its type", match Erase.rty (tokP false) tok with
        | .ok (.named "Tok" []) => true | _ => false),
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
  for t in staticCases ++ primCases ++ joinCases ++ keepCases ++ dropCases ++ foreignCases ++ scopeCases ++ clearCases ++ consumeCases ++ copyCases ++ permStructCases ++ transportCases ++ erasedPhantomCases ++ bindCases ++ returnedResultCases ++ depTupleCases ++ dropDefCases ++ listCases ++ boundCases ++ seqCases ++ replaceCases ++ unionCases do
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
  for (name, ok) in casesChecks do
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {name}"
  let total := filledCases.length + fillCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + staticCases.length + primCases.length + joinCases.length + keepCases.length + dropCases.length + foreignCases.length + scopeCases.length + clearCases.length + consumeCases.length + copyCases.length + permStructCases.length + transportCases.length + erasedPhantomCases.length + bindCases.length + returnedResultCases.length + depTupleCases.length + dropDefCases.length + listCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length + 12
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
  pure (if bad == 0 && differ == 0 && lost == 0 && all.length == total + filledCases.length + cases.length + arithCases.length + elemCases.length + traitCases.length + staticCases.length + primCases.length + joinCases.length + keepCases.length + dropCases.length + foreignCases.length + scopeCases.length + clearCases.length + consumeCases.length + copyCases.length + permStructCases.length + transportCases.length + erasedPhantomCases.length + bindCases.length + returnedResultCases.length + depTupleCases.length + dropDefCases.length + listCases.length + boundCases.length + seqCases.length + replaceCases.length + unionCases.length then 0 else 1)
