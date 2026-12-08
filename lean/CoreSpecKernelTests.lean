/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on small
programs whose proofs are kernel terms at the sites chapter 13 gives them:
the `gives` proofs at `return`, the `needs` proofs at a call, and the
arguments of the six deed rules, which are steps like any other
(`CoreSpec.Deeds`). Each
accepted program stands beside the same program with one planted mistake,
which must be rejected by the named rule.

  lake env lean --run CoreSpecKernelTests.lean
-/
import Proverb
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev S := Stmt KTm KTy
abbrev Sig := FnSig KTm KTy

def pair : Ty := .named "Pair" [] []
def u8 : Ty := .int 8 false
def v (x : String) : KTm := .var x
def loc (x : String) : Place KTm KTy := .loc x

/-- `fn check(x: bool; h: @(x = true)) -> bool`, a trusted declaration. -/
def checkSig : Sig :=
  { params := [("x", .val, .bool)]
    needs := [{ name := "h", ty := .ty (eq boolTy (v "x") (c "Bool.true")) }]
    ret := .owned .bool }

def program (env : Lean.Environment) : Program :=
  { env
    structs := [{ name := "Pair", fields := [("a", .bool), ("b", .bool)], plain := true }]
    fns := [("check", checkSig)] }

/-- `fn first(p: Pair) -> (bool; pf: @(result = p.<f>))`. -/
def firstSig (f : String) : Sig :=
  { params := [("p", .val, pair)]
    ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") (.field (v "p") f)))] }

/-- `return (copy p.a) [refl]` -/
def firstBody : S :=
  .ret (.copy (.field (loc "p") "a")) [.term (refl boolTy (.field (v "p") "a"))]

/-- `fn five() -> (u8; pf: @(result = <n>))`. -/
def fiveSig (n : Int) : Sig :=
  { params := [], ret := .owned u8
    gives := [("pf", .ty (eq (intTy 8 false) (v "result") (intConst n 8 false)))] }

def fiveBody (n : Int) : S :=
  .ret (.const (.int n 8 false)) [.term (refl (intTy 8 false) (intConst 5 8 false))]

/-- `fn make(x: bool) -> (Pair; pf: @(result.<f> = x))`. -/
def makeSig : Sig :=
  { params := [("x", .val, .bool)], ret := .owned pair
    gives := [("pf", .ty (eq boolTy (.field (v "result") "a") (v "x")))] }

/-- `var p: Pair; p := Pair { a = copy x, b = <b> }; return (move p) [refl]` -/
def makeBody (a : Operand KTm KTy) : S :=
  .var "p" pair
    (.assign (loc "p") (.struct pair [("a", a), ("b", .copy (loc "x"))] [])
      (.ret (.move (loc "p")) [.term (refl boolTy (v "x"))]))

/-- `fn caller() -> bool { var r: bool; r := check(<b>; refl); return (copy r) }` -/
def callerSig : Sig := { params := [], ret := .owned .bool }

def callerBody (b : Bool) : S :=
  .var "r" .bool
    (.assign (loc "r")
      (.call { callee := .fn "check" } [.val (.const (.bool b))]
        [.term (refl boolTy (c "Bool.true"))] [] [])
      (.ret (.copy (loc "r")) []))

/-! ## Deeds: the six rules as steps (`perm.rules`, `core.check.step`) -/

section Deeds
open Proverb.CoreSpec.Kernel.Deeds
/-- The charter of `bool` from the model's litmus programs: `join` is
"or", every stake is valid, and `valid(a)` is `a = a`. -/
def boolWitness : KTm :=
  match Proverb.GenericLitmus.boolCharterWitness with
  | .ok t => embed t
  | .error e => .unrepresented e

def U : KTm := boolTy
def star : KTm := c "Bool.true"
def no : KTm := c "Bool.false"
def W : KTm := boolWitness
def deedOf (x a : KTm) : KTy := deed U W x a
/-- The generic arguments every rule starts with: the carrier and its
witness. -/
def rule (name : String) (rest : List KTm) : Target KTm KTy :=
  { callee := .fn ("Deed::" ++ name), indices := [U, W] ++ rest }
def k (name : String) : LArg KTm KTy := .perm name .val

/-- `fn round<; x, a, b>(; k: Deed(x, join(a, b))) -> (bool; k2: Deed(x, join(a, b)))` -/
def roundSig : Sig :=
  { generic := [("x", .ty (asset U)), ("a", .ty U), ("b", .ty U)]
    params := []
    needs := [{ name := "k", ty := deedOf (v "x") (join U W (v "a") (v "b")), perm := true }]
    ret := .owned .bool
    gives := [("k2", deedOf (v "x") (join U W (v "a") (v "b")))] }

def xab : List KTm := [v "x", v "a", v "b"]
def retTrue (gs : List (LArg KTm KTy)) : S := .ret (.const (.bool true)) gs

/-- `step k1, k2 := split(k); step k3 := join(k1, k2); return true [k3]` -/
def roundBody : S :=
  .step ["k1", "k2"] (rule "split" xab) [k "k"]
    (.step ["k3"] (rule "join" xab) [k "k1", k "k2"] (retTrue [k "k3"]))

/-- Planted: one half is returned as the whole. -/
def roundHalf : S :=
  .step ["k1", "k2"] (rule "split" xab) [k "k"] (retTrue [k "k1"])

/-- Planted: the deed is used after `split` consumed it. -/
def roundTwice : S :=
  .step ["k1", "k2"] (rule "split" xab) [k "k"]
    (.step ["k3", "k4"] (rule "split" xab) [k "k"] (retTrue [k "k1"]))

/-- Planted: the halves are joined and the whole is not passed to `gives`. -/
def roundLeak : S :=
  .step ["k1", "k2"] (rule "split" xab) [k "k"]
    (.step ["k3"] (rule "join" xab) [k "k1", k "k2"] (retTrue []))

/-- `fn drop<; x, a>(; k: Deed(x, a))`, or the same over `Token`, a
permission declared `!Discard`. -/
def dropSig (linear : Bool) : Sig :=
  { generic := [("x", .ty (asset U)), ("a", .ty U)]
    params := []
    needs := [{ name := "k", perm := true
                ty := if linear then .perm "Token" .nil else deedOf (v "x") (v "a") }]
    ret := .owned .bool }

/-- `fn make() -> (bool; x: Asset, k: Deed(x, ()))` -/
def makeDeedSig : Sig :=
  { params := [], ret := .owned .bool
    gives := [("x", .ty (asset U)), ("k", deedOf (v "x") star)] }

/-- `step x, k := create<; ()>(proof); return true [x, k]` -/
def makeDeedBody (proof : KTm) : S :=
  .step ["y", "k"] (rule "create" [star]) [.term proof] (retTrue [.term (v "y"), k "k"])

/-- `fn mix<; x, y, a, b>(; k1: Deed(x, a), k2: Deed(y, b)) -> (bool; k: Deed(x, join(a, b)))` -/
def mixSig : Sig :=
  { generic := [("x", .ty (asset U)), ("y", .ty (asset U)), ("a", .ty U), ("b", .ty U)]
    params := []
    needs := [{ name := "k1", ty := deedOf (v "x") (v "a"), perm := true },
              { name := "k2", ty := deedOf (v "y") (v "b"), perm := true }]
    ret := .owned .bool
    gives := [("k", deedOf (v "x") (join U W (v "a") (v "b")))] }

/-- Planted: deeds of two assets are joined. -/
def mixBody : S :=
  .step ["k"] (rule "join" xab) [k "k1", k "k2"] (retTrue [k "k"])

/-- `fn known<; x, a>(; &k: Deed(x, a)) -> (bool; h: @valid(a))` -/
def knownSig : Sig :=
  { generic := [("x", .ty (asset U)), ("a", .ty U)]
    params := []
    needs := [{ name := "k", mode := .shr, ty := deedOf (v "x") (v "a"), perm := true }]
    ret := .owned .bool
    gives := [("h", .ty (valid U W (v "a")))] }

/-- `step h := validate(&k); return true [h]` -/
def knownBody (proof : KTm) : S :=
  .step ["h"] (rule "validate" [v "x", v "a"]) [.perm "k" .shr] (retTrue [.term proof])

/-- `fn change<; x, a, b>(; k: Deed(x, a)) -> (bool; k2: Deed(x, b))` -/
def changeSig : Sig :=
  { generic := [("x", .ty (asset U)), ("a", .ty U), ("b", .ty U)]
    params := []
    needs := [{ name := "k", ty := deedOf (v "x") (v "a"), perm := true }]
    ret := .owned .bool
    gives := [("k2", deedOf (v "x") (v "b"))] }

/-- `step k2 := update(k, frame); return true [k2]` -/
def changeBody (frame : KTm) : S :=
  .step ["k2"] (rule "update" xab) [k "k", .term frame] (retTrue [k "k2"])

/-- In this charter every stake is valid, so every update preserves every
frame. -/
def anyFrame : KTm :=
  .lam U (.lam (valid U W (join U W (v "a") (.bound 0))) (refl U (join U W (v "b") (.bound 1))))

/-- `fn two<; x>(; &k1: Deed(x, false), &k2: Deed(x, true)) -> (bool; h: @valid(join(false, true)))` -/
def twoSig : Sig :=
  { generic := [("x", .ty (asset U))]
    params := []
    needs := [{ name := "k1", mode := .shr, ty := deedOf (v "x") no, perm := true },
              { name := "k2", mode := .shr, ty := deedOf (v "x") star, perm := true }]
    ret := .owned .bool
    gives := [("h", .ty (valid U W (join U W no star)))] }

/-- `step h := validate_two<; x, false, <b>>(&k1, &<second>; ne); return true [h]` -/
def twoBody (second : String) (b : KTm) : S :=
  .step ["h"] (rule "validate_two" [v "x", no, b])
    [.perm "k1" .shr, .perm second .shr, .term (embed Proverb.GenericLitmus.falseNotTrue)]
    (retTrue [.term (v "h")])

/-! ### A permission record: its two steps (`perm.record`, `core.syntax.steps`) -/

/-- `perm Box(x: Asset) { tag: bool; d: Deed(x, ()) }` -/
def box : PermRecord :=
  { name := "Box"
    indices := [("x", asset U)]
    values := [("tag", boolTy)]
    fields := [("d", deedOf (v "x") star)] }

def boxTy : KTy := box.type [v "x"]
def tagged (b : Bool) : KTm :=
  .record (box.shape [v "x"]) (.ofList [c (if b then "Bool.true" else "Bool.false")])

/-- `fn wrap<; x>(; k: Deed(x, ())) -> (bool; r: Box(x), pf: @(r = Box { tag: <b> }))` -/
def wrapSig (b : Bool) : Sig :=
  { generic := [("x", .ty (asset U))]
    params := []
    needs := [{ name := "k", ty := deedOf (v "x") star, perm := true }]
    ret := .owned .bool
    gives := [("r", boxTy),
      ("pf", .ty (apps (c "Eq" [1]) [.shapeTy (box.shape [v "x"]), v "r", tagged b]))] }

/-- `step r, e := Box::new<; x>(true; k); return true [r, e]` -/
def wrapBody (deed : String) : S :=
  .step ["r1", "e"] { callee := .fn "Box::new", indices := [v "x"] }
    [.term (c "Bool.true"), k deed] (retTrue [k "r1", .term (v "e")])

/-- `fn unwrap<; x>(; r: Box(x)) -> (bool; k: Deed(x, ()))` -/
def unwrapSig : Sig :=
  { generic := [("x", .ty (asset U))]
    params := []
    needs := [{ name := "r", ty := boxTy, perm := true }]
    ret := .owned .bool
    gives := [("k", deedOf (v "x") star)] }

def openBox (bind : String) (rest : S) : S :=
  .step [bind] { callee := .fn "Box::open", indices := [v "x"] } [k "r"] rest

end Deeds

structure Case where
  name : String
  sig : Sig
  body : S
  /-- The rule that rejects, or `"ok"`. -/
  expect : String

def cases : List Case := [
  ⟨"a field's value is proved at return", firstSig "a", firstBody, "ok"⟩,
  ⟨"the proof is of another field", firstSig "b", firstBody, "core.check.join"⟩,
  ⟨"an integer constant is its snapshot", fiveSig 5, fiveBody 5, "ok"⟩,
  ⟨"the proof is of another constant", fiveSig 6, fiveBody 5, "core.check.join"⟩,
  ⟨"a constant out of range", fiveSig 5, fiveBody 300, "core.check.literal"⟩,
  ⟨"a field of a struct value built here", makeSig, makeBody (.copy (loc "x")), "ok"⟩,
  ⟨"the field holds another value", makeSig, makeBody (.const (.bool true)), "core.check.join"⟩,
  ⟨"a needs proof at a call", callerSig, callerBody true, "ok"⟩,
  ⟨"the needs proof is of another argument", callerSig, callerBody false, "core.check.call"⟩,
  ⟨"a deed split and joined again", roundSig, roundBody, "ok"⟩,
  ⟨"half a deed returned as the whole", roundSig, roundHalf, "core.check.step"⟩,
  ⟨"a deed used after split consumed it", roundSig, roundTwice, "core.check.step"⟩,
  ⟨"a deed the signature gives is not passed", roundSig, roundLeak, "core.check.join"⟩,
  ⟨"a deed is not linear and may be dropped", dropSig false, retTrue [], "ok"⟩,
  ⟨"a linear permission may not be dropped", dropSig true, retTrue [], "core.check.return"⟩,
  ⟨"create with a proof of validity", makeDeedSig, makeDeedBody (refl U star), "ok"⟩,
  ⟨"create with another proof", makeDeedSig, makeDeedBody (c "True.intro"), "core.check.step"⟩,
  ⟨"deeds of two assets joined", mixSig, mixBody, "core.check.step"⟩,
  ⟨"validate gives the stake's validity", knownSig, knownBody (v "h"), "ok"⟩,
  ⟨"a proof of validity not from validate", knownSig, knownBody (c "True.intro"), "core.check.join"⟩,
  ⟨"update with a frame proof", changeSig, changeBody anyFrame, "ok"⟩,
  ⟨"update with no frame proof", changeSig, changeBody (c "True.intro"), "core.check.step"⟩,
  ⟨"validate_two on two deeds with different stakes", twoSig, twoBody "k2" star, "ok"⟩,
  ⟨"validate_two on one deed twice", twoSig, twoBody "k1" star, "core.check.step"⟩,
  ⟨"validate_two with equal stakes", twoSig, twoBody "k1" no, "core.check.step"⟩,
  ⟨"a record built from its field, with its snapshot", wrapSig true, wrapBody "k", "ok"⟩,
  ⟨"the snapshot holds another value", wrapSig false, wrapBody "k", "core.check.join"⟩,
  ⟨"a record built from a deed that is not held", wrapSig true, wrapBody "j", "core.check.step"⟩,
  ⟨"a record taken apart", unwrapSig, openBox "k1" (retTrue [k "k1"]), "ok"⟩,
  ⟨"a record taken apart twice", unwrapSig, openBox "k1" (openBox "k2" (retTrue [k "k1"])), "core.check.step"⟩,
  ⟨"a record's field dropped", unwrapSig, retTrue [k "r"], "core.check.step"⟩]

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let base := DeedLitmus.withWitnesses (Deeds.withDeeds (program env))
  let P := { base with records := [box], perms := ("Token", true) :: base.perms }
  let mut bad := 0
  for t in cases do
    let got := match checkFn P t.sig t.body with
      | .ok _ => "ok"
      | .error e => e
    let rule := (got.splitOn ":").head!
    let ok := rule == t.expect
    unless ok do bad := bad + 1
    IO.println s!"{if ok then "ok  " else "FAIL"} {t.name}: {got}"
  IO.println s!"\n{cases.length - bad} of {cases.length} programs behave as specified"
  -- The model's deed litmus programs: its checker on its own syntax, and
  -- this checker on the same programs in chapter 13 form.
  let verdict (e : Except String Unit) : String := match e with
    | .ok _ => "accept"
    | .error e => s!"reject ({e})"
  let agree (name : String) (old new : Except String Unit) : IO Bool := do
    let same := accepted old == accepted new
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
  let shared := DeedLitmus.withWitnesses (Deeds.withDeeds { env })
  let all := DeedLitmus.programs shared
  let mut lost := 0
  for (name, P) in all do
    let same := match P.reread shared.exported with
      | .ok Q =>
        (Lean.toJson Q.exported).compress == (Lean.toJson P.exported).compress &&
          verdict Q.check == verdict P.check
      | .error _ => false
    unless same do
      lost := lost + 1
      IO.println s!"FAIL {name}: the program read back from JSON differs"
  IO.println s!"{all.length - lost} of {all.length} programs survive the JSON form"
  pure (if bad == 0 && differ == 0 && lost == 0 && all.length == total then 0 else 1)
