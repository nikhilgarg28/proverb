/-
The chapter 13 checker over the proof kernel (`CoreSpec.Kernel`), on small
programs whose proofs are kernel terms at the sites chapter 13 gives them:
the `gives` proofs at `return` and the `needs` proofs at a call. Each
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
    structs := [("Pair", [("a", .bool), ("b", .bool)], true)]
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
  ⟨"the needs proof is of another argument", callerSig, callerBody false, "core.check.call"⟩]

def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Init }] {}
  let P := program env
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
  pure (if bad == 0 then 0 else 1)
