import Proverb.CoreSpec.DeedLitmus
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists

/-!
# Chapter 13 programs whose proofs are kernel terms

Small programs whose proofs sit at the sites chapter 13 gives them: the
`gives` proofs at `return`, the `needs` proofs at a call, and the arguments
of the six deed rules, which are steps like any other (`CoreSpec.Deeds`).
Each accepted program stands beside the same program with one planted
mistake, which must be rejected by the named rule.

`CoreSpecKernelTests.lean` checks each against its expected rule, and
`Export.lean` writes them to `litmus-chapter13/` beside the deed litmus
programs, so the compiler's checker is compared with the model on them.
-/
namespace Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev S := Stmt KTm KTy
abbrev Sig := FnSig KTm KTy

def pair : Ty := .named "Pair" [] []
def u8 : Ty := .int 8 false false
def v (x : String) : KTm := .var x
def loc (x : String) : Place KTm KTy := .loc x

/-- `fn check(x: bool; h: @(x = true)) -> bool`, a trusted declaration. -/
def checkSig : Sig :=
  { params := [("x", .val, .bool)]
    needs := [{ name := "h", ty := .ty (eq boolTy (v "x") (c "Bool.true")) }]
    ret := .owned .bool }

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
  .ret (.const (.int n 8 false false)) [.term (refl (intTy 8 false) (intConst 5 8 false))]

/-- `fn wide() -> (uW; pf: @(result = n))` returning the constant `n` of
the integer type of width `w`. -/
def wideSig (n : Int) (w : Nat) (signed : Bool) : Sig :=
  { params := [], ret := .owned (.int w signed false)
    gives := [("pf", .ty (eq (intTy w signed) (v "result") (intConst n w signed)))] }

def wideBody (n : Int) (w : Nat) (signed : Bool) : S :=
  .ret (.const (.int n w signed false)) [.term (refl (intTy w signed) (intConst n w signed))]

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

/-! ## Deeds: the six rules as steps (`perm.rules`, `fn.erase`) -/

section Deeds
open Proverb.CoreSpec.Kernel.Deeds
/-- The charter of `bool` from the model's litmus programs: `join` is
"or", every stake is valid, and `valid(a)` is `a = a`. -/
def boolWitness : KTm :=
  embed (charterWitness (.constant "Bool" []) Proverb.GenericLitmus.boolCharterFields)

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
  .erasedCall ["k1", "k2"] (rule "split" xab) [k "k"]
    (.erasedCall ["k3"] (rule "join" xab) [k "k1", k "k2"] (retTrue [k "k3"]))

/-- Planted: one half is returned as the whole. -/
def roundHalf : S :=
  .erasedCall ["k1", "k2"] (rule "split" xab) [k "k"] (retTrue [k "k1"])

/-- Planted: the deed is used after `split` consumed it. -/
def roundTwice : S :=
  .erasedCall ["k1", "k2"] (rule "split" xab) [k "k"]
    (.erasedCall ["k3", "k4"] (rule "split" xab) [k "k"] (retTrue [k "k1"]))

/-- Planted: the halves are joined and the whole is not passed to `gives`. -/
def roundLeak : S :=
  .erasedCall ["k1", "k2"] (rule "split" xab) [k "k"]
    (.erasedCall ["k3"] (rule "join" xab) [k "k1", k "k2"] (retTrue []))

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
  .erasedCall ["y", "k"] (rule "create" [star]) [.term proof] (retTrue [.term (v "y"), k "k"])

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
  .erasedCall ["k"] (rule "join" xab) [k "k1", k "k2"] (retTrue [k "k"])

/-- `fn known<; x, a>(; &k: Deed(x, a)) -> (bool; h: @valid(a))` -/
def knownSig : Sig :=
  { generic := [("x", .ty (asset U)), ("a", .ty U)]
    params := []
    needs := [{ name := "k", mode := .shr, ty := deedOf (v "x") (v "a"), perm := true }]
    ret := .owned .bool
    gives := [("h", .ty (valid U W (v "a")))] }

/-- `step h := validate(&k); return true [h]` -/
def knownBody (proof : KTm) : S :=
  .erasedCall ["h"] (rule "validate" [v "x", v "a"]) [.perm "k" .shr] (retTrue [.term proof])

/-- `fn change<; x, a, b>(; k: Deed(x, a)) -> (bool; k2: Deed(x, b))` -/
def changeSig : Sig :=
  { generic := [("x", .ty (asset U)), ("a", .ty U), ("b", .ty U)]
    params := []
    needs := [{ name := "k", ty := deedOf (v "x") (v "a"), perm := true }]
    ret := .owned .bool
    gives := [("k2", deedOf (v "x") (v "b"))] }

/-- `step k2 := update(k, frame); return true [k2]` -/
def changeBody (frame : KTm) : S :=
  .erasedCall ["k2"] (rule "update" xab) [k "k", .term frame] (retTrue [k "k2"])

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
  .erasedCall ["h"] (rule "validate_two" [v "x", no, b])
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
  .erasedCall ["r1", "e"] { callee := .fn "Box::new", indices := [v "x"] }
    [.term (c "Bool.true"), k deed] (retTrue [k "r1", .term (v "e")])

/-- `fn unwrap<; x>(; r: Box(x)) -> (bool; k: Deed(x, ()))` -/
def unwrapSig : Sig :=
  { generic := [("x", .ty (asset U))]
    params := []
    needs := [{ name := "r", ty := boxTy, perm := true }]
    ret := .owned .bool
    gives := [("k", deedOf (v "x") star)] }

def openBox (bind : String) (rest : S) : S :=
  .erasedCall [bind] { callee := .fn "Box::open", indices := [v "x"] } [k "r"] rest

/-! ### Erased functions (`fn.erase`, `core.check.erase`, RFC 0023) -/

/-- `round`, marked erased, with the result `()`. -/
def erasedRoundSig : Sig :=
  { roundSig with erased := true, ret := .owned (.tuple []) }

def retUnit (gs : List (LArg KTm KTy)) : S := .ret (.const .unit) gs

/-- `split` then `join`, returning `()`. -/
def erasedRound (rest : List (LArg KTm KTy) → S := retUnit) : S :=
  .erasedCall ["k1", "k2"] (rule "split" xab) [k "k"]
    (.erasedCall ["k3"] (rule "join" xab) [k "k1", k "k2"] (rest [k "k3"]))

/-- Planted: a runtime local in an erased body. -/
def erasedWithLocal : S :=
  .var "n" .bool (.assign (.loc "n") (.use (.const (.bool true))) (.endE "n" (erasedRound)))

/-- Planted: an erased body that ends in a loop. -/
def erasedLoop : S :=
  .erasedCall ["k1", "k2"] (rule "split" xab) [k "k"]
    (.loop "l" [] [] [] [] [] (.continue "l" []) (retUnit []))

/-- Planted: an erased body that calls a runtime function. -/
def erasedCallsRuntime : S :=
  .var "r" (.tuple []) (.assign (.loc "r") (.call { callee := .fn "check" } [.val (.const (.bool true))] [] [] [])
    (.endE "r" erasedRound))

/-- Planted: an erased body that aborts. -/
def erasedAborts : S := .abort "k"

/-- A runtime function that takes the address of an erased one. -/
def addressSig : Sig := { params := [], ret := .owned .bool }
def addressBody : S :=
  .var "p" (.fnPtr [] [] (.tuple [])) (.assign (.loc "p") (.use (.fnAddr "Box::open" [] [])) (retTrue []))

end Deeds

/-! ## Enums (`core.check.case`; payload names bound by an equation) -/

/-- `enum Opt { None, Some(bool) }` -/
def optTy : Ty := .named "Opt" [] []
def optShape : Shape :=
  .enum "Opt" (.ofList [("None", positional "Opt::None" []),
    ("Some", positional "Opt::Some" [.scalar boolTy])])
def some_ (t : KTm) : KTm := .variant optShape "Some" (.ofList [t])
def none_ : KTm := .variant optShape "None" .nil
def retBool (b : Bool) : S := .ret (.const (.bool b)) []

/-- `fn peek(o: &Opt) -> bool`: `false` for `None`, the payload for `Some`,
read through `o@Some.0`; or, planted, read in the `None` arm. -/
def peekSig : Sig := { params := [("o", .shr, optTy)], ret := .owned .bool }
def readPayload : S :=
  .var "r" .bool (.assign (.loc "r") (.use (.copy (.field (.payload (loc "o") "Some") "0")))
    (.ret (.copy (loc "r")) []))
def peekBody (planted : Bool) : S :=
  .casePlace false (loc "o") "h"
    [("None", if planted then readPayload else retBool false), ("Some", readPayload)]

/-- `ab: &Abort`, the root permission an `abort` borrows (`core.check.abort`). -/
def abortNeeds : NeedsParam KTy := { name := "ab", mode := .shr, ty := .root .abort, perm := true }

/-- `fn look(o: &Opt) -> (bool; pf: @(o = Some(result)))`: the payload read
through `o@Some.0` is the arm's name `h.0`, so `h` is the proof. -/
def lookSig : Sig :=
  { params := [("o", .shr, optTy)], needs := [abortNeeds], ret := .owned .bool
    gives := [("pf", .ty (eq (.shapeTy optShape) (v "o") (some_ (v "result"))))] }
def lookBody : S :=
  .casePlace false (loc "o") "h"
    [("None", .abort "ab"),
     ("Some", .var "r" .bool (.assign (.loc "r") (.use (.copy (.field (.payload (loc "o") "Some") "0")))
        (.ret (.copy (loc "r")) [.term (v "h")])))]

/-- `fn peek(o: &Opt) -> bool` with both arms jumping to one join point that
lists only `r`: a `case` on a place leaves its content as it was
(`core.check.case`), so `o` agrees at the join. -/
def peekJoinBody : S :=
  let read : S := .assign (.loc "r") (.use (.copy (.field (.payload (loc "o") "Some") "0"))) (.jump "j" [])
  .var "r" .bool (.join "j" [("r", "rv")] [] (.ret (.copy (loc "r")) [])
    (.casePlace false (loc "o") "h"
      [("None", .assign (.loc "r") (.use (.const (.bool false))) (.jump "j" [])), ("Some", read)]))

/-- `fn unwrap(o: Opt) -> (bool; pf: @(o = <expected result>))`: the arm's
fact `h : @(o === Some(h.0))` is the proof. `None` aborts. -/
def unwrapOptSig (expected : KTm) : Sig :=
  { params := [("o", .val, optTy)], needs := [abortNeeds], ret := .owned .bool
    gives := [("pf", .ty (eq (.shapeTy optShape) (v "o") expected))] }
def unwrapOptBody : S :=
  .case (.move (loc "o")) "h"
    [("None", none, .abort "ab"), ("Some", some ["x"], .ret (.copy (loc "x")) [.term (v "h")])]

/-- `fn wrap(b: bool) -> (Opt; pf: @(result = Some(b)))` -/
def wrapOptSig : Sig :=
  { params := [("b", .val, .bool)], ret := .owned optTy
    gives := [("pf", .ty (eq (.shapeTy optShape) (v "result") (some_ (v "b"))))] }
def wrapOptBody (proof : KTm) : S :=
  .var "o" optTy (.assign (.loc "o") (.variant optTy "Some" [.copy (loc "b")] [])
    (.ret (.move (loc "o")) [.term proof]))

/-! ## Pointers (`core.syntax.types`: `Ptr T` is `Copy` and plain) -/

def ptrBool : Ty := .ptr .bool
def ptrSnap : KTm := .app (c "Ptr" []) boolTy

/-- `fn same(p: Ptr<bool>) -> (Ptr<bool>; pf: @(result = p))`: a pointer
copied twice, the second copy returned. -/
def samePtrSig (expected : KTm) : Sig :=
  { params := [("p", .val, ptrBool)], ret := .owned ptrBool
    gives := [("pf", .ty (eq ptrSnap (v "result") expected))] }
def samePtrBody : S :=
  .var "q" ptrBool (.assign (.loc "q") (.use (.copy (loc "p")))
    (.ret (.copy (loc "p")) [.term (refl ptrSnap (v "p"))]))

/-- `fn addr(p: Ptr<bool>, q: Ptr<bool>) -> (Ptr<bool>; pf: @(result.addr = q.addr))`:
returns `p`, so nothing proves it; distinct parameters are not known equal. -/
def addrSig : Sig :=
  { params := [("p", .val, ptrBool), ("q", .val, ptrBool)], ret := .owned ptrBool
    gives := [("pf", .ty (eq (c "Addr" []) (apps (c "Ptr.addr" []) [boolTy, v "result"])
      (apps (c "Ptr.addr" []) [boolTy, v "q"])))] }
def addrBody : S :=
  .ret (.copy (loc "p")) [.term (refl (c "Addr" []) (apps (c "Ptr.addr" []) [boolTy, v "q"]))]

/-- Even when two addresses agree, the cell index of the returned
pointer is the one on the copied pointer. -/
def cellAt (x : String) : KTm := apps (c "Ptr.cell") [boolTy, v x]

def cellSig (which : String) : Sig :=
  let addrAt x := apps (c "Ptr.addr") [boolTy, v x]
  { params := [("p", .val, ptrBool), ("q", .val, ptrBool)], ret := .owned ptrBool
    needs := [{ name := "sameAddr", ty := .ty (eq (c "Addr") (addrAt "p") (addrAt "q")) }]
    gives := [("pf", .ty (eq (c "CellId") (cellAt "result") (cellAt which)))] }

def cellBody : S :=
  .var "copy" ptrBool (.assign (loc "copy") (.use (.copy (loc "p")))
    (.ret (.copy (loc "copy")) [.term (refl (c "CellId") (cellAt "p"))]))

/-! ## Trait members (`core.check.trait`) -/

/-- `trait Flag { type Out; fn get(x: &Self) -> bool; }`; its logical
family is trivial. -/
def flagTrait : TraitDecl :=
  { name := "Flag", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Out"]
    members := [("get", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }

def pairGetSig : Sig := { params := [("x", .shr, pair)], ret := .owned .bool }
def pairGetBody : S := .ret (.copy (.field (loc "x") "a")) []

/-- `impl Flag for Pair { type Out = <out>; get = <f>; }` -/
def flagImpl (out : Ty := .bool) (f : String := "pair_get") : Impl :=
  { ty := pair, trait := "Flag", witness := star, assocTys := [("Out", out)], members := [("get", f)] }

def getOf (T : Ty) (x : String) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Flag" [T] "get" } [.shr (loc x)] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- `fn main(p: Pair) -> bool { Flag::get<Pair>(&p) }` -/
def concreteSig : Sig := { params := [("p", .val, pair)], ret := .owned .bool }
/-- `fn main<T: Flag>(x: &T) -> bool { Flag::get<T>(&x) }` -/
def boundSig (bounds : List Bound) : Sig :=
  { typeParams := [{ name := "T", bounds }], params := [("x", .shr, .param "T")], ret := .owned .bool }
/-- `fn main() -> Flag::Out<Pair> { true }` -/
def outSig : Sig := { params := [], ret := .owned (.assoc "Flag" "Out" [pair] []) }

/-- `T::Out` for the bound `T: Flag`. -/
def outOf (T : Ty) : Ty := .assoc "Flag" "Out" [T] []

/-- `fn id_out<T: Flag>(x: T::Out) -> (T::Out; pf: @(result = x))`: a value
of an associated type of a type parameter has an opaque snapshot type. -/
def idOutSig : Sig :=
  { typeParams := [{ name := "T", bounds := ["Flag"] }], params := [("x", .val, outOf (.param "T"))]
    ret := .owned (outOf (.param "T"))
    gives := [("pf", .ty (eq (.var "T::Flag::Out") (v "result") (v "x")))] }

def idOutBody : S := .ret (.move (loc "x")) [.term (refl (.var "T::Flag::Out") (v "x"))]

/-- `let r = id_out::<Pair>(true); r`, with the fact at `Pair::Out = bool`. -/
def idOutCaller (b : Bool) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .fn "id_out", types := [pair] } [.val (.const (.bool b))] [] ["pf"] [])
      (.ret (.copy (loc "r")) []))

/-- A program-level case: the declarations it changes, its `main`, and the
rule that rejects it, or `"ok"`. -/
structure TraitCase where
  name : String
  impls : List Impl := [flagImpl]
  fns : List (String × Sig) := [("pair_get", pairGetSig)]
  bodies : List (String × S) := [("pair_get", pairGetBody)]
  records : List PermRecord := []
  statics : List StaticDecl := []
  /-- Traits after `Flag`. -/
  traits : List TraitDecl := []
  /-- Declarations that replace the base program's of the same name. -/
  enums : List EnumDecl := []
  structs : List StructDecl := []
  sig : Sig
  body : S
  expect : String
  /-- Logical definitions after the base program's. -/
  definitions : List ProofKernel.Definition := []
  /-- Library declarations bound to prelude inductives. -/
  bound : List (String × BoundDecl) := []
  /-- Logical inductive types after the base program's. -/
  inductives : List ProofKernel.Inductive := []

/-- `struct Wrap<T> { v: T }`. -/
def wrapDecl : StructDecl :=
  { name := "Wrap", typeParams := [{ name := "T" }], fields := [("v", .param "T")], plain := true }
def wrapOf (T : Ty) : Ty := .named "Wrap" [T] []

/-- `impl<T: Flag> Flag for Wrap<T> { type Out = bool; get = wrap_get; }`. -/
def wrapImpl (ps : List TyParam := [{ name := "T", bounds := ["Flag"] }]) (ty : Ty := wrapOf (.param "T")) : Impl :=
  { typeParams := ps, ty, trait := "Flag", witness := star, assocTys := [("Out", .bool)],
    members := [("get", "wrap_get")] }

/-- `fn wrap_get<T: Flag>(x: &Wrap<T>) -> bool { true }`. -/
def wrapGetSig (ps : List TyParam := [{ name := "T", bounds := ["Flag"] }]) : Sig :=
  { typeParams := ps, params := [("x", .shr, wrapOf (.param "T"))], ret := .owned .bool }

/-- Generic implementations (`core.syntax.decls`, `core.check.trait`): an
implementation's parameters are matched against the receiver, its bounds
hold there, and its functions take its parameters first. -/
def genericImplCases : List TraitCase :=
  let case_ (name : String) (recv : Ty) (expect : String) (impls := [flagImpl, wrapImpl])
      (getSig := wrapGetSig) : TraitCase :=
    { name, impls, structs := [wrapDecl],
      fns := [("pair_get", pairGetSig), ("wrap_get", getSig)],
      bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)],
      sig := { params := [("p", .val, recv)], ret := .owned .bool }, body := getOf recv "p", expect }
  [ case_ "a member called at an instance of a generic implementation" (wrapOf pair) "ok",
    case_ "a member called at a nested instance of a generic implementation" (wrapOf (wrapOf pair)) "ok",
    case_ "a generic implementation whose bound does not hold" (wrapOf .bool) "core.check.trait",
    case_ "a generic implementation overlapping a concrete one" (wrapOf pair) "core.check.trait"
      (impls := [flagImpl, wrapImpl, { wrapImpl [] (wrapOf pair) with members := [("get", "pair_get")] }]),
    case_ "a generic implementation whose function does not take its parameters first" (wrapOf pair)
      "core.check.trait" (getSig := { wrapGetSig with typeParams := [{ name := "T" }] }),
    case_ "a generic implementation with a parameter not in its type" pair "core.check.trait"
      (impls := [{ flagImpl with typeParams := [{ name := "U" }] }]) ] ++
  -- A generic implementation's witness over its parameter's bound
  -- (`core.check.trait`): instantiated where the implementation is selected.
  let dictOfSig : Sig :=
    { typeParams := [{ name := "T", bounds := ["Flag"] }], ret := .owned .bool
      gives := [("pf", .ty (eq boolTy (v "result") (v "T::Flag")))] }
  let dictCall (T : Ty) : S :=
    .var "r" .bool
      (.assign (loc "r") (.call { callee := .fn "dict_of", types := [T] } [] [] ["pf"] [])
        (.ret (.copy (loc "r")) [.term (v "pf")]))
  let dictCase (name : String) (witness : KTm) (claim : KTm) (expect : String) : TraitCase :=
    { name, impls := [flagImpl, { wrapImpl with witness }], structs := [wrapDecl]
      fns := [("pair_get", pairGetSig), ("wrap_get", wrapGetSig), ("dict_of", dictOfSig)]
      bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)]
      sig := { ret := .owned .bool, gives := [("h", .ty (eq boolTy (v "result") claim))] }
      body := dictCall (wrapOf pair), expect }
  [ dictCase "a generic implementation's witness from its parameter's, at an instance"
      (v "T::Flag") star "ok",
    dictCase "a generic implementation's witness is its parameter's there, not another value"
      (v "T::Flag") no "core.check.join",
    dictCase "a generic implementation's witness that mentions a variable not in its scope"
      (v "U::Flag") star "core.check.trait" ]

/-- A binder's snapshot type that names a binder outside it
(`core.ty.shape`): `(fun (T : Type) (a : (T,)) => a.0) Nat (5,)` is `5`,
the field's type read where the binder of `a` stands. -/
def shapeLiftCases : List TraitCase :=
  let one (A : KTm) : Shape := positional "()" [.scalar A]
  let first : KTm := .lam (.sort 1) (.lam (.shapeTy (one (.bound 0))) (.field (.bound 0) "0"))
  let at5 : KTm := apps first [c "Nat", .record (one (c "Nat")) (.cons (.nat 5) .nil)]
  let case_ (name : String) (claim : KTm) (expect : String) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig)], bodies := [("pair_get", pairGetBody)]
      sig := { ret := .owned .bool, gives := [("h", .ty (eq (c "Nat") at5 claim))] }
      body := .ret (.const (.bool true)) [.term (apps (c "Eq.refl" [1]) [c "Nat", claim])], expect }
  [ case_ "a binder's snapshot type naming an outer binder, read under the binder" (.nat 5) "ok",
    case_ "a binder's snapshot type naming an outer binder gives that field, not another" (.nat 6)
      "core.check.join" ]

/-- `struct Owned<; a: Nat> { b: bool }`: an index outside type identity. -/
def ownedDecl : StructDecl :=
  { name := "Owned", indices := ["a"], fields := [("b", .bool)], plain := true }
def ownedOf (a : KTm) : Ty := .named "Owned" [] [a]

/-- `trait Tagged<; by: Nat> { fn tag(x: &Self) -> bool; }`. -/
def taggedTrait : TraitDecl :=
  { name := "Tagged", interface := .lam (.sort 1) boolTy, indices := [("by", .ty (c "Nat"))]
    members := [("tag", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }

/-- `impl<; a: Nat> Tagged<; a> for Owned<; a> { tag = owned_tag; }`. -/
def taggedImpl (traitIndices : List KTm := [v "a"]) (ty : Ty := ownedOf (v "a")) : Impl :=
  { indices := [("a", .ty (c "Nat"))], ty, trait := "Tagged", witness := star, traitIndices,
    members := [("tag", "owned_tag")] }

/-- `fn owned_tag<; a: Nat>(x: &Owned<; a>) -> bool { x.b }`. -/
def ownedTagSig (generic : List (String × KTy) := [("a", .ty (c "Nat"))]) : Sig :=
  { generic, params := [("x", .shr, ownedOf (v "a"))], ret := .owned .bool }

/-- `fn tagged_at<T: Tagged<; n>; n: Nat>(x: &T) -> bool { Tagged<T; n>::tag(x) }`:
a bound that names the function's own index. -/
def taggedAtSig : Sig :=
  { typeParams := [{ name := "T", bounds := [{ trait := "Tagged", indices := [v "n"] }] }]
    generic := [("n", .ty (c "Nat"))], params := [("x", .shr, .param "T")], ret := .owned .bool }

/-- `fn tagged_any<T: Tagged>(x: &T) -> bool { true }`: a bound on an
indexed trait that gives none of its indices. -/
def taggedAnySig : Sig :=
  { typeParams := [{ name := "T", bounds := ["Tagged"] }], params := [("x", .shr, .param "T")],
    ret := .owned .bool }

/-- `Tagged<T; i>::tag(&x)`. -/
def tagOf (T : Ty) (i : KTm) (x : String) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Tagged" [T] "tag" [i] } [.shr (loc x)] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- Logical indices of traits and implementations (`core.check.trait`,
`gen.impl.coherence`): an implementation is selected by types, its indices
take the terms its head stands at, and every other index position must
agree; its functions take its indices first. -/
def indexCases : List TraitCase :=
  let case_ (name : String) (sig : Sig) (body : S) (expect : String) (impls := [taggedImpl])
      (tagSig := ownedTagSig) : TraitCase :=
    { name, impls, traits := [taggedTrait], structs := [ownedDecl],
      fns := [("pair_get", pairGetSig), ("owned_tag", tagSig), ("tagged_at", taggedAtSig),
        ("tagged_any", taggedAnySig)],
      bodies := [("pair_get", pairGetBody), ("owned_tag", .ret (.copy (.field (loc "x") "b")) []),
        ("tagged_at", tagOf (.param "T") (v "n") "x"), ("tagged_any", retBool true)],
      sig, body, expect }
  -- `tagged_at::<Owned<; 3>; i>(&p)`
  let taggedAt (i : KTm) : S :=
    .var "r" .bool
      (.assign (loc "r") (.call { callee := .fn "tagged_at", types := [ownedOf (.nat 3)], indices := [i] }
          [.shr (loc "p")] [] [] [])
        (.ret (.copy (loc "r")) []))
  let concrete : Sig := { params := [("p", .val, ownedOf (.nat 3))], ret := .owned .bool }
  let generic (bound : List KTm) : Sig :=
    { typeParams := [{ name := "T", bounds := [{ trait := "Tagged", indices := bound }] }]
      generic := [("b", .ty (c "Nat"))], params := [("x", .shr, .param "T")], ret := .owned .bool }
  [ case_ "a member called at the indices its implementation's head fixes" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "ok",
    case_ "a member called at a trait index its implementation's head does not agree with" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 4) "p") "core.check.trait",
    case_ "a member called through a bound at its indices" (generic [v "b"])
      (tagOf (.param "T") (v "b") "x") "ok",
    case_ "a member called through a bound at other indices" (generic [v "b"])
      (tagOf (.param "T") (.nat 0) "x") "core.check.trait",
    case_ "a generic function whose bound names its index, called at the implementation's index"
      concrete (taggedAt (.nat 3)) "ok",
    case_ "a generic function whose bound names its index, called at another index"
      concrete (taggedAt (.nat 4)) "core.check.trait",
    case_ "a bound that gives none of its trait's indices" concrete
      (.var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "tagged_any", types := [ownedOf (.nat 3)] }
            [.shr (loc "p")] [] [] [])
          (.ret (.copy (loc "r")) []))) "core.check.trait",
    case_ "two implementations whose heads differ only in indices" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait"
      (impls := [taggedImpl, { taggedImpl [.nat 1] (ownedOf (.nat 1)) with indices := [] }]),
    case_ "an implementation's function that does not take its indices first" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait" (tagSig := ownedTagSig []),
    case_ "an implementation index that its head does not fix" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait"
      (impls := [taggedImpl [.nat 0] (ownedOf (.nat 0))]),
    case_ "an implementation whose witness uses one of its indices" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait"
      (impls := [{ taggedImpl with witness := apps (c "Nat.succ" []) [v "a"] }]) ]

/-- `trait Strict: Flag {}`: no members of its own. -/
def strictTrait (supers : List Bound := ["Flag"]) : TraitDecl :=
  { name := "Strict", interface := .lam (.sort 1) boolTy, supers }

def strictImpl (ps : List TyParam := []) (ty : Ty := pair) : Impl :=
  { typeParams := ps, ty, trait := "Strict", witness := star }

/-- Supertraits (`core.check.trait`): a bound brings its supertraits, and an
implementation needs one of each supertrait for its type. -/
def superCases : List TraitCase :=
  let strictT : List TyParam := [{ name := "T", bounds := ["Strict"] }]
  let base : TraitCase :=
    { name := "", traits := [strictTrait], impls := [flagImpl, strictImpl], sig := boundSig ["Strict"],
      body := getOf (.param "T") "x", expect := "ok" }
  [ { base with name := "a member of a supertrait called through a bound" },
    { base with name := "a member of a trait called through a bound on another trait"
                traits := [strictTrait []], expect := "core.check.trait" },
    { base with name := "an implementation whose type does not implement its supertrait"
                impls := [strictImpl], sig := concreteSig, body := getOf pair "p", expect := "core.check.trait" },
    { base with name := "a generic implementation whose supertrait holds through its bound"
                structs := [wrapDecl], impls := [flagImpl, wrapImpl, strictImpl, strictImpl strictT (wrapOf (.param "T"))]
                fns := [("pair_get", pairGetSig), ("wrap_get", wrapGetSig)]
                bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)] },
    { base with name := "a trait that is its own supertrait"
                traits := [strictTrait ["Flag", "Strict"]], expect := "core.check.trait" } ]

/-- `fn fixed<T: Flag<Out = bool>>(x: T::Out) -> bool { x }`: a bound that
fixes an associated type. -/
def fixedSig (bound : Bound := { trait := "Flag", bindings := [("Out", .bool)] }) : Sig :=
  { typeParams := [{ name := "T", bounds := [bound] }], params := [("x", .val, outOf (.param "T"))]
    ret := .owned .bool }

/-- `let r = fixed::<T>(true); r`. -/
def fixedCall (T : Ty) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .fn "fixed", types := [T] } [.val (.const (.bool true))] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- Equality bounds `T: Flag<Out = bool>` (`core.ty.assoc`,
`core.check.trait`): under the bound, `T::Out` is `bool`; at a call, and
for an implementation whose trait's supertrait fixes it, the selected
implementation must give that type. -/
def bindingCases : List TraitCase :=
  let strictFixed := strictTrait [{ trait := "Flag", bindings := [("Out", .bool)] }]
  let base : TraitCase :=
    { name := "", fns := [("pair_get", pairGetSig), ("fixed", fixedSig)]
      bodies := [("pair_get", pairGetBody), ("fixed", .ret (.copy (loc "x")) [])]
      sig := callerSig, body := fixedCall pair, expect := "ok" }
  [ { base with name := "an associated type a bound fixes is that type", body := retBool true },
    { base with name := "an associated type of a bound that fixes none stays opaque"
                fns := [("pair_get", pairGetSig), ("fixed", fixedSig "Flag")], body := retBool true
                expect := "core.check.copy" },
    { base with name := "a bound that fixes an associated type to itself"
                fns := [("pair_get", pairGetSig),
                  ("fixed", fixedSig { trait := "Flag", bindings := [("Out", outOf (.param "T"))] })]
                body := retBool true, expect := "core.check.copy" },
    { base with name := "a call where the implementation gives the type the bound fixes"
                body := fixedCall pair },
    { base with name := "a call where the implementation gives another type than the bound fixes"
                impls := [flagImpl (.int 8 false false)], expect := "core.check.trait" },
    { base with name := "an associated type a supertrait's bound fixes"
                traits := [strictFixed], impls := [flagImpl, strictImpl]
                fns := [("pair_get", pairGetSig), ("fixed", fixedSig "Strict")] },
    { base with name := "an implementation whose supertrait's bound fixes another type"
                traits := [strictFixed], impls := [flagImpl (.int 8 false false), strictImpl]
                fns := [("pair_get", pairGetSig), ("fixed", fixedSig "Strict")]
                body := retBool true, expect := "core.check.trait" } ]

/-- `trait Dflt { fn get(x: &Self) -> bool { true } }`: a member with a
default body, the function `dflt_get<Self: ?Discard + Dflt>`: any type may
implement the trait, so the body's `Self` may be linear. -/
def dfltTrait (defaults : List (String × String) := [("get", "dflt_get")]) : TraitDecl :=
  { name := "Dflt", interface := .lam (.sort 1) boolTy, defaults
    members := [("get", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }

def dfltGetSig (ps : List TyParam := [{ name := "Self", bounds := ["Dflt"], maybeLinear := true }]) : Sig :=
  { typeParams := ps, params := [("x", .shr, .param "Self")], ret := .owned .bool }

/-- Default member bodies (`core.check.trait`): an implementation that
names no function for a member uses the trait's default. -/
def defaultCases : List TraitCase :=
  let call : S :=
    .var "r" .bool
      (.assign (loc "r") (.call { callee := .member "Dflt" [pair] "get" } [.shr (loc "p")] [] [] [])
        (.ret (.copy (loc "r")) []))
  let base : TraitCase :=
    { name := "", traits := [dfltTrait], impls := [flagImpl, { ty := pair, trait := "Dflt", witness := star }]
      fns := [("pair_get", pairGetSig), ("dflt_get", dfltGetSig)]
      bodies := [("pair_get", pairGetBody), ("dflt_get", retBool true)]
      sig := concreteSig, body := call, expect := "ok" }
  [ { base with name := "a member called where the implementation uses the default" },
    { base with name := "a default body that does not take Self first"
                fns := [("pair_get", pairGetSig), ("dflt_get", dfltGetSig [])], expect := "core.check.trait" },
    { base with name := "a default body whose Self may not be linear"
                fns := [("pair_get", pairGetSig), ("dflt_get", dfltGetSig [{ name := "Self", bounds := ["Dflt"] }])],
                expect := "core.check.trait" },
    { base with name := "a default body for something that is not a member"
                traits := [{ dfltTrait [("get", "dflt_get"), ("other", "dflt_get")] with }], expect := "core.check.trait" },
    { base with name := "an implementation that names no function for a member with no default"
                traits := [dfltTrait []], expect := "core.check.trait" } ]

/-- `trait Pick<R> { fn pick(x: &Self) -> bool; }`, implemented for
`Pair` at `u8` and at `u16`: a trait with an argument, bounded at one. -/
def pickTrait : TraitDecl :=
  { name := "Pick", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["R"]
    members := [("pick", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }

def pickImpl (R : Ty) : Impl :=
  { ty := pair, trait := "Pick", witness := star, args := [R], members := [("pick", "pair_get")] }

def pickOf (T R : Ty) (x : String) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Pick" [T, R] "pick" } [.shr (loc x)] [] [] [])
      (.ret (.copy (loc "r")) []))

def pickCase (name : String) (bound : List Bound) (T R : Ty) (x : String) (expect : String)
    (sig : Sig := boundSig bound) : TraitCase :=
  { name, traits := [pickTrait], impls := [flagImpl, pickImpl u8, pickImpl (.int 16 false false)], sig,
    body := pickOf T R x, expect }

/-- `Pick` whose interface is the argument's model type, so a witness is
a value of it: the witness is checked at the implementation's argument's
model (`core.check.trait`). -/
def pickValued (w8 w16 : KTm) (expect : String) (name : String) : TraitCase :=
  { pickCase name [] pair u8 "p" expect (sig := concreteSig) with
    traits := [{ pickTrait with interface := .lam (.sort 1) (.lam (.sort 1) (.bound 0)) }],
    impls := [flagImpl, { pickImpl u8 with witness := w8 }, { pickImpl (.int 16 false false) with witness := w16 }] }

/-- `Pick` at a tuple argument whose interface is its model: the tuple of
its components' models, a component without a model of its own (`bool`)
by its snapshot type (`types.logical.model.structural`). -/
def pickTuple (w : KTm) (expect : String) (name : String) : TraitCase :=
  let tup : Ty := .tuple [u8, .bool]
  { pickCase name [] pair tup "p" expect (sig := concreteSig) with
    traits := [{ pickTrait with interface := .lam (.sort 1) (.lam (.sort 1) (.bound 0)) }],
    impls := [flagImpl, { pickImpl tup with witness := w }] }

/-- `Wrap<T>`'s own model, `T::model`, read by `wrap_model`, a definition
over `T`'s three logical variables and a snapshot that reads its field `v`
by `T::model_of` (`types.logical.model.replace`). -/
def wrapModelDef : ProofKernel.Definition :=
  let L := typeVarContext "T"
  let (names, types) := telescope [] L
  let shape := Shape.record "Wrap" (.ofList [("v", .scalar (.var "T"))])
  let value := lower [] L names [] (.lam (.shapeTy shape) (.app (.var (modelFnName "T")) (.field (.bound 0) "v")))
  let type := lower [] L names [] (.pi (.shapeTy shape) (.var (modelName "T")))
  match value, type with
  | .ok v, .ok t => { name := "wrap_model", type := closePi types t, value := closeLam types v }
  | _, _ => { name := "wrap_model", type := .sort 0, value := .sort 0 }

/-- `wrap_model` written with bound variables only, as elaboration writes a
definition: the snapshot's field type names `T` by the index it has at the
snapshot binder, one binder outside the body that reads the field. -/
def wrapModelBoundDef : ProofKernel.Definition :=
  let shape := Shape.record "Wrap" (.ofList [("v", .scalar (.bound 2))])
  let telescope (body : KTm) (last : KTm → KTm → KTm) :=
    KTm.lam (.sort 1) (.lam (.sort 1) (.lam (.pi (.bound 1) (.bound 1)) (last (.shapeTy shape) body)))
  let value := lower [] [] [] [] (telescope (.app (.bound 1) (.field (.bound 0) "v")) .lam)
  let type := lower [] [] [] []
    (.pi (.sort 1) (.pi (.sort 1) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.shapeTy shape) (.bound 2)))))
  match value, type with
  | .ok v, .ok t => { name := "wrap_model", type := t, value := v }
  | _, _ => { name := "wrap_model", type := .sort 0, value := .sort 0 }

def ownWrap : StructDecl :=
  { wrapDecl with own := some { ty := .var (modelName "T"), fn := "wrap_model" } }

/-- `Pick` at a `Wrap<u8>` argument whose interface is its model: with its
own model, the model of `u8`. -/
def pickOwn (w : KTm) (expect : String) (name : String) (decl : StructDecl := ownWrap)
    (defn : ProofKernel.Definition := wrapModelDef) : TraitCase :=
  let arg := wrapOf u8
  { pickCase name [] pair arg "p" expect (sig := concreteSig) with
    traits := [{ pickTrait with interface := .lam (.sort 1) (.lam (.sort 1) (.bound 0)) }],
    impls := [flagImpl, { pickImpl arg with witness := w }],
    structs := [decl], definitions := [defn] }

/-- `struct Cap<T> { captured: ModelOf<T> }`: a logical field of its type
parameter's model type (`types.logical.model`). -/
def capDecl : StructDecl :=
  { name := "Cap", typeParams := [{ name := "T" }],
    fields := [("captured", .logical (.ty (.var (modelName "T"))))], plain := true }

/-- `fn main(c: Cap<u8>) -> (bool; pf: @(c.captured === c.captured : A))`
proved by reflexivity at `A`: the field is the model of `u8`, a `Nat`,
not its snapshot type. -/
def capCase (A : KTm) (expect : String) (name : String) : TraitCase :=
  let cap := KTm.field (v "c") "captured"
  { name, structs := [capDecl], expect, body := .ret (.const (.bool true)) [.term (refl A cap)],
    sig := { params := [("c", .val, .named "Cap" [u8] [])], ret := .owned .bool
             gives := [("pf", .ty (eq A cap cap))] } }

def tupleModel (a : KTm) : KTm :=
  .record (positional "()" [.scalar (c "Nat"), .scalar boolTy]) (.ofList [a, c "Bool.true"])

def tupleSnapshot (a : KTm) : KTm :=
  .record (positional "()" [.scalar (intTy 8 false), .scalar boolTy]) (.ofList [a, c "Bool.true"])

/-- `T::Token` for the bound `T: Guard`. -/
def tokenOf (T : Ty) : Ty := .assoc "Guard" "Token" [T] []

/-- The entry `t: &T::Token` over a type not yet known (`core.entry.held`). -/
def heldToken (T : String) : NeedsParam KTy :=
  { name := "t", mode := .shr, ty := .held (.var s!"{T}::Guard::Token"), perm := true }

/-- `trait Guard { type Token; fn fail(x: &Self) -> bool needs(t: &Self::Token); }` -/
def guardTrait : TraitDecl :=
  { name := "Guard", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Token"]
    members := [("fail", { params := [("x", .shr, .param "Self")], needs := [heldToken "Self"]
                           held := [("t", tokenOf (.param "Self"))], ret := .owned .bool })] }

/-- `impl Guard for Pair { type Token = <token>; fail = pair_fail; }` -/
def guardImpl (token : Ty) : Impl :=
  { ty := pair, trait := "Guard", witness := star, assocTys := [("Token", token)], members := [("fail", "pair_fail")] }

/-- `fn pair_fail(x: &Pair) -> bool needs(<t>) { true }` -/
def pairFailSig (t : NeedsParam KTy) : Sig :=
  { params := [("x", .shr, pair)], needs := [t], ret := .owned .bool }

/-- `Guard::fail<T>(&x; t)`. -/
def failOf (T : Ty) (x : String) (t : LArg KTm KTy) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Guard" [T] "fail" } [.shr (loc x)] [t] [] [])
      (.ret (.copy (loc "r")) []))

/-- `through::<Pair>(&p; t)`. -/
def throughOf (t : LArg KTm KTy) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .fn "through", types := [pair] } [.shr (loc "p")] [t] [] [])
      (.ret (.copy (loc "r")) []))

/-- An entry over a type not yet known (`core.entry.held`): it is a
permission where the type is a permission type, a logical value where the
type is known, and opaque, passed only as itself, where it is not. -/
def heldCases : List TraitCase :=
  let abortT : Ty := .logical (.root .abort)
  let unitArg : NeedsParam KTy := { name := "t", mode := .shr, ty := .ty unitTy }
  let base (token : Ty) (t : NeedsParam KTy) : TraitCase :=
    { name := "", traits := [guardTrait], impls := [flagImpl, guardImpl token]
      fns := [("pair_get", pairGetSig), ("pair_fail", pairFailSig t)]
      bodies := [("pair_get", pairGetBody), ("pair_fail", retBool true)]
      sig := { concreteSig with needs := [{ abortNeeds with name := "t" }] }
      body := failOf pair "p" (.perm "t" .shr), expect := "ok" }
  let generic : Sig :=
    { typeParams := [{ name := "T", bounds := ["Guard"] }], params := [("x", .shr, .param "T")]
      needs := [heldToken "T"], held := [("t", tokenOf (.param "T"))], ret := .owned .bool }
  [ { base abortT { abortNeeds with name := "t" } with
        name := "an entry over an associated type that is a permission type is that permission" },
    { base .bool unitArg with
        name := "an entry over an associated type that is not a permission is a logical value"
        impls := [flagImpl, guardImpl (.tuple [])], sig := concreteSig
        body := failOf pair "p" (.term (c "PUnit.unit" [1])) },
    { base abortT unitArg with
        name := "an implementation whose entry is a value where the trait's is a permission"
        expect := "core.check.trait" },
    { base abortT { abortNeeds with name := "t" } with
        name := "an opaque entry passed as itself", sig := generic
        body := failOf (.param "T") "x" (.perm "t" .shr) },
    { base abortT { abortNeeds with name := "t" } with
        name := "an opaque entry is not a term", sig := generic
        body := failOf (.param "T") "x" (.term (v "t")), expect := "core.check.call" },
    { base abortT { abortNeeds with name := "t" } with
        name := "a generic function's opaque entry is a permission at a call that makes it one"
        fns := [("pair_get", pairGetSig), ("pair_fail", pairFailSig { abortNeeds with name := "t" }),
          ("through", generic)]
        bodies := [("pair_get", pairGetBody), ("pair_fail", retBool true),
          ("through", failOf (.param "T") "x" (.perm "t" .shr))]
        body := throughOf (.perm "t" .shr) },
    { base .bool unitArg with
        name := "a generic function's opaque entry is a value at a call that makes it one"
        impls := [flagImpl, guardImpl (.tuple [])], sig := concreteSig
        fns := [("pair_get", pairGetSig), ("pair_fail", pairFailSig unitArg), ("through", generic)]
        bodies := [("pair_get", pairGetBody), ("pair_fail", retBool true),
          ("through", failOf (.param "T") "x" (.perm "t" .shr))]
        body := throughOf (.term (c "PUnit.unit" [1])) },
    { base abortT { abortNeeds with name := "t" } with
        name := "a generic function's entry that a call makes a permission is not a term"
        fns := [("pair_get", pairGetSig), ("pair_fail", pairFailSig { abortNeeds with name := "t" }),
          ("through", generic)]
        bodies := [("pair_get", pairGetBody), ("pair_fail", retBool true),
          ("through", failOf (.param "T") "x" (.perm "t" .shr))]
        body := throughOf (.term (c "PUnit.unit" [1])), expect := "core.check.call" } ]

def traitCases : List TraitCase := [
  capCase (c "Nat") "ok" "a field of a type parameter's model type is the type argument's model",
  capCase (intTy 8 false) "core.check.join"
    "a field of a type parameter's model type is not the type argument's snapshot",
  pickOwn (.nat 0) "ok"
    "an implementation's witness at a struct with its own model is a value of that model",
  pickOwn (.nat 0) "ok" (defn := wrapModelBoundDef)
    "a struct's own model read by a definition whose binders are indices",
  pickOwn (.nat 0) "core.check.trait" (decl := wrapDecl)
    "an implementation's witness at a struct without its own model is not its argument's model",
  pickOwn (c "Bool.true") "core.check.trait"
    (decl := { wrapDecl with own := some { ty := boolTy, fn := "wrap_model" } })
    "a struct's own model read by a definition of another type",
  pickTuple (tupleModel (.nat 0)) "ok"
    "an implementation's witness at a tuple argument is a tuple of its components' models",
  pickTuple (tupleSnapshot (intConst 0 8 false)) "core.check.trait"
    "an implementation's witness at a tuple argument is not its snapshot",
  { name := "a member called at a concrete receiver", sig := concreteSig, body := getOf pair "p", expect := "ok" },
  pickValued (.nat 0) (.nat 0) "ok"
    "an implementation's witness has the interface at its argument",
  pickValued (apps (c "Int.ofNat") [.nat 0]) (.nat 0) "core.check.trait"
    "an implementation's witness has the interface at another argument",
  pickValued (intConst 0 8 false) (.nat 0) "core.check.trait"
    "an implementation's witness has the interface at its argument's snapshot type",
  { pickCase "an implementation's witness of another type" [] pair u8 "p" "core.check.trait"
      (sig := concreteSig) with
    impls := [flagImpl, { pickImpl u8 with witness := c "Nat.zero" }, pickImpl (.int 16 false false)] },
  pickCase "a member called through a bound with an argument" [{ trait := "Pick", args := [u8] }]
    (.param "T") u8 "x" "ok",
  pickCase "a member called through a bound at another argument" [{ trait := "Pick", args := [u8] }]
    (.param "T") (.int 16 false false) "x" "core.check.trait",
  pickCase "a member at a concrete receiver and an implemented argument" [] pair (.int 16 false false) "p" "ok"
    (sig := concreteSig),
  pickCase "a member at a concrete receiver and an argument with no implementation" [] pair (.int 32 false false)
    "p" "core.check.trait" (sig := concreteSig),
  { name := "a member called at a receiver with no implementation", impls := [], sig := concreteSig,
    body := getOf pair "p", expect := "core.check.trait" },
  { name := "a member called through a bound", sig := boundSig ["Flag"], body := getOf (.param "T") "x",
    expect := "ok" },
  { name := "a member called at a type parameter without the bound", sig := boundSig [],
    body := getOf (.param "T") "x", expect := "core.check.trait" },
  { name := "an associated type is the implementation's", sig := outSig, body := retBool true, expect := "ok" },
  { name := "an associated type given as another type", impls := [flagImpl (.int 8 false false)], sig := outSig,
    body := retBool true, expect := "core.check.return" },
  { name := "an implementation's function with another signature",
    fns := [("pair_get", { pairGetSig with params := [("x", .val, pair)] })],
    bodies := [("pair_get", .ret (.copy (.field (loc "x") "a")) [])],
    sig := concreteSig, body := getOf pair "p", expect := "core.check.trait" },
  { name := "an implementation that names no function for a member",
    impls := [{ flagImpl with members := [] }], sig := concreteSig, body := getOf pair "p",
    expect := "core.check.trait" },
  { name := "an implementation that gives no associated type",
    impls := [{ flagImpl with assocTys := [] }], sig := concreteSig, body := getOf pair "p",
    expect := "core.check.trait" },
  { name := "two implementations for one type", impls := [flagImpl, flagImpl], sig := concreteSig,
    body := getOf pair "p", expect := "core.check.trait" },
  -- `isize` and `i64` are distinct types of one layout (`core.type.int`).
  { pickCase "implementations at a pointer-sized and a fixed-width integer" [] pair (.int 64 true true) "p" "ok"
      (sig := concreteSig) with
    impls := [flagImpl, pickImpl (.int 64 true false), pickImpl (.int 64 true true)] },
  { pickCase "a pointer-sized integer is not the fixed-width one" [] pair (.int 64 true true) "p"
      "core.check.trait" (sig := concreteSig) with
    impls := [flagImpl, pickImpl (.int 64 true false)] },
  { name := "a value of an associated type of a type parameter",
    fns := [("pair_get", pairGetSig), ("id_out", idOutSig)],
    bodies := [("pair_get", pairGetBody), ("id_out", idOutBody)],
    sig := callerSig, body := retBool true, expect := "ok" },
  { name := "a fact at an associated type instantiated",
    fns := [("pair_get", pairGetSig), ("id_out", idOutSig)],
    bodies := [("pair_get", pairGetBody), ("id_out", idOutBody)],
    sig := callerSig, body := idOutCaller true, expect := "ok" },
  { name := "an associated type's snapshot is not the receiver's",
    fns := [("pair_get", pairGetSig),
      ("id_out", { idOutSig with gives := [("pf", .ty (eq (.var "T") (v "result") (v "x")))] })],
    bodies := [("pair_get", pairGetBody), ("id_out", .ret (.move (loc "x")) [.term (refl (.var "T") (v "x"))])],
    sig := callerSig, body := retBool true, expect := "core.check.join" },
  { name := "an erased function implementing a runtime member",
    fns := [("pair_get", { pairGetSig with erased := true })], sig := concreteSig, body := getOf pair "p",
    expect := "fn.erase" }] ++ genericImplCases ++ shapeLiftCases ++ superCases ++ bindingCases ++ defaultCases ++ indexCases ++ heldCases

/-- A trait case as a program: `withDecls`, the trait `Flag`, the case's
implementations and functions, and its `main`. -/
def traitProgram (P : Program) (t : TraitCase) : Program :=
  { P with
    traits := P.traits ++ [flagTrait] ++ t.traits, impls := P.impls ++ t.impls
    fns := P.fns ++ t.fns ++ [("main", t.sig)], bodies := t.bodies ++ [("main", t.body)]
    records := P.records ++ t.records
    statics := P.statics ++ t.statics
    definitions := P.definitions ++ t.definitions
    inductives := P.inductives ++ t.inductives, bound := t.bound
    enums := P.enums.filter (fun e => !t.enums.any (·.name == e.name)) ++ t.enums
    structs := P.structs.filter (fun d => !t.structs.any (·.name == d.name)) ++ t.structs }

/-- `static LIMIT: u8 = 5`. -/
def limit (init : Const := .int 5 8 false false) (mutable := false) : StaticDecl :=
  { name := "LIMIT", ty := u8, init, mutable }

/-- A string literal's static: `str`, initialized with its text. -/
def hello : StaticDecl := { name := "%str0", ty := .str, init := .str "hello" }

/-! ## Joins (`core.check.join`, `values.open.join`) -/

def opt : Ty := .named "Opt" [] []

/-- `fn sink(o: T) -> bool`, which consumes its argument. -/
def sinkSig (t : Ty := opt) : Sig := { params := [("o", .val, t)], ret := .owned .bool }

/-- `fn spend(c: bool, o: T) -> bool`. -/
def spendSig (t : Ty := opt) : Sig :=
  { params := [("c", .val, .bool), ("o", .val, t)], ret := .owned .bool }

/-- `Opt` declared with no cleanup. -/
def plainOpt : EnumDecl := { name := "Opt", variants := [("None", []), ("Some", [.bool])], plain := true }

/-- `var r: bool; join j = return r in case c { true => r := sink(move o); jump j
| false => <other>; jump j }` -/
def spendBody (other : S) : S :=
  let sink : S := .assign (loc "r")
    (.call { callee := .fn "sink" } [.val (.move (loc "o"))] [] [] []) (.jump "j" [])
  .var "r" .bool (.join "j" [("r", "rv")] [] (.ret (.copy (loc "r")) [])
    (.case (.copy (loc "c")) "h" [("true", none, sink), ("false", none, other)]))

/-- `var r: bool; join j = return r in case c { true => r := sink(move o.0);
jump j | false => <other>; jump j }`, after `unpack o`: `o` is left partly
moved on the first path. -/
def partBody (other : S) : S :=
  let sink : S := .assign (loc "r")
    (.call { callee := .fn "sink" } [.val (.move (.field (loc "o") "0"))] [] [] []) (.jump "j" [])
  .unpack (loc "o") (.var "r" .bool (.join "j" [("r", "rv")] [] (.ret (.copy (loc "r")) [])
    (.case (.copy (loc "c")) "h" [("true", none, sink), ("false", none, other)])))

/-- The same path moving `o.1` out instead. -/
def moveSecond : S :=
  .assign (loc "r") (.call { callee := .fn "sink" } [.val (.move (.field (loc "o") "1"))] [] [] [])
    (.jump "j" [])

/-- A place that is not plain may differ at a join only by being moved-out
on every path, or partly moved in one shape on every path
(`values.open.join`, `core.check.join`). -/
def joinCases : List TraitCase := [
  { name := "a local partly moved the same way on every path into a join",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    sig := spendSig (.tuple [opt, .bool]),
    body := partBody (.assign (loc "r")
      (.call { callee := .fn "sink" } [.val (.move (.field (loc "o") "0"))] [] [] []) (.jump "j" [])),
    expect := "ok" },
  { name := "a local partly moved on one path and whole on another into a join",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    sig := spendSig (.tuple [opt, .bool]),
    body := partBody (.assign (loc "r") (.use (.const (.bool true))) (.jump "j" [])),
    expect := "core.check.join" },
  { name := "a local partly moved two ways into a join",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    sig := spendSig (.tuple [opt, opt]),
    body := partBody moveSecond,
    expect := "core.check.join" },
  { name := "a local partly moved at a loop's continue",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    sig := spendSig (.tuple [opt, .bool]),
    body := .unpack (loc "o") (.var "r" .bool
      (.loop "l" [] [] [] [] []
        (.assign (loc "r") (.call { callee := .fn "sink" } [.val (.move (.field (loc "o") "0"))] [] [] [])
          (.continue "l" []))
        (.ret (.const (.bool true)) []))),
    expect := "core.check.join" },
  { name := "a local moved on every path into a join", fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    sig := spendSig,
    body := spendBody (.assign (loc "r")
      (.call { callee := .fn "sink" } [.val (.move (loc "o"))] [] [] []) (.jump "j" [])),
    expect := "ok" },
  { name := "a local moved on one path into a join", fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    sig := spendSig,
    body := spendBody (.assign (loc "r") (.use (.const (.bool true))) (.jump "j" [])),
    expect := "core.check.join" },
  { name := "a plain enum moved on one path into a join", fns := [("pair_get", pairGetSig), ("sink", sinkSig)], bodies := [("pair_get", pairGetBody)],
    enums := [plainOpt], sig := spendSig,
    body := spendBody (.assign (loc "r") (.use (.const (.bool true))) (.jump "j" [])),
    expect := "ok" },
  { name := "a tuple of plain types moved on one path into a join",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig (.tuple [.bool, opt]))], bodies := [("pair_get", pairGetBody)],
    enums := [plainOpt], sig := spendSig (.tuple [.bool, opt]),
    body := spendBody (.assign (loc "r") (.use (.const (.bool true))) (.jump "j" [])),
    expect := "ok" },
  { name := "a tuple holding a type with cleanup moved on one path into a join",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig (.tuple [.bool, opt]))], bodies := [("pair_get", pairGetBody)],
    sig := spendSig (.tuple [.bool, opt]),
    body := spendBody (.assign (loc "r") (.use (.const (.bool true))) (.jump "j" [])),
    expect := "core.check.join" },
  { name := "an array of a plain enum moved on one path into a join",
    fns := [("pair_get", pairGetSig), ("sink", sinkSig (.array opt (.lit 2)))], bodies := [("pair_get", pairGetBody)],
    enums := [plainOpt], sig := spendSig (.array opt (.lit 2)),
    body := spendBody (.assign (loc "r") (.use (.const (.bool true))) (.jump "j" [])),
    expect := "ok" }]

/-- Statics (`core.check.static`): their content is their initializer's
term; a string literal is a static of type `str`, never an operand. -/
def staticCases : List TraitCase := [
  { name := "a static's value is its initializer", statics := [limit], sig := fiveSig 5,
    body := .ret (.copy (.stat "LIMIT")) [.term (refl (intTy 8 false) (intConst 5 8 false))], expect := "ok" },
  { name := "a static whose initializer has another type", statics := [limit (.bool true)],
    sig := fiveSig 5, body := fiveBody 5, expect := "core.check.static" },
  { name := "a static mut is not a place of the core", statics := [limit (mutable := true)],
    sig := fiveSig 5,
    body := .ret (.copy (.stat "LIMIT")) [.term (refl (intTy 8 false) (intConst 5 8 false))],
    expect := "core.check.static" },
  { name := "a string literal's static held shared", statics := [hello], sig := callerSig,
    body := .hold "h" false (.stat "%str0") [] (.release "h" [] (retBool true)), expect := "ok" },
  { name := "a string literal's static held by &mut", statics := [hello], sig := callerSig,
    body := .hold "h" true (.stat "%str0") [] (.release "h" [] (retBool true)), expect := "core.check.static" },
  { name := "a string constant as an operand", sig := callerSig,
    body := .ret (.const (.str "hello")) [], expect := "core.ctx.unsized" }]

/-- `fn op(a: A, b: B) -> R` marked as the primitive operation `i`, with
`proofs` proof parameters. -/
def primSig (i : Intrinsic) (ins : List Ty) (r : Ty) (proofs : List (String × KTy) := []) : Sig :=
  { params := ins.zipIdx.map (fun (T, n) => (s!"a{n}", .val, T))
    needs := proofs.map fun (x, A) => { name := x, ty := A }
    ret := .owned r, intrinsic := some i }

/-- One proof parameter of the proposition `p`. -/
def proofOf (p : KTm) : List (String × KTy) := [("pf", .ty p)]

def nonZero : List (String × KTy) :=
  proofOf (notProp (eq (c "Nat") (intModel 8 false "a1") (.nat 0)))

/-- `a0 + a1 < 256` on `u8`. -/
def sumFits : KTm := natLt (apps (c "Nat.add") [intModel 8 false "a0", intModel 8 false "a1"]) (.nat 256)

def i8Min : KTm := intLit (-128)

/-- `2^n` for a shift's statement (the prelude's `pow2`). -/
def powOf (n : KTm) : KTm := .app (c "pow2") n

/-- Primitive operations (`core.check.prim`): a bodyless function marked
with the operation, whose signature has the operation's shape. -/
def primCases : List TraitCase :=
  let prim (name : String) (sig : Sig) (bodies : List (String × S) := []) (expect : String) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("op", sig)], bodies := bodies ++ [("pair_get", pairGetBody)],
      sig := callerSig, body := retBool true, expect }
  -- `fn main(x: u8, y: u8; h: <fact>) -> u8 { r := op(copy x, copy y; <proof>); return copy r }`:
  -- the proof is owed at the call, over the operands' contents there.
  let call (name : String) (fact : KTm) (expect : String) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("op", primSig (.arith .add .proved) [u8, u8] u8 (proofOf sumFits))],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [("x", .val, u8), ("y", .val, u8)], needs := [{ name := "h", ty := .ty fact }],
               ret := .owned u8 },
      body := .var "r" u8 (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.copy (loc "x")), .val (.copy (loc "y"))] [.term (v "h")] [] [])
        (.ret (.copy (loc "r")) [])),
      expect }
  let sumXY := natLt (apps (c "Nat.add") [intModel 8 false "x", intModel 8 false "y"]) (.nat 256)
  -- `fn main(x: u8, y: u8) -> u8 { c := cmp(copy x, copy y); case c of
  -- { true => r := op(copy x, copy y; <proof from h>); return copy r | false => return 0 } }`:
  -- a comparison's result is its decider, so each arm knows it as a fact
  -- (`core.check.prim`, `core.check.case`).
  let branch (name : String) (cmp : Intrinsic) (opSig : Sig) (proof : KTm) (expect : String)
      (cmpSig : Option Sig := none) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("cmp", cmpSig.getD (primSig cmp [u8, u8] .bool)), ("op", opSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [("x", .val, u8), ("y", .val, u8)], ret := .owned u8 },
      body := .var "c" .bool (.assign (loc "c")
        (.call { callee := .fn "cmp" } [.val (.copy (loc "x")), .val (.copy (loc "y"))] [] [] [])
        (.case (.copy (loc "c")) "h"
          [("true", none, .var "r" u8 (.assign (loc "r")
              (.call { callee := .fn "op" } [.val (.copy (loc "x")), .val (.copy (loc "y"))] [.term proof] [] [])
              (.ret (.copy (loc "r")) []))),
           ("false", none, .ret (.const (.int 0 8 false false)) [])])),
      expect }
  let (mx, my) := (intModel 8 false "x", intModel 8 false "y")
  -- `fn op(a0: u8, a1: u8; pf: @(a0 < a1)) -> u8`, trusted.
  let ltSig : Sig :=
    { params := [("a0", .val, u8), ("a1", .val, u8)], ret := .owned u8,
      needs := [{ name := "pf", ty := .ty (natLt (intModel 8 false "a0") (intModel 8 false "a1")) }] }
  let divSig := primSig (.arith .div .proved) [u8, u8] u8 nonZero
  let neProof := apps (c "Nat.beq.refute") [mx, my, apps (c "Bool.not.true") [apps (c "Nat.beq") [mx, my], v "h"]]
  let ltSound := apps (c "Nat.ble.sound") [.app (c "Nat.succ") mx, my, v "h"]
  -- `fn main(x: u8, y: u8; h: @(x + y < 256)) -> u8 { r := op(copy x, copy y; h);
  -- s := sum(copy x, copy y, copy r; Eq.refl (x + y)); return copy s }`: a
  -- proved addition's result is the exact sum (`core.check.prim`).
  let exact (name : String) (opSig : Sig) (expect : String)
      (result : KTm → KTm → KTm := fun a b => apps (c "Nat.add") [a, b]) (fact : KTm := sumXY) : TraitCase :=
    let sumSig : Sig :=
      { params := [("a0", .val, u8), ("a1", .val, u8), ("a2", .val, u8)], ret := .owned u8,
        needs := [{ name := "pf", ty := .ty (eq (c "Nat") (intModel 8 false "a2")
          (result (intModel 8 false "a0") (intModel 8 false "a1"))) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", opSig), ("sum", sumSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [("x", .val, u8), ("y", .val, u8)], ret := .owned u8,
               needs := if opSig.needs.isEmpty then [] else [{ name := "h", ty := .ty fact }] },
      body := .var "r" u8 (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.copy (loc "x")), .val (.copy (loc "y"))]
          (if opSig.needs.isEmpty then [] else [.term (v "h")]) [] [])
        (.var "s" u8 (.assign (loc "s")
          (.call { callee := .fn "sum" } [.val (.copy (loc "x")), .val (.copy (loc "y")), .val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [c "Nat", result (intModel 8 false "x") (intModel 8 false "y")])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- `fn main(x: u8, y: u8) -> u8 { r := op(copy x, copy y); s := parts(copy x,
  -- copy y, copy r.0, copy r.1; Eq.refl ((x + y) % 2^8), Eq.refl (2^8 <= x + y));
  -- return copy s }`: an overflowing result is the wrapped value with
  -- whether it differs from the mathematical one (`core.check.prim`).
  let overflowing (name : String) (op : ArithOp) (s over : KTm → KTm → KTm) (expect : String) :
      TraitCase :=
    let m (x : String) := intModel 8 false x
    let partsSig : Sig :=
      { params := [("a0", .val, u8), ("a1", .val, u8), ("a2", .val, u8), ("a3", .val, .bool)],
        ret := .owned u8,
        needs := [{ name := "pf", ty := .ty (eq (c "Nat") (m "a2")
                      (apps (c "Nat.mod") [s (m "a0") (m "a1"), .nat 256])) },
                  { name := "po", ty := .ty (eq boolTy (v "a3") (over (m "a0") (m "a1"))) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", primSig (.arith op .overflowing) [u8, u8] (.tuple [u8, .bool])),
        ("parts", partsSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [("x", .val, u8), ("y", .val, u8)], ret := .owned u8 },
      body := .var "r" (.tuple [u8, .bool]) (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.copy (loc "x")), .val (.copy (loc "y"))] [] [] [])
        (.var "s" u8 (.assign (loc "s")
          (.call { callee := .fn "parts" } [.val (.copy (loc "x")), .val (.copy (loc "y")),
              .val (.copy (.field (loc "r") "0")), .val (.copy (.field (loc "r") "1"))]
            [.term (apps (c "Eq.refl" [1]) [c "Nat", apps (c "Nat.mod") [s (m "x") (m "y"), .nat 256]]),
             .term (apps (c "Eq.refl" [1]) [boolTy, over (m "x") (m "y")])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  let add (a b : KTm) := apps (c "Nat.add") [a, b]
  let past (a b : KTm) := apps (c "Nat.ble") [.nat 256, add a b]
  let i8 : Ty := .int 8 true false
  -- `fn main() -> i8 { r := op(a, b); s := is(copy r; Eq.refl v); return copy s }`:
  -- a signed wrapping operation on constants computes its two's-complement
  -- result (`core.check.prim`); `n` is the right operand's type.
  let signed (name : String) (op : ArithOp) (a b : Int) (n : Ty) (value : Int) (expect : String) :
      TraitCase :=
    let bConst : Const := match n with
      | .int w s z => .int b w s z
      | _ => .int b 8 true false
    let isSig : Sig :=
      { params := [("a0", .val, i8)], ret := .owned i8,
        needs := [{ name := "pf", ty := .ty (eq (c "Int") (intModel 8 true "a0") (intLit value)) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", primSig (.arith op .wrapping) [i8, n] i8), ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned i8 },
      body := .var "r" i8 (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.const (.int a 8 true false)), .val (.const bConst)] [] [] [])
        (.var "s" i8 (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [c "Int", intLit value])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- The same for an overflowing operation, whose flag is `over`.
  -- `fn main(; h: P) -> R { r := op(a, ..; h); s := is(copy r; Eq.refl v);
  -- return copy s }`: a primitive on constants, proved by `h` where it owes
  -- `owed` (stated over its operands and, for `main`, over the constants),
  -- computes `v` (`core.check.prim`).
  let valued (name : String) (i : Intrinsic) (args : List (Int × Ty)) (r : Ty)
      (owed : Option (KTm × KTm)) (value : Int) (expect : String) : TraitCase :=
    let (rw, rs) : Nat × Bool := match r with
      | .int w s _ => (w, s)
      | _ => (8, true)
    let (A, lit) : KTm × KTm :=
      if rs then (c "Int", intLit value) else (c "Nat", .nat value.toNat)
    let isSig : Sig :=
      { params := [("a0", .val, r)], ret := .owned r,
        needs := [{ name := "pf", ty := .ty (eq A (intModel rw rs "a0") lit) }] }
    let const (a : Int) (t : Ty) : Const := match t with
      | .int w s z => .int a w s z
      | _ => .int a 8 true false
    { name, fns := [("pair_get", pairGetSig),
        ("op", primSig i (args.map (·.2)) r (match owed with | some (p, _) => proofOf p | none => [])),
        ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned r,
               needs := match owed with | some (_, q) => [{ name := "h", ty := .ty q }] | none => [] },
      body := .var "r" r (.assign (loc "r")
        (.call { callee := .fn "op" } (args.map fun (a, t) => .val (.const (const a t)))
          (match owed with | some _ => [.term (v "h")] | none => []) [] [])
        (.var "s" r (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "r"))] [.term (refl A lit)] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  let divOwed (a b : Int) : KTm × KTm :=
    let owes (x y : KTm) := andProp (notProp (eq (c "Int") y (intLit 0)))
      (notProp (andProp (eq (c "Int") x i8Min) (eq (c "Int") y (intLit (-1)))))
    (owes (intModel 8 true "a0") (intModel 8 true "a1"), owes (intLit a) (intLit b))
  let negOwed (a : Int) : KTm × KTm :=
    (notProp (eq (c "Int") (intModel 8 true "a0") i8Min), notProp (eq (c "Int") (intLit a) i8Min))
  let signedOver (name : String) (op : ArithOp) (a b value : Int) (over : Bool) (expect : String) :
      TraitCase :=
    let flag := c (if over then "Bool.true" else "Bool.false")
    let isSig : Sig :=
      { params := [("a0", .val, i8), ("a1", .val, .bool)], ret := .owned i8,
        needs := [{ name := "pf", ty := .ty (eq (c "Int") (intModel 8 true "a0") (intLit value)) },
                  { name := "po", ty := .ty (eq boolTy (v "a1") flag) }] }
    { name, fns := [("pair_get", pairGetSig),
        ("op", primSig (.arith op .overflowing) [i8, i8] (.tuple [i8, .bool])), ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned i8 },
      body := .var "r" (.tuple [i8, .bool]) (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.const (.int a 8 true false)), .val (.const (.int b 8 true false))] [] [] [])
        (.var "s" i8 (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (.field (loc "r") "0")), .val (.copy (.field (loc "r") "1"))]
            [.term (apps (c "Eq.refl" [1]) [c "Int", intLit value]),
             .term (apps (c "Eq.refl" [1]) [boolTy, flag])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- `fn main(x: i8, y: i8) -> i8 { r := op(copy x, copy y); s := is(copy x, copy y,
  -- copy r; Eq.refl (x + y)); return copy s }`: a signed wrapping result is not the
  -- exact sum.
  let signedNotExact : TraitCase :=
    let m (x : String) := intModel 8 true x
    let isSig : Sig :=
      { params := [("a0", .val, i8), ("a1", .val, i8), ("a2", .val, i8)], ret := .owned i8,
        needs := [{ name := "pf", ty := .ty (eq (c "Int") (m "a2") (apps (c "Int.add") [m "a0", m "a1"])) }] }
    { name := "a signed wrapping addition's result is not known to be the exact sum",
      fns := [("pair_get", pairGetSig), ("op", primSig (.arith .add .wrapping) [i8, i8] i8), ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [("x", .val, i8), ("y", .val, i8)], ret := .owned i8 },
      body := .var "r" i8 (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.copy (loc "x")), .val (.copy (loc "y"))] [] [] [])
        (.var "s" i8 (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "x")), .val (.copy (loc "y")), .val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [c "Int", apps (c "Int.add") [m "x", m "y"]])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect := "core.check.call" }
  -- `fn main(x: i8, y: i8; h: <fits>) -> i8 { r := op(copy x, copy y; h); s := is(copy x,
  -- copy y, copy r; Eq.refl (claim x y)); return copy s }`: a proved signed
  -- operation's result is its exact `Int` result (`core.check.prim`).
  let signedProved (name : String) (op : ArithOp) (claim : KTm → KTm → KTm) (expect : String) :
      TraitCase :=
    let m (x : String) := intModel 8 true x
    let exactOf (a b : KTm) : KTm := match op with
      | .sub => apps (c "Int.sub") [a, b]
      | .mul => apps (c "Int.mul") [a, b]
      | _ => apps (c "Int.add") [a, b]
    let isSig : Sig :=
      { params := [("a0", .val, i8), ("a1", .val, i8), ("a2", .val, i8)], ret := .owned i8,
        needs := [{ name := "pf", ty := .ty (eq (c "Int") (m "a2") (claim (m "a0") (m "a1"))) }] }
    { name,
      fns := [("pair_get", pairGetSig),
        ("op", primSig (.arith op .proved) [i8, i8] i8 (proofOf (signedFits 8 (exactOf (m "a0") (m "a1"))))),
        ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [("x", .val, i8), ("y", .val, i8)], ret := .owned i8,
               needs := [{ name := "h", ty := .ty (signedFits 8 (exactOf (m "x") (m "y"))) }] },
      body := .var "r" i8 (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.copy (loc "x")), .val (.copy (loc "y"))] [.term (v "h")] [] [])
        (.var "s" i8 (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "x")), .val (.copy (loc "y")), .val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [c "Int", claim (m "x") (m "y")])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- `fn main() -> T { r := not(a); s := is(copy r; Eq.refl v); return copy s }`:
  -- `!` on a constant computes its complement (`core.check.prim`).
  let complement (name : String) (t : Ty) (a value : Int) (expect : String) : TraitCase :=
    let (w, sg) : Nat × Bool := match t with
      | .int w s _ => (w, s)
      | _ => (8, true)
    let (mt, lit) : KTm × KTm := if sg then (c "Int", intLit value) else (c "Nat", .nat value.toNat)
    let isSig : Sig :=
      { params := [("a0", .val, t)], ret := .owned t,
        needs := [{ name := "pf", ty := .ty (eq mt (intModel w sg "a0") lit) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", primSig .not [t] t), ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned t },
      body := .var "r" t (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.const (.int a w sg false))] [] [] [])
        (.var "s" t (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [mt, lit])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- `fn main() -> u32 { r := op(a); s := is(copy r; Eq.refl v); return copy s }`:
  -- a count of a constant's bits computes its value (`core.check.prim`,
  -- `ops.int.bit-methods`).
  let counted (name : String) (op : BitsOp) (t : Ty) (a : Int) (value : Nat) (expect : String) : TraitCase :=
    let (w, sg) : Nat × Bool := match t with
      | .int w s _ => (w, s)
      | _ => (8, false)
    let u32 : Ty := .int 32 false false
    let isSig : Sig :=
      { params := [("a0", .val, u32)], ret := .owned u32,
        needs := [{ name := "pf", ty := .ty (eq (c "Nat") (intModel 32 false "a0") (.nat value)) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", primSig (.bits op) [t] u32), ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned u32 },
      body := .var "r" u32 (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.const (.int a w sg false))] [] [] [])
        (.var "s" u32 (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [c "Nat", .nat value])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- `fn main() -> bool { r := op(a, b); s := is(copy r; Eq.refl v); return copy s }`:
  -- `&`, `|` and `^` on `bool` constants compute their value
  -- (`core.check.prim`, `ops.int.bits`).
  let boolean (name : String) (op : ArithOp) (a b value : Bool) (expect : String) : TraitCase :=
    let lit := c (if value then "Bool.true" else "Bool.false")
    let isSig : Sig :=
      { params := [("a0", .val, .bool)], ret := .owned .bool,
        needs := [{ name := "pf", ty := .ty (eq boolTy (v "a0") lit) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", primSig (.arith op .wrapping) [.bool, .bool] .bool),
        ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned .bool },
      body := .var "r" .bool (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.const (.bool a)), .val (.const (.bool b))] [] [] [])
        (.var "s" .bool (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [boolTy, lit])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  -- `fn main() -> bool { r := cmp(a, b); s := is(copy r; Eq.refl v); return copy s }`:
  -- a `char` comparison on constants compares their scalar values
  -- (`core.check.prim`; a `char`'s snapshot is its scalar value).
  let character (name : String) (op : CmpOp) (a b : Nat) (value : Bool) (expect : String) : TraitCase :=
    let lit := c (if value then "Bool.true" else "Bool.false")
    let isSig : Sig :=
      { params := [("a0", .val, .bool)], ret := .owned .bool,
        needs := [{ name := "pf", ty := .ty (eq boolTy (v "a0") lit) }] }
    { name, fns := [("pair_get", pairGetSig), ("op", primSig (.cmp op) [.char, .char] .bool),
        ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned .bool },
      body := .var "r" .bool (.assign (loc "r")
        (.call { callee := .fn "op" } [.val (.const (.char a)), .val (.const (.char b))] [] [] [])
        (.var "s" .bool (.assign (loc "s")
          (.call { callee := .fn "is" } [.val (.copy (loc "r"))]
            [.term (apps (c "Eq.refl" [1]) [boolTy, lit])] [] [])
          (.ret (.copy (loc "s")) [])))),
      expect }
  [ signed "a signed wrapping addition past the maximum wraps to the minimum" .add 127 1 i8 (-128) "ok",
    valued "a proved signed division truncates toward zero" (.arith .div .proved) [(-7, i8), (3, i8)] i8
      (divOwed (-7) 3) (-2) "ok",
    valued "a proved signed division does not round down" (.arith .div .proved) [(-7, i8), (3, i8)] i8
      (divOwed (-7) 3) (-3) "core.check.call",
    valued "a proved signed division by a negative divisor" (.arith .div .proved) [(-7, i8), (-3, i8)] i8
      (divOwed (-7) (-3)) 2 "ok",
    valued "a proved signed division of the minimum by one" (.arith .div .proved) [(-128, i8), (1, i8)] i8
      (divOwed (-128) 1) (-128) "ok",
    valued "a proved signed remainder takes the dividend's sign" (.arith .rem .proved) [(7, i8), (-3, i8)] i8
      (divOwed 7 (-3)) 1 "ok",
    valued "a proved signed remainder of a negative dividend" (.arith .rem .proved) [(-7, i8), (3, i8)] i8
      (divOwed (-7) 3) (-1) "ok",
    valued "a proved signed remainder is not the floor's" (.arith .rem .proved) [(-7, i8), (3, i8)] i8
      (divOwed (-7) 3) 2 "core.check.call",
    valued "a proved negation of a negative value" (.neg .proved) [(-5, i8)] i8 (negOwed (-5)) 5 "ok",
    valued "a proved negation of the maximum" (.neg .proved) [(127, i8)] i8 (negOwed 127) (-127) "ok",
    valued "a proved negation is not the operand" (.neg .proved) [(5, i8)] i8 (negOwed 5) 5 "core.check.call",
    valued "a widening conversion from u8 to i16 keeps the value" (.convert .wrapping) [(200, u8)]
      (.int 16 true false) none 200 "ok",
    valued "a widening conversion from i8 to i16 keeps a negative value" (.convert .wrapping) [(-100, i8)]
      (.int 16 true false) none (-100) "ok",
    valued "a widening conversion from u8 to u16 keeps the value" (.convert .wrapping) [(200, u8)]
      (.int 16 false false) none 200 "ok",
    valued "a widening conversion is not another value" (.convert .wrapping) [(200, u8)]
      (.int 16 false false) none 201 "core.check.call",
    valued "a wrapping narrowing conversion keeps the low bits" (.convert .wrapping) [(300, .int 16 false false)]
      u8 none 44 "ok",
    valued "a wrapping narrowing conversion is not the source value" (.convert .wrapping) [(300, .int 16 false false)]
      u8 none 300 "core.check.call",
    valued "a wrapping conversion of -1 from i8 to u16 sign-extends" (.convert .wrapping) [(-1, i8)]
      (.int 16 false false) none 65535 "ok",
    valued "a wrapping conversion of -1 from i16 to u8 keeps the low bits" (.convert .wrapping)
      [(-1, .int 16 true false)] u8 none 255 "ok",
    valued "a wrapping conversion of -1 from i8 to u8" (.convert .wrapping) [(-1, i8)] u8 none 255 "ok",
    valued "a wrapping conversion from u8 to i8 reads the sign bit" (.convert .wrapping) [(200, u8)] i8 none (-56) "ok",
    valued "a wrapping conversion from i16 to i8 wraps" (.convert .wrapping) [(-129, .int 16 true false)] i8
      none 127 "ok",
    valued "a wrapping conversion from i16 to i8 is not the source value" (.convert .wrapping)
      [(-129, .int 16 true false)] i8 none (-129) "core.check.call",
    valued "a proved narrowing conversion from u16 to u8 keeps the value" (.convert .proved)
      [(200, .int 16 false false)] u8
      (some (natLt (intModel 16 false "a0") (.nat 256), natLt (.nat 200) (.nat 256))) 200 "ok",
    valued "a proved conversion from u16 to i8 keeps the value" (.convert .proved)
      [(100, .int 16 false false)] i8
      (some (natLt (intModel 16 false "a0") (.nat 128), natLt (.nat 100) (.nat 128))) 100 "ok",
    valued "a proved narrowing conversion from i16 to i8 keeps a negative value" (.convert .proved)
      [(-100, .int 16 true false)] i8
      (some (signedFits 8 (intModel 16 true "a0"), signedFits 8 (intLit (-100)))) (-100) "ok",
    character "a char before another compares less" .lt 97 98 true "ok",
    character "a char is not less than itself" .lt 97 97 true "core.check.call",
    character "equal chars compare equal" .eq 120 120 true "ok",
    boolean "an and of booleans is false when one is" .and true false false "ok",
    boolean "an or of booleans is true when one is" .or false true true "ok",
    boolean "an xor of equal booleans is false" .xor true true false "ok",
    boolean "an xor of equal booleans is not true" .xor true true true "core.check.call",
    signed "a signed wrapping addition past the maximum is not the exact sum" .add 127 1 i8 128 "core.check.call",
    signed "a signed wrapping addition of negative values" .add (-3) (-5) i8 (-8) "ok",
    signed "a signed wrapping subtraction below the minimum wraps to the maximum" .sub (-128) 1 i8 127 "ok",
    signed "a signed wrapping multiplication of the minimum by -1 is the minimum" .mul (-128) (-1) i8 (-128) "ok",
    signed "a signed wrapping multiplication of negative values" .mul (-7) 6 i8 (-42) "ok",
    signed "a signed wrapping shift into the sign bit is negative" .shl 1 7 u8 (-128) "ok",
    signed "a signed wrapping shift of a negative value" .shl (-1) 3 u8 (-8) "ok",
    signed "a signed and of two negatives" .and (-6) (-11) i8 (-16) "ok",
    signed "a signed or of mixed signs" .or (-6) 5 i8 (-1) "ok",
    signed "a signed xor of mixed signs" .xor 5 (-8) i8 (-3) "ok",
    signed "a signed xor is not the or" .xor (-6) (-11) i8 (-1) "core.check.call",
    signed "a signed right shift of a negative value rounds down" .shr (-7) 1 u8 (-4) "ok",
    signed "a signed right shift does not truncate toward zero" .shr (-7) 1 u8 (-3) "core.check.call",
    complement "a signed complement is minus the value minus one" i8 5 (-6) "ok",
    counted "a count of ones counts the one bits" .countOnes u8 0b1011 3 "ok",
    counted "a count of ones is not the count of zeros" .countOnes u8 0b1011 5 "core.check.call",
    counted "a count of zeros counts the zero bits of the width" .countZeros u8 0b1011 5 "ok",
    counted "a count of a negative value's ones counts its two's complement bits" .countOnes i8 (-1) 8 "ok",
    counted "leading zeros count the zero bits above the highest one" .leadingZeros u8 0b0001_0110 3 "ok",
    counted "leading zeros of zero are the width" .leadingZeros u8 0 8 "ok",
    counted "trailing zeros count the zero bits below the lowest one" .trailingZeros u8 0b0001_0100 2 "ok",
    counted "trailing zeros of zero are the width" .trailingZeros u8 0 8 "ok",
    counted "trailing zeros are not the leading zeros" .trailingZeros u8 0b0001_0100 3 "core.check.call",
    complement "a signed complement of the minimum is the maximum" i8 (-128) 127 "ok",
    complement "an unsigned complement flips every bit" u8 5 250 "ok",
    complement "an unsigned complement is not the operand" u8 5 5 "core.check.call",
    signedOver "an overflowing signed addition past the maximum" .add 100 100 (-56) true "ok",
    signedOver "an overflowing signed addition that fits" .add 100 (-100) 0 false "ok",
    signedOver "an overflowing signed addition past the maximum does not fit" .add 100 100 (-56) false
      "core.check.call",
    signedOver "an overflowing signed subtraction below the minimum" .sub (-128) 1 127 true "ok",
    signedOver "an overflowing signed multiplication of the minimum by -1" .mul (-128) (-1) (-128) true "ok",
    signedNotExact,
    exact "a proved addition's result is the exact sum"
      (primSig (.arith .add .proved) [u8, u8] u8 (proofOf sumFits)) "ok",
    overflowing "an overflowing addition's result is the wrapped sum and whether it overflowed"
      .add add past "ok",
    overflowing "an overflowing subtraction's result says whether the subtrahend is larger"
      .sub (fun a b => apps (c "Nat.sub") [add a (.nat 256), b])
      (fun a b => apps (c "Nat.ble") [.app (c "Nat.succ") a, b]) "ok",
    overflowing "an overflowing addition's flag is not the sum's own order"
      .add add (fun a b => apps (c "Nat.ble") [.nat 255, add a b]) "core.check.call",
    exact "a wrapping addition's result is not known to be the exact sum"
      (primSig (.arith .add .wrapping) [u8, u8] u8) "core.check.call",
    exact "a wrapping addition's result is the sum modulo 2^8"
      (primSig (.arith .add .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.mod") [apps (c "Nat.add") [a, b], .nat 256]),
    exact "a wrapping subtraction's result is the difference modulo 2^8"
      (primSig (.arith .sub .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.mod") [apps (c "Nat.sub") [apps (c "Nat.add") [a, .nat 256], b], .nat 256]),
    exact "a wrapping multiplication's result is the product modulo 2^8"
      (primSig (.arith .mul .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.mod") [apps (c "Nat.mul") [a, b], .nat 256]),
    exact "a wrapping shift's result is the product by a power of 2 modulo 2^8"
      (primSig (.arith .shl .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.mod") [apps (c "Nat.mul") [a, powOf b], .nat 256]),
    exact "a proved subtraction's result is the exact difference"
      (primSig (.arith .sub .proved) [u8, u8] u8 (proofOf (apps (c "Nat.le") [intModel 8 false "a1", intModel 8 false "a0"])))
      "ok" (fun a b => apps (c "Nat.sub") [a, b]) (apps (c "Nat.le") [(intModel 8 false "y"), (intModel 8 false "x")]),
    exact "a proved division's result is the exact quotient"
      (primSig (.arith .div .proved) [u8, u8] u8 nonZero)
      "ok" (fun a b => apps (c "Nat.div") [a, b]) (notProp (eq (c "Nat") (intModel 8 false "y") (.nat 0))),
    exact "a proved remainder's result is the exact remainder"
      (primSig (.arith .rem .proved) [u8, u8] u8 nonZero)
      "ok" (fun a b => apps (c "Nat.mod") [a, b]) (notProp (eq (c "Nat") (intModel 8 false "y") (.nat 0))),
    exact "a proved division's result is not the remainder"
      (primSig (.arith .div .proved) [u8, u8] u8 nonZero)
      "core.check.call" (fun a b => apps (c "Nat.mod") [a, b]) (notProp (eq (c "Nat") (intModel 8 false "y") (.nat 0))),
    signedProved "a proved signed addition's result is the exact sum" .add (fun a b => apps (c "Int.add") [a, b]) "ok",
    signedProved "a proved signed subtraction's result is the exact difference" .sub
      (fun a b => apps (c "Int.sub") [a, b]) "ok",
    signedProved "a proved signed multiplication's result is the exact product" .mul
      (fun a b => apps (c "Int.mul") [a, b]) "ok",
    signedProved "a proved signed addition's result is not the difference" .add
      (fun a b => apps (c "Int.sub") [a, b]) "core.check.call",
    exact "a bitwise and's result is the operands' Nat.land"
      (primSig (.arith .and .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.land") [a, b]),
    exact "a bitwise or's result is the operands' Nat.lor"
      (primSig (.arith .or .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.lor") [a, b]),
    exact "a bitwise xor's result is the operands' Nat.xor"
      (primSig (.arith .xor .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.xor") [a, b]),
    exact "a bitwise or's result is not the operands' Nat.xor"
      (primSig (.arith .or .wrapping) [u8, u8] u8) "core.check.call"
      (fun a b => apps (c "Nat.xor") [a, b]),
    exact "a right shift's result is the quotient by a power of 2"
      (primSig (.arith .shr .wrapping) [u8, u8] u8) "ok"
      (fun a b => apps (c "Nat.div") [a, powOf b]),
    exact "a right shift's result is not the operand"
      (primSig (.arith .shr .wrapping) [u8, u8] u8) "core.check.call"
      (fun a _ => a),
    exact "a wrapping subtraction's result is not known to be the truncated difference"
      (primSig (.arith .sub .wrapping) [u8, u8] u8) "core.check.call"
      (fun a b => apps (c "Nat.sub") [a, b]),
    branch "a branch on less-than knows the order" (.cmp .lt) ltSig ltSound "ok",
    branch "a branch on at-most does not know the strict order" (.cmp .le) ltSig ltSound "core.check.call",
    branch "a branch on less-than through an ordinary function knows nothing" (.cmp .lt) ltSig ltSound
      "core.check.call" (cmpSig := some { params := [("a0", .val, u8), ("a1", .val, u8)], ret := .owned .bool }),
    branch "a branch on not-equal knows the operands differ" (.cmp .ne)
      { ltSig with needs := [{ name := "pf", ty := .ty (notProp (eq (c "Nat") (intModel 8 false "a0") (intModel 8 false "a1"))) }] }
      neProof "ok",
    branch "a branch on not-equal does not know the divisor is nonzero" (.cmp .ne) divSig neProof "core.check.call",
    branch "a branch on greater-than knows the swapped order" (.cmp .gt)
      { ltSig with needs := [{ name := "pf", ty := .ty (natLt (intModel 8 false "a1") (intModel 8 false "a0")) }] }
      (apps (c "Nat.ble.sound") [.app (c "Nat.succ") my, mx, v "h"]) "ok",
    call "a proved addition called with a proof over its operands" sumXY "ok",
    call "a proved addition called with a proof over other values"
      (natLt (apps (c "Nat.add") [intModel 8 false "y", intModel 8 false "y"]) (.nat 256)) "core.check.call",
    prim "a wrapping addition" (primSig (.arith .add .wrapping) [u8, u8] u8) (expect := "ok"),
    prim "a wrapping addition that states its result in gives"
      { primSig (.arith .add .wrapping) [u8, u8] u8 with
        gives := [("pf", .ty (eq (c "Nat") (intModel 8 false "result")
          (apps (c "Nat.add") [intModel 8 false "a0", intModel 8 false "a1"])))] }
      (expect := "core.check.prim"),
    prim "an overflowing addition" (primSig (.arith .add .overflowing) [u8, u8] (.tuple [u8, .bool]))
      (expect := "ok"),
    prim "an overflowing addition that returns only the value"
      (primSig (.arith .add .overflowing) [u8, u8] u8) (expect := "core.check.prim"),
    prim "a proved division with its proof parameter"
      (primSig (.arith .div .proved) [u8, u8] u8 nonZero) (expect := "ok"),
    prim "a wrapping division" (primSig (.arith .div .wrapping) [u8, u8] u8)
      (expect := "core.check.prim"),
    prim "a wrapping bitwise and" (primSig (.arith .and .wrapping) [u8, u8] u8) (expect := "ok"),
    prim "an overflowing bitwise and" (primSig (.arith .and .overflowing) [u8, u8] (.tuple [u8, .bool]))
      (expect := "core.check.prim"),
    prim "a comparison" (primSig (.cmp .lt) [u8, u8] .bool) (expect := "ok"),
    prim "a shift by another integer type" (primSig (.arith .shl .wrapping) [u8, .int 32 false false] u8)
      (expect := "ok"),
    prim "a shift by a signed amount" (primSig (.arith .shl .wrapping) [u8, .int 32 true false] u8)
      (expect := "core.check.prim"),
    prim "an addition of two types" (primSig (.arith .add .wrapping) [u8, .bool] u8)
      (expect := "core.check.prim"),
    prim "a proved division without a proof parameter" (primSig (.arith .div .proved) [u8, u8] u8)
      (expect := "core.check.prim"),
    prim "a negation of an unsigned integer" (primSig (.neg .wrapping) [u8] u8)
      (expect := "core.check.prim"),
    prim "an overflowing conversion" (primSig (.convert .overflowing) [.int 32 false false] (.tuple [u8, .bool]))
      (expect := "ok"),
    prim "a proved addition owing a + b < 2^8" (primSig (.arith .add .proved) [u8, u8] u8 (proofOf sumFits))
      (expect := "ok"),
    prim "a proved addition owing a + b <= 255, which is not the obligation's form"
      (primSig (.arith .add .proved) [u8, u8] u8
        (proofOf (apps (c "Nat.le") [apps (c "Nat.add") [intModel 8 false "a0", intModel 8 false "a1"], .nat 255])))
      (expect := "core.check.prim"),
    prim "a proved addition whose proof parameter is True"
      (primSig (.arith .add .proved) [u8, u8] u8 (proofOf (c "True"))) (expect := "core.check.prim"),
    prim "a proved subtraction owing b <= a"
      (primSig (.arith .sub .proved) [u8, u8] u8
        (proofOf (apps (c "Nat.le") [intModel 8 false "a1", intModel 8 false "a0"]))) (expect := "ok"),
    prim "a proved division whose proof parameter owes another divisor"
      (primSig (.arith .div .proved) [u8, u8] u8
        (proofOf (notProp (eq (c "Nat") (intModel 8 false "a0") (.nat 0))))) (expect := "core.check.prim"),
    prim "a proved signed addition owing MIN <= a + b < 2^7"
      (primSig (.arith .add .proved) [.int 8 true false, .int 8 true false] (.int 8 true false) (proofOf (signedFits 8 (apps (c "Int.add") [(intModel 8 true "a0"), (intModel 8 true "a1")]))))
      (expect := "ok"),
    prim "a proved signed subtraction owing MIN <= a - b < 2^7"
      (primSig (.arith .sub .proved) [.int 8 true false, .int 8 true false] (.int 8 true false) (proofOf (signedFits 8 (apps (c "Int.sub") [(intModel 8 true "a0"), (intModel 8 true "a1")]))))
      (expect := "ok"),
    prim "a proved signed multiplication owing MIN <= a * b < 2^7"
      (primSig (.arith .mul .proved) [.int 8 true false, .int 8 true false] (.int 8 true false) (proofOf (signedFits 8 (apps (c "Int.mul") [(intModel 8 true "a0"), (intModel 8 true "a1")]))))
      (expect := "ok"),
    prim "a proved signed addition owing only a + b < 2^7"
      (primSig (.arith .add .proved) [.int 8 true false, .int 8 true false] (.int 8 true false) (proofOf (apps (c "Int.lt") [apps (c "Int.add") [(intModel 8 true "a0"), (intModel 8 true "a1")], intLit 128])))
      (expect := "core.check.prim"),
    prim "a proved signed subtraction owing b - a in range"
      (primSig (.arith .sub .proved) [.int 8 true false, .int 8 true false] (.int 8 true false) (proofOf (signedFits 8 (apps (c "Int.sub") [(intModel 8 true "a1"), (intModel 8 true "a0")]))))
      (expect := "core.check.prim"),
    prim "a proved signed multiplication owing the range of i16"
      (primSig (.arith .mul .proved) [.int 8 true false, .int 8 true false] (.int 8 true false) (proofOf (signedFits 16 (apps (c "Int.mul") [(intModel 8 true "a0"), (intModel 8 true "a1")]))))
      (expect := "core.check.prim"),
    prim "a proved shift owing a * 2^n < 2^8"
      (primSig (.arith .shl .proved) [u8, .int 32 false false] (u8) (proofOf (natLt (apps (c "Nat.mul") [(intModel 8 false "a0"), powOf (intModel 32 false "a1")]) (.nat 256))))
      (expect := "ok"),
    prim "a proved shift owing only a < 2^8"
      (primSig (.arith .shl .proved) [u8, .int 32 false false] (u8) (proofOf (natLt (intModel 8 false "a0") (.nat 256))))
      (expect := "core.check.prim"),
    prim "a proved signed shift owing MIN <= a * 2^n < 2^7"
      (primSig (.arith .shl .proved) [.int 8 true false, .int 32 false false] (.int 8 true false) (proofOf (signedFits 8 (apps (c "Int.mul") [(intModel 8 true "a0"), .app (c "Int.ofNat") (powOf (intModel 32 false "a1"))]))))
      (expect := "ok"),
    prim "a proved signed shift owing the range of i16"
      (primSig (.arith .shl .proved) [.int 8 true false, .int 32 false false] (.int 8 true false) (proofOf (signedFits 16 (apps (c "Int.mul") [(intModel 8 true "a0"), .app (c "Int.ofNat") (powOf (intModel 32 false "a1"))]))))
      (expect := "core.check.prim"),
    prim "a proved conversion from i8 to u8 owing 0 <= x"
      (primSig (.convert .proved) [.int 8 true false] (u8) (proofOf (apps (c "Int.le") [intLit 0, (intModel 8 true "a0")])))
      (expect := "ok"),
    prim "a proved conversion from i8 to u8 owing x > 0"
      (primSig (.convert .proved) [.int 8 true false] (u8) (proofOf (apps (c "Int.lt") [intLit 0, (intModel 8 true "a0")])))
      (expect := "core.check.prim"),
    prim "a proved conversion from i32 to u8 owing 0 <= x < 2^8"
      (primSig (.convert .proved) [.int 32 true false] (u8) (proofOf (andProp (apps (c "Int.le") [intLit 0, (intModel 32 true "a0")]) (apps (c "Int.lt") [(intModel 32 true "a0"), intLit 256]))))
      (expect := "ok"),
    prim "a proved conversion from i32 to u8 owing only 0 <= x"
      (primSig (.convert .proved) [.int 32 true false] (u8) (proofOf (apps (c "Int.le") [intLit 0, (intModel 32 true "a0")])))
      (expect := "core.check.prim"),
    prim "a proved conversion from i32 to i8 owing MIN <= x < 2^7"
      (primSig (.convert .proved) [.int 32 true false] (.int 8 true false) (proofOf (signedFits 8 (intModel 32 true "a0"))))
      (expect := "ok"),
    prim "a proved conversion from i32 to i8 owing the range of i16"
      (primSig (.convert .proved) [.int 32 true false] (.int 8 true false) (proofOf (signedFits 16 (intModel 32 true "a0"))))
      (expect := "core.check.prim"),
    prim "a proved widening conversion from i8 to i32, which owes nothing"
      (primSig (.convert .proved) [.int 8 true false] (.int 32 true false) (proofOf (c "True")))
      (expect := "core.check.prim"),
    prim "a proved signed division owing b != 0 and not MIN / -1"
      (primSig (.arith .div .proved) [.int 8 true false, .int 8 true false] (.int 8 true false)
        (proofOf (andProp (notProp (eq (c "Int") (intModel 8 true "a1") (intLit 0)))
          (notProp (andProp (eq (c "Int") (intModel 8 true "a0") i8Min)
            (eq (c "Int") (intModel 8 true "a1") (intLit (-1))))))))
      (expect := "ok"),
    prim "a proved negation owing a != MIN"
      (primSig (.neg .proved) [.int 8 true false] (.int 8 true false)
        (proofOf (notProp (eq (c "Int") (intModel 8 true "a0") i8Min)))) (expect := "ok"),
    prim "a proved narrowing conversion owing x < 2^8"
      (primSig (.convert .proved) [.int 32 false false] u8 (proofOf (natLt (intModel 32 false "a0") (.nat 256))))
      (expect := "ok"),
    prim "a proved conversion to a signed type owing x < 2^7"
      (primSig (.convert .proved) [.int 8 false false] (.int 8 true false)
        (proofOf (natLt (intModel 8 false "a0") (.nat 128)))) (expect := "ok"),
    prim "a proved widening conversion, which owes nothing"
      (primSig (.convert .proved) [u8] (.int 32 false false) (proofOf (c "True"))) (expect := "core.check.prim"),
    prim "a count of one bits" (primSig (.bits .countOnes) [.int 64 true false] (.int 32 false false)) (expect := "ok"),
    prim "a count of one bits as the operand's type" (primSig (.bits .countOnes) [.int 64 false false] (.int 64 false false))
      (expect := "core.check.prim"),
    prim "a count of zero bits" (primSig (.bits .countZeros) [u8] (.int 32 false false)) (expect := "ok"),
    prim "a count of zero bits of a bool" (primSig (.bits .countZeros) [.bool] (.int 32 false false))
      (expect := "core.check.prim"),
    prim "a count of leading zeros" (primSig (.bits .leadingZeros) [.int 16 false false] (.int 32 false false)) (expect := "ok"),
    prim "a count of leading zeros owing a proof" (primSig (.bits .leadingZeros) [.int 16 false false] (.int 32 false false) (proofOf (c "True")))
      (expect := "core.check.prim"),
    prim "a count of trailing zeros" (primSig (.bits .trailingZeros) [.int 128 false false] (.int 32 false false)) (expect := "ok"),
    prim "a count of trailing zeros of two operands" (primSig (.bits .trailingZeros) [.int 128 false false, .int 128 false false] (.int 32 false false))
      (expect := "core.check.prim"),
    prim "a left rotation by a u32" (primSig (.bits .rotateLeft) [.int 32 true false, .int 32 false false] (.int 32 true false)) (expect := "ok"),
    prim "a left rotation by a u8" (primSig (.bits .rotateLeft) [.int 32 true false, u8] (.int 32 true false))
      (expect := "core.check.prim"),
    prim "a right rotation by a u32" (primSig (.bits .rotateRight) [u8, .int 32 false false] u8) (expect := "ok"),
    prim "a right rotation giving another type" (primSig (.bits .rotateRight) [u8, .int 32 false false] (.int 8 true false))
      (expect := "core.check.prim"),
    prim "a byte swap" (primSig (.bits .swapBytes) [.int 64 false false] (.int 64 false false)) (expect := "ok"),
    prim "a byte swap giving a count" (primSig (.bits .swapBytes) [.int 64 false false] (.int 32 false false))
      (expect := "core.check.prim"),
    prim "little-endian bytes of a u32" (primSig (.bytes .toLe) [.int 32 false false] (.array u8 (.lit 4))) (expect := "ok"),
    prim "little-endian bytes of a u32 as eight bytes" (primSig (.bytes .toLe) [.int 32 false false] (.array u8 (.lit 8)))
      (expect := "core.check.prim"),
    prim "big-endian bytes of an i16" (primSig (.bytes .toBe) [.int 16 true false] (.array u8 (.lit 2))) (expect := "ok"),
    prim "big-endian bytes of an i16 as signed bytes" (primSig (.bytes .toBe) [.int 16 true false] (.array (.int 8 true false) (.lit 2)))
      (expect := "core.check.prim"),
    prim "a u64 from little-endian bytes" (primSig (.bytes .fromLe) [.array u8 (.lit 8)] (.int 64 false false)) (expect := "ok"),
    prim "a u64 from four bytes" (primSig (.bytes .fromLe) [.array u8 (.lit 4)] (.int 64 false false))
      (expect := "core.check.prim"),
    prim "an i8 from big-endian bytes" (primSig (.bytes .fromBe) [.array u8 (.lit 1)] (.int 8 true false)) (expect := "ok"),
    prim "a bool from big-endian bytes" (primSig (.bytes .fromBe) [.array u8 (.lit 1)] .bool)
      (expect := "core.check.prim"),
    prim "a primitive operation with a body" (primSig (.arith .add .wrapping) [u8, u8] u8)
      [("op", .ret (.copy (loc "a0")) [])] (expect := "core.check.prim") ]

/-- `drop<T>(move p)` (`core.ctx.drop`), a primitive with one type parameter. -/
def dropPrimSig : Sig :=
  { typeParams := [{ name := "T" }], params := [("x", .val, .param "T")], ret := .owned (.tuple [])
    intrinsic := some .drop }

/-- `fn main<T>(x: T)` (or `T: ?Discard`, or `x: u8`), ending `x` by a drop
or, with `drops := false`, leaving it whole at the return. -/
def ignoreSig (maybeLinear : Bool) (T : Ty := .param "T") : Sig :=
  { typeParams := [{ name := "T", maybeLinear }], params := [("x", .val, T)], ret := .owned (.tuple []) }
def ignoreBody (T : Ty := .param "T") (drops := true) : S :=
  let done : S := .ret (.const .unit) []
  if drops then
    .var "u" (.tuple []) (.assign (.loc "u")
      (.call { callee := .fn "drop", types := [T] } [.val (.move (loc "x"))] [] [] []) done)
  else done

/-- Drops (`core.ctx.drop`): a value of a type parameter that is not
`?Discard` is ended by the drop its class provides. -/
def dropCases : List TraitCase :=
  let drop (name : String) (sig : Sig) (body : S) (expect : String) (prim := dropPrimSig) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("drop", prim)], bodies := [("pair_get", pairGetBody)],
      sig, body, expect }
  [ drop "a value of a type parameter dropped" (ignoreSig false) (ignoreBody) "ok",
    drop "a value of a type parameter left whole at the return" (ignoreSig false)
      (ignoreBody (drops := false)) "core.check.return",
    drop "a value of a ?Discard type parameter dropped" (ignoreSig true) (ignoreBody) "core.ctx.drop",
    drop "a value of a plain type dropped" (ignoreSig false u8) (ignoreBody u8) "core.ctx.drop",
    drop "a drop with a bound on its parameter" (ignoreSig false) (ignoreBody) "core.check.prim"
      (prim := { dropPrimSig with typeParams := [{ name := "T", bounds := ["Flag"] }] }),
    wrapper "a type with a Drop implementation holding a !Discard field dropped" true "ok",
    wrapper "a type with no Drop implementation holding a !Discard field dropped" false "core.ctx.drop" ]
where
  /-- `#[derive(!Discard)] struct Ticket { id: u8 }` inside `struct Auto { t:
  Ticket }`, with or without `impl Drop for Auto`: a type with a `Drop`
  implementation is `Discard` whatever its fields are
  (`values.drop.discharges`), so `drop<Auto>` exists. -/
  wrapper (name : String) (hasDrop : Bool) (expect : String) : TraitCase :=
    let auto : Ty := .named "Auto" [] []
    let ticket : StructDecl := { name := "Ticket", fields := [("id", u8)], linear := true }
    let autoDecl : StructDecl :=
      { name := "Auto", fields := [("t", .named "Ticket" [] [])], drop := if hasDrop then some "auto_drop" else none }
    let autoDrop : Sig := { params := [("self", .mut, auto)], ret := .owned (.tuple []), dropDef := true }
    { name, structs := [ticket, autoDecl]
      fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)] ++ (if hasDrop then [("auto_drop", autoDrop)] else [])
      bodies := [("pair_get", pairGetBody)] ++ (if hasDrop then [("auto_drop", .ret (.const .unit) [])] else [])
      sig := { params := [("x", .val, auto)], ret := .owned (.tuple []) }, body := ignoreBody auto, expect }

/-- Consuming arms (RFC 0034, `core.check.case`): `enum GOpt<T> { None,
Some(T) }` dropped by a `case` whose every arm has a binder list, and
`enum Held { Full(Token) }`, whose moving arm takes the permission. -/
def consumeCases : List TraitCase :=
  let gopt : Ty := .named "GOpt" [.param "T"] []
  let goptDecl : EnumDecl :=
    { name := "GOpt", typeParams := [{ name := "T" }], variants := [("None", []), ("Some", [.param "T"])] }
  let token : KTy := .perm "Token" .nil
  let heldDecl : EnumDecl := { name := "Held", variants := [("Full", [.logical token])] }
  let held : Ty := .named "Held" [] []
  let unit : S := .ret (.const .unit) []
  let dropX : S := .var "u" (.tuple []) (.assign (.loc "u")
    (.call { callee := .fn "drop", types := [.param "T"] } [.val (.move (loc "x"))] [] [] [])
    (.endE "u" (.endE "x" (.jump "j" []))))
  let dropO (none_ : Option (List String)) (some_ : Option (List String)) : S :=
    .join "j" [] [] unit (.case (.move (loc "o")) "h" [("None", none_, .jump "j" []), ("Some", some_, dropX)])
  let genericSig : Sig :=
    { typeParams := [{ name := "T" }], params := [("o", .val, gopt)], ret := .owned (.tuple []) }
  let case_ (name : String) (sig : Sig) (body : S) (expect : String) (enums : List EnumDecl) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)], bodies := [("pair_get", pairGetBody)],
      sig, body, expect, enums }
  [ case_ "a generic enum dropped by consuming arms" genericSig (dropO (some []) (some ["x"])) "ok" [goptDecl],
    case_ "a generic enum left whole in an arm that binds nothing" genericSig (dropO none (some ["x"]))
      "core.check.join" [goptDecl],
    case_ "a binder list longer than the payload" genericSig (dropO (some ["y"]) (some ["x"]))
      "core.check.case" [goptDecl],
    case_ "a permission payload taken by a moving arm and given back"
      { params := [("o", .val, held)], ret := .owned (.tuple []), gives := [("k", token)] }
      (.case (.move (loc "o")) "h" [("Full", some [], .ret (.const .unit) [.perm "h.0" .val])]) "ok" [heldDecl],
    case_ "a permission payload taken by a moving arm and left in L"
      { params := [("o", .val, held)], ret := .owned (.tuple []) }
      (.case (.move (loc "o")) "h" [("Full", some [], unit)]) "core.check.return" [heldDecl] ]

/-- Copy (`core.check.copy`, `core.check.generic`, `types.class.copy`):
`fn twice(x: T) -> (T, T) { (x, x) }` at several `T`. -/
def copyCases : List TraitCase :=
  let two (decl : Bool) (plain := true) (linear := false) : StructDecl :=
    { name := "Two", typeParams := [{ name := "T" }], fields := [("a", .param "T"), ("b", .param "T")],
      plain, linear, copy := decl }
  let twice (T : Ty) (ps : List TyParam := []) : Sig :=
    { typeParams := ps, params := [("x", .val, T)], ret := .owned (.tuple [T, T]) }
  let body (T : Ty) : S :=
    .var "r" (.tuple [T, T]) (.assign (.loc "r") (.tuple [.copy (loc "x"), .copy (loc "x")])
      (.ret (.copy (loc "r")) []))
  let case_ (name : String) (T : Ty) (ps : List TyParam) (expect : String) (structs : List StructDecl := []) :
      TraitCase :=
    { name, sig := twice T ps, body := body T, expect, structs }
  let T : Ty := .param "T"
  let twoOf (u : Ty) : Ty := .named "Two" [u] []
  [ case_ "a type parameter bounded Copy" T [{ name := "T", copy := true }] "ok",
    case_ "a type parameter not bounded Copy" T [{ name := "T" }] "core.check.copy",
    case_ "a tuple of Copy types" (.tuple [.bool, u8]) [] "ok",
    case_ "a struct declared Copy at a Copy argument" (twoOf u8) [] "ok" [two true],
    case_ "a struct declared Copy at a Copy type parameter" (twoOf T) [{ name := "T", copy := true }] "ok"
      [two true],
    case_ "a struct declared Copy at a type parameter not bounded Copy" (twoOf T) [{ name := "T" }]
      "core.check.copy" [two true],
    case_ "a struct not declared Copy" (twoOf u8) [] "core.check.copy" [two false],
    case_ "a struct declared Copy with a logical field" (.named "Noted" [] []) [] "ok"
      [{ name := "Noted", fields := [("a", u8), ("n", .logical (.ty (c "Nat")))], plain := true, copy := true }],
    case_ "a struct declared Copy and with cleanup" (twoOf u8) [] "core.check.copy" [two true (plain := false)],
    case_ "a struct declared Copy and !Discard" (twoOf u8) [] "core.check.copy" [two true (linear := true)],
    case_ "a type parameter bounded Copy and ?Discard" T [{ name := "T", copy := true, maybeLinear := true }]
      "core.check.copy" ]

/-- A `Drop` implementation's `drop` (`core.check.drop-def`):
`struct Hold<T: Flag> { v: T }` with `impl<T: Flag> Drop for Hold<T>`,
whose `drop` must take the type's own parameters with the bounds the
type declares. `fn main() -> bool { true }`. -/
def dropDefCases : List TraitCase :=
  let flag : TyParam := { name := "T", bounds := ["Flag"] }
  let hold (ps : List TyParam) (plain := false) : StructDecl :=
    { name := "Hold", typeParams := ps, fields := [("v", .param "T")], plain, drop := some "hold_drop" }
  let holdDrop (ps : List TyParam) (dropDef := true) : Sig :=
    { typeParams := ps, params := [("self", .mut, .named "Hold" [.param "T"] [])], ret := .owned (.tuple [])
      dropDef }
  let case_ (name : String) (decl : List TyParam) (drop : List TyParam) (expect : String) (plain := false)
      (dropDef := true) : TraitCase :=
    { name, structs := [hold decl plain], fns := [("pair_get", pairGetSig), ("hold_drop", holdDrop drop dropDef)]
      bodies := [("pair_get", pairGetBody), ("hold_drop", .ret (.const .unit) [])]
      sig := { params := [], ret := .owned .bool }, body := .ret (.const (.bool true)) [], expect }
  [ case_ "a drop at the type's bounded parameter" [flag] [flag] "ok",
    case_ "a drop at an unbounded parameter" [{ name := "T" }] [{ name := "T" }] "ok",
    case_ "a drop that leaves out the type's bound" [flag] [{ name := "T" }] "core.check.drop-def",
    case_ "a drop that adds Copy" [flag] [{ flag with copy := true }] "core.check.drop-def",
    case_ "a drop that changes Discard" [{ flag with maybeLinear := true }] [flag] "core.check.drop-def",
    case_ "a drop that adds a bound the type does not declare" [{ name := "T" }] [flag] "core.check.drop-def",
    case_ "a drop of a type declared with no cleanup" [flag] [flag] "core.check.drop-def" (plain := true),
    case_ "a drop not marked as a Drop implementation's" [flag] [flag] "core.check.drop-def" (dropDef := false) ]

/-- `clear p` (RFC 0032, `core.check.clear`): `fn main(..) -> bool`. -/
def clearCases : List TraitCase :=
  let case_ (name : String) (sig : Sig) (body : S) (expect : String) (statics : List StaticDecl := []) :
      TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)], bodies := [("pair_get", pairGetBody)],
      sig, body, expect, statics }
  let boolSig (ps : List (String × Mode × Ty)) : Sig := { params := ps, ret := .owned .bool }
  let overwrite (p : Place KTm KTy) (rest : S) : S :=
    .clear p (.assign p (.use (.const (.bool true))) rest)
  let back (x : String) : S := .ret (.copy (loc x)) []
  [ case_ "a plain local overwritten" (boolSig [])
      (.var "x" .bool (.assign (.loc "x") (.use (.const (.bool false))) (overwrite (.loc "x") (back "x"))))
      "ok",
    case_ "a &mut parameter overwritten" (boolSig [("r", .mut, .bool)])
      (overwrite (.loc "r") (back "r")) "ok",
    case_ "a field of an open struct overwritten" (boolSig [("p", .val, pair)])
      (.unpack (loc "p") (overwrite (.field (loc "p") "a")
        (.pack (loc "p") [] (.ret (.copy (.field (loc "p") "a")) [])))) "ok",
    case_ "a field of a whole struct cleared" (boolSig [("p", .val, pair)])
      (overwrite (.field (loc "p") "a") (.ret (.copy (.field (loc "p") "b")) [])) "core.check.move",
    case_ "a & parameter cleared" (boolSig [("r", .shr, .bool)])
      (overwrite (.loc "r") (back "r")) "core.check.hold",
    case_ "a local held by & cleared" (boolSig [])
      (.var "x" .bool (.assign (.loc "x") (.use (.const (.bool false)))
        (.hold "h" false (loc "x") [] (overwrite (.loc "x") (.release "h" [] (back "x"))))))
      "core.check.hold",
    case_ "a static cleared" (boolSig []) (.clear (.stat "LIMIT") (retBool true)) "core.check.clear"
      (statics := [limit]),
    case_ "a value of a type parameter cleared"
      { typeParams := [{ name := "T" }], params := [("x", .val, .param "T")], ret := .owned .bool }
      (.clear (loc "x") (retBool true)) "core.check.clear" ]

structure Case where
  name : String
  sig : Sig
  body : S
  /-- The rule that rejects, or `"ok"`. -/
  expect : String

/-! ## Tuples of places (`core.check.place-tuple`, RFC 0024) -/

def boolPair : Ty := .tuple [.bool, .bool]

/-- `fn order(t: &mut (bool, bool)) -> (bool; pf: @((final t).0 = t.1))`, a
trusted declaration: after the call the first part holds what the second
held. -/
def orderSig : Sig :=
  { params := [("t", .mut, boolPair)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (.field (v (finalName "t")) "0") (.field (v "t") "1")))] }

/-- `fn first_of(t: &(bool, bool)) -> (bool; pf: @(result = t.0))`, trusted. -/
def firstOfSig : Sig :=
  { params := [("t", .shr, boolPair)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") (.field (v "t") "0")))] }

/-- `fn main(y: bool) -> (bool; pf: @(result = <want>))` -/
def tupleMainSig (want : KTm) : Sig :=
  { params := [("y", .val, .bool)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") want))] }

/-- `var a: bool; var b: bool; a := true; b := copy y; var r: bool;
r := <f>(<arg>) -> (h); return (copy <out>) [h]` -/
def tupleMainBody (f : String) (arg : Arg KTm KTy) (out : String) : S :=
  .var "a" .bool (.var "b" .bool
    (.assign (loc "a") (.use (.const (.bool true)))
      (.assign (loc "b") (.use (.copy (loc "y")))
        (.var "r" .bool
          (.assign (loc "r") (.call { callee := .fn f } [arg] [] ["h"] [])
            (.ret (.copy (loc out)) [.term (v "h")]))))))

/-- `fn split(t: &mut (bool, bool)) -> (&mut bool, &mut bool)`: an accessor
that yields a tuple of places (`fn.accessor.one`), here `(t.0, t.<j>)`. -/
def splitSig : Sig :=
  { params := [("t", .mut, boolPair)], ret := .places [(true, .bool), (true, .bool)] }
def splitBody (j : String) : S :=
  .retPlaces [.field (loc "t") "0", .field (loc "t") j] []

/-- `struct Same { a: bool, b: bool, c: bool, same: @(a = b) }`: a field
relating two others. -/
def sameDecl : StructDecl :=
  { name := "Same", fields := [("a", .bool), ("b", .bool), ("c", .bool),
      ("same", .logical (.ty (eq boolTy (v "a") (v "b"))))] }

/-- `fn part(t: &mut Same) -> &mut bool` (or `&bool`), yielding `t.<f>`. -/
def fieldPartSig (ex : Bool) : Sig :=
  { params := [("t", .mut, .named "Same" [] [])], ret := .places [(ex, .bool)] }
def fieldPartBody (f : String) : S := .retPlaces [.field (loc "t") f] []

/-- Repair the proof of a = b after replacing both with c. The value
before the edits remains in the logic context, but its proof is stale. -/
def repackCase (label : String) (lf : List (String × KTm)) (expect : String) : Case :=
  let sig : Sig := { params := [("t", .mut, .named "Same" [] [])], ret := .owned .bool }
  let field := fun f => Place.field (loc "t") f
  let body : S := .var "x" .bool (.var "y" .bool (.unpack (loc "t")
    (.assign (loc "x") (.replace (field "a") (.copy (field "c")))
      (.assign (loc "y") (.replace (field "b") (.copy (field "c")))
        (.repack (loc "t") lf (retBool true))))))
  ⟨"repack " ++ label, sig, body, expect⟩

def tupleCases : List Case := [
  repackCase "fresh proof" [("same", refl boolTy (.field (v "t") "c"))] "ok",
  repackCase "stale proof" [("same", .field (v "t") "same")] "core.check.construct",
  repackCase "missing repair" [] "core.check.construct",
  repackCase "runtime field" [("a", .field (v "t") "c"),
    ("same", refl boolTy (.field (v "t") "c"))] "core.check.construct",
  repackCase "duplicate field" [("same", refl boolTy (.field (v "t") "c")),
    ("same", refl boolTy (.field (v "t") "c"))] "core.check.construct",
  ⟨"an accessor yields by &mut a field another field depends on", fieldPartSig true, fieldPartBody "a",
    "core.check.accessor-def"⟩,
  ⟨"an accessor yields by & a field another field depends on", fieldPartSig false, fieldPartBody "a", "ok"⟩,
  ⟨"an accessor yields by &mut a field no other field depends on", fieldPartSig true, fieldPartBody "c", "ok"⟩,
  ⟨"an accessor yields two apart places of a tuple", splitSig, splitBody "1", "ok"⟩,
  ⟨"an accessor yields one exclusive place twice", splitSig, splitBody "0",
    "core.check.accessor-def"⟩,
  ⟨"a tuple of places lent by &mut, each part written back",
    tupleMainSig (v "y"), tupleMainBody "order" (.muts [loc "a", loc "b"]) "a", "ok"⟩,
  ⟨"the second part does not hold the first's new value",
    tupleMainSig (v "y"), tupleMainBody "order" (.muts [loc "a", loc "b"]) "b", "core.check.join"⟩,
  ⟨"a tuple of places whose parts overlap",
    tupleMainSig (v "y"), tupleMainBody "order" (.muts [loc "a", loc "a"]) "a", "core.check.apart"⟩,
  ⟨"a tuple of places lent by & where &mut is declared",
    tupleMainSig (v "y"), tupleMainBody "order" (.shrs [loc "a", loc "b"]) "a", "core.check.call"⟩,
  ⟨"a tuple of places with a part of another type",
    tupleMainSig (v "y"), tupleMainBody "order" (.muts [loc "a", loc "y", loc "b"]) "a", "core.check.call"⟩,
  ⟨"a tuple of places lent by &, its content the parts'",
    tupleMainSig (c "Bool.true"), tupleMainBody "first_of" (.shrs [loc "a", loc "b"]) "r", "ok"⟩,
  ⟨"a tuple of places lent by &, the fact of another part",
    tupleMainSig (v "y"), tupleMainBody "first_of" (.shrs [loc "a", loc "b"]) "r", "core.check.join"⟩]

/-! ## Logical results (`core.check.call`) -/

/-- `struct Tag<; a: Nat> { b: bool }`. -/
def tagStruct : StructDecl :=
  { name := "Tag", indices := ["a"], fields := [("b", .bool)], plain := true }

/-- `fn fresh_tag() -> (k: Nat; Tag<; k>)`, trusted: its logical result `k`
is bound before the result, whose type names it. -/
def freshTagSig : Sig :=
  { params := [], ret := .owned (.named "Tag" [] [v "k"]), gives := [("k", .ty (c "Nat"))],
    results := 1 }

/-- `var r: Tag<; <idx>>; r := fresh_tag() -> (k); return true` -/
def freshTagBody (idx : KTm) : S :=
  .var "r" (.named "Tag" [] [idx])
    (.assign (loc "r") (.call { callee := .fn "fresh_tag" } [] [] ["k"] [])
      (.ret (.const (.bool true)) []))

def freshMainSig : Sig := { params := [], ret := .owned .bool }

def logicalResultCases : List Case := [
  ⟨"a call binds a logical result the result's type names", freshMainSig, freshTagBody (v "k"), "ok"⟩,
  ⟨"the result's type at another index than the logical result", freshMainSig, freshTagBody (.nat 0),
    "core.check.assign"⟩]

def cases : List Case := [
  ⟨"a field's value is proved at return", firstSig "a", firstBody, "ok"⟩,
  ⟨"the proof is of another field", firstSig "b", firstBody, "core.check.join"⟩,
  ⟨"an integer constant is its snapshot", fiveSig 5, fiveBody 5, "ok"⟩,
  ⟨"the proof is of another constant", fiveSig 6, fiveBody 5, "core.check.join"⟩,
  ⟨"a constant out of range", fiveSig 5, fiveBody 300, "core.check.literal"⟩,
  ⟨"the largest u128 constant", wideSig (2^128 - 1) 128 false, wideBody (2^128 - 1) 128 false, "ok"⟩,
  ⟨"the smallest i128 constant", wideSig (-2^127) 128 true, wideBody (-2^127) 128 true, "ok"⟩,
  ⟨"an i128 constant past its range", wideSig (2^127) 128 true, wideBody (2^127) 128 true,
    "core.check.literal"⟩,
  ⟨"a field of a struct value built here", makeSig, makeBody (.copy (loc "x")), "ok"⟩,
  ⟨"the field holds another value", makeSig, makeBody (.const (.bool true)), "core.check.join"⟩,
  ⟨"a needs proof at a call", callerSig, callerBody true, "ok"⟩,
  ⟨"the needs proof is of another argument", callerSig, callerBody false, "core.check.call"⟩,
  ⟨"a deed split and joined again", roundSig, roundBody, "ok"⟩,
  ⟨"half a deed returned as the whole", roundSig, roundHalf, "core.check.call"⟩,
  ⟨"a deed used after split consumed it", roundSig, roundTwice, "core.check.call"⟩,
  ⟨"a deed the signature gives is not passed", roundSig, roundLeak, "core.check.join"⟩,
  ⟨"a deed is not linear and may be dropped", dropSig false, retTrue [], "ok"⟩,
  ⟨"a linear permission may not be dropped", dropSig true, retTrue [], "core.check.return"⟩,
  ⟨"create with a proof of validity", makeDeedSig, makeDeedBody (refl U star), "ok"⟩,
  ⟨"create with another proof", makeDeedSig, makeDeedBody (c "True.intro"), "core.check.call"⟩,
  ⟨"deeds of two assets joined", mixSig, mixBody, "core.check.call"⟩,
  ⟨"validate gives the stake's validity", knownSig, knownBody (v "h"), "ok"⟩,
  ⟨"a proof of validity not from validate", knownSig, knownBody (c "True.intro"), "core.check.join"⟩,
  ⟨"update with a frame proof", changeSig, changeBody anyFrame, "ok"⟩,
  ⟨"update with no frame proof", changeSig, changeBody (c "True.intro"), "core.check.call"⟩,
  ⟨"validate_two on two deeds with different stakes", twoSig, twoBody "k2" star, "ok"⟩,
  ⟨"validate_two on one deed twice", twoSig, twoBody "k1" star, "core.check.call"⟩,
  ⟨"validate_two with equal stakes", twoSig, twoBody "k1" no, "core.check.call"⟩,
  ⟨"a record built from its field, with its snapshot", wrapSig true, wrapBody "k", "ok"⟩,
  ⟨"the snapshot holds another value", wrapSig false, wrapBody "k", "core.check.join"⟩,
  ⟨"a record built from a deed that is not held", wrapSig true, wrapBody "j", "core.check.call"⟩,
  ⟨"a record taken apart", unwrapSig, openBox "k1" (retTrue [k "k1"]), "ok"⟩,
  ⟨"a record taken apart twice", unwrapSig, openBox "k1" (openBox "k2" (retTrue [k "k1"])), "core.check.call"⟩,
  ⟨"a record's field dropped", unwrapSig, retTrue [k "r"], "core.check.call"⟩,
  ⟨"an erased function splits and joins a deed", erasedRoundSig, erasedRound, "ok"⟩,
  ⟨"an erased function with a runtime result", { erasedRoundSig with ret := .owned .bool },
    erasedRound (fun gs => retTrue gs), "fn.erase.signature"⟩,
  ⟨"an erased function with a runtime parameter",
    { erasedRoundSig with params := [("n", .val, .bool)] }, erasedRound, "fn.erase.signature"⟩,
  ⟨"an erased function with a runtime local", erasedRoundSig, erasedWithLocal, "fn.erase.body"⟩,
  ⟨"an erased function with a loop", erasedRoundSig, erasedLoop, "fn.erase.body"⟩,
  ⟨"an erased function that calls a runtime function", erasedRoundSig, erasedCallsRuntime,
    "fn.erase.body"⟩,
  ⟨"an erased function that aborts", erasedRoundSig, erasedAborts, "fn.erase.body"⟩,
  ⟨"the address of an erased function", addressSig, addressBody, "fn.erase.signature"⟩,
  ⟨"a pointer is copied and returned", samePtrSig (v "p"), samePtrBody, "ok"⟩,
  ⟨"a pointer copy preserves cell identity", cellSig "p", cellBody, "ok"⟩,
  ⟨"a shared address cannot substitute cell identity", cellSig "q", cellBody, "core.check.join"⟩,
  ⟨"two pointers are not known to share an address", addrSig, addrBody, "core.check.join"⟩,
  ⟨"a payload read in its arm", peekSig, peekBody false, "ok"⟩,
  ⟨"a payload read in another variant's arm", peekSig, peekBody true, "core.check.select"⟩,
  ⟨"a place matched in its arms keeps its content at the join", peekSig, peekJoinBody, "ok"⟩,
  ⟨"a payload read through the place is the arm's name", lookSig, lookBody, "ok"⟩,
  ⟨"the arm's equation proves the payload", unwrapOptSig (some_ (v "result")), unwrapOptBody, "ok"⟩,
  ⟨"the arm's equation is not of another variant", unwrapOptSig none_, unwrapOptBody, "core.check.join"⟩,
  ⟨"a variant built, with its value", wrapOptSig, wrapOptBody (refl (.shapeTy optShape) (some_ (v "b"))), "ok"⟩,
  ⟨"a variant built, with another value", wrapOptSig, wrapOptBody (refl (.shapeTy optShape) none_), "core.check.join"⟩,
  ⟨"an abort that borrows Abort", { callerSig with needs := [abortNeeds] }, .abort "ab", "ok"⟩,
  ⟨"an abort with no permission", callerSig, .abort "ab", "core.check.abort"⟩,
  ⟨"an abort that borrows another permission",
    { callerSig with needs := [{ name := "ab", mode := .shr, ty := .perm "Token" .nil, perm := true }] },
    .abort "ab", "core.check.abort"⟩,
  ⟨"an abort that borrows Heap",
    { callerSig with needs := [{ name := "ab", mode := .shr, ty := .root .heap, perm := true }] },
    .abort "ab", "core.check.abort"⟩,
  ⟨"a path ended by a proof of False", { callerSig with generic := [("no", .ty (c "False"))] },
    .absurd (v "no"), "ok"⟩,
  ⟨"a path ended by a proof of something else", { callerSig with generic := [("yes", .ty (c "True"))] },
    .absurd (v "yes"), "core.check.absurd"⟩] ++ tupleCases ++ logicalResultCases

/-- `fn takes_true<p: @True>() -> bool`, a trusted declaration with a proof
in its generic group, as a proved primitive has. -/
def takesTrueSig : Sig :=
  { generic := [("p", .ty (c "True"))], params := [], ret := .owned .bool }

/-- The base program with this file's declarations after its own: `Pair`,
`check`, the record `Box` and a linear permission type `Token`. -/
def withDecls (base : Program) : Program :=
  { base with
    structs := base.structs ++ [{ name := "Pair", fields := [("a", .bool), ("b", .bool)], plain := true },
      tagStruct, sameDecl]
    enums := base.enums ++ [{ name := "Opt", variants := [("None", []), ("Some", [.bool])] }]
    fns := base.fns ++ [("check", checkSig), ("order", orderSig), ("first_of", firstOfSig),
      ("takes_true", takesTrueSig), ("fresh_tag", freshTagSig)]
    records := base.records ++ [box]
    perms := base.perms ++ [("Token", true)] }

/-! ## Holes and current values filled in (`elab.hole`, `logic.capture`) -/

/-- `fn main(x: bool; h: @(x = true)) -> bool { r := check(copy x; <proof>); return copy r }` -/
def holeSig (withFact : Bool) : Sig :=
  { params := [("x", .val, .bool)]
    needs := if withFact then [{ name := "h", ty := .ty (eq boolTy (v "x") (c "Bool.true")) }] else []
    ret := .owned .bool }

def holeBody (proof : KTm) : S :=
  .var "r" .bool
    (.assign (loc "r")
      (.call { callee := .fn "check" } [.val (.copy (loc "x"))] [.term proof] [] [])
      (.ret (.copy (loc "r")) []))

/-- `var y: bool; y := true; let e: @(<y here> = true) := refl; return copy y` -/
def nowBody (y : KTm) : S :=
  .var "y" .bool
    (.assign (loc "y") (.use (.const (.bool true)))
      (.letE "e" (.ty (eq boolTy y (c "Bool.true"))) (refl boolTy (c "Bool.true"))
        (.ret (.copy (loc "y")) [])))

def nowSig : Sig := { params := [], ret := .owned .bool }

/-- `let e: @P := proof; return true`: a fact the kernel checks by
computation. -/
def factBody (P proof : KTm) : S :=
  .letE "e" (.ty P) proof (.ret (.const (.bool true)) [])

/-- `let n: Nat := 5; let e: @(n = m) := refl 5; return true`: a `let`
keeps its value for the proofs after it (`core.ctx`). -/
def letBody (m : Nat) : S :=
  .letE "n" (.ty (c "Nat")) (.nat 5)
    (factBody (eq (c "Nat") (.var "n") (.nat m)) (refl (c "Nat") (.nat 5)))

/-- `Int` arithmetic on numerals, `Int.ofNat n` or `Int.negSucc (n - 1)`. -/
def intNum : Int → KTm
  | .ofNat n => .app (c "Int.ofNat") (.nat n)
  | .negSucc n => .app (c "Int.negSucc") (.nat n)

def intOp (f : String) (a b : KTm) : KTm := apps (c f) [a, b]

/-- `@(f(a, b) == r)` on `Int`, proved by `refl r`. -/
def intFact (f : String) (a b r : Int) : KTm × KTm :=
  (eq (c "Int") (intOp f (intNum a) (intNum b)) (intNum r), refl (c "Int") (intNum r))

/-- `fn main(; g: @True) -> bool { r := takes_true::<<proof>>(); return copy r }` -/
def indexSig : Sig :=
  { params := [], needs := [{ name := "g", ty := .ty (c "True") }], ret := .owned .bool }

def indexBody (proof : KTm) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .fn "takes_true", indices := [proof] } [] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- `fn get(a: [u32; 4], i: usize; h: @(i < bound)) -> u32`. -/
def getSig (bound : Nat) : Sig :=
  { params := [("a", .val, .array (.int 32 false false) (.lit 4)), ("i", .val, .int 64 false false)]
    needs := [{ name := "h", ty := .ty (natLt (intModel 64 false "i") (.nat bound)) }]
    ret := .owned (.int 32 false false) }

/-- `var r: u32; r := copy a[copy i; proof]; return copy r`, the index
of type `ix`. -/
def getBody (proof : KTm) (ix : Operand KTm KTy := .copy (loc "i")) : S :=
  .var "r" (.int 32 false false)
    (.assign (loc "r") (.use (.copy (.elem (loc "a") ix proof)))
      (.ret (.copy (loc "r")) []))

/-- `fn get(a: [u32; 4], i: i64; h: @True) -> u32`: a signed index. -/
def signedGetSig : Sig :=
  { params := [("a", .val, .array (.int 32 false false) (.lit 4)), ("i", .val, .int 64 true false)]
    needs := [{ name := "h", ty := .ty (c "True") }]
    ret := .owned (.int 32 false false) }

/-- A program whose holes and current values are filled in, with what each
should resolve to, or the rule that rejects. -/
structure FillCase where
  name : String
  sig : Sig
  body : S
  expect : Except String (List (Nat × KTm))

def fillCases : List FillCase := [
  ⟨"a hole is the fact in scope", holeSig true, holeBody (.hole 0), .ok [(0, v "h")]⟩,
  ⟨"a hole with no fact for it", holeSig false, holeBody (.hole 0), .error "elab.hole"⟩,
  ⟨"an element's bound is the fact in scope", getSig 4, getBody (.hole 0), .ok [(0, v "h")]⟩,
  ⟨"an element's bound with only a weaker fact", getSig 5, getBody (.hole 0), .error "elab.hole"⟩,
  ⟨"a hole in a call's index is the fact in scope", indexSig, indexBody (.hole 0),
    .ok [(0, v "g")]⟩,
  ⟨"a current value is the local's content", nowSig, nowBody (.now 0 "y"),
    .ok [(0, c "Bool.true")]⟩,
  ⟨"a current value of a local not yet whole", nowSig,
    .var "y" .bool (.letE "e" (.ty (eq boolTy (.now 0 "y") (c "Bool.true")))
      (refl boolTy (c "Bool.true")) (.ret (.const (.bool true)) [])), .error "core.syntax.terms"⟩]

/-- The same programs with what they resolve to written in, and a hole the
ordinary checker meets. -/
def filledCases : List Case := [
  ⟨"a hole filled with the fact in scope", holeSig true, holeBody (v "h"), "ok"⟩,
  ⟨"a current value filled with the content", nowSig, nowBody (c "Bool.true"), "ok"⟩,
  ⟨"an index filled with the fact in scope", indexSig, indexBody (v "g"), "ok"⟩,
  ⟨"a hole left in a checked program", holeSig true, holeBody (.hole 0), "core.syntax.terms"⟩]

/-- Element places of arrays (`core.check.element`). -/
def elemCases : List Case := [
  ⟨"an element in bounds by the fact given", getSig 4, getBody (v "h"), "ok"⟩,
  ⟨"an element with a weaker bound", getSig 5, getBody (v "h"), "core.check.element"⟩,
  ⟨"an element whose index is signed", signedGetSig, getBody (v "h"), "core.check.element"⟩,
  ⟨"an element of a constant index proved by computation", getSig 4,
    getBody (embed (numeralLe 2 4)) (.const (.int 1 64 false false)), "ok"⟩,
  ⟨"an element bound hole left in a checked program", getSig 4, getBody (.hole 0), "core.syntax.terms"⟩]

/-- Arithmetic of the prelude on numerals, which the kernel computes. -/
def arithCases : List Case := [
  ⟨"a let keeps its value", nowSig, letBody 5, "ok"⟩,
  ⟨"a let's value is not another", nowSig, letBody 6, "core.syntax.terms"⟩,
  ⟨"Int division rounds toward zero", nowSig, factBody (intFact "Int.tdiv" (-7) 3 (-2)).1 (intFact "Int.tdiv" (-7) 3 (-2)).2, "ok"⟩,
  ⟨"Int division is not floor division", nowSig, factBody (intFact "Int.tdiv" (-7) 3 (-3)).1 (intFact "Int.tdiv" (-7) 3 (-3)).2, "core.syntax.terms"⟩,
  ⟨"the Int remainder has the dividend's sign", nowSig, factBody (intFact "Int.tmod" (-7) 3 (-1)).1 (intFact "Int.tmod" (-7) 3 (-1)).2, "ok"⟩,
  ⟨"the Int remainder of a negative divisor", nowSig, factBody (intFact "Int.tmod" 7 (-3) 1).1 (intFact "Int.tmod" 7 (-3) 1).2, "ok"⟩,
  ⟨"Int division by zero is zero", nowSig, factBody (intFact "Int.tdiv" (-7) 0 0).1 (intFact "Int.tdiv" (-7) 0 0).2, "ok"⟩,
  ⟨"a 128-bit Euclidean wrap computes", nowSig,
    let m := intNum (2^128)
    let w := intOp "Int.tmod" (intOp "Int.add" (intOp "Int.tmod" (intNum (-1)) m) m) m
    factBody (eq (c "Int") w (intNum (2^128 - 1))) (refl (c "Int") (intNum (2^128 - 1))), "ok"⟩,
  ⟨"Nat division on numerals", nowSig,
    factBody (eq (c "Nat") (apps (c "Nat.div") [.nat 17, .nat 5]) (.nat 3)) (refl (c "Nat") (.nat 3)), "ok"⟩,
  ⟨"a shift right on Nat divides by a power of two", nowSig,
    factBody (eq (c "Nat") (apps (c "shr") [.nat 1000, .nat 3]) (.nat 125)) (refl (c "Nat") (.nat 125)), "ok"⟩,
  ⟨"a shift left on Nat multiplies by a power of two", nowSig,
    factBody (eq (c "Nat") (apps (c "shl") [.nat 3, .nat 4]) (.nat 48)) (refl (c "Nat") (.nat 48)), "ok"⟩,
  ⟨"Nat remainder by zero leaves the dividend", nowSig,
    factBody (eq (c "Nat") (apps (c "Nat.mod") [.nat 17, .nat 0]) (.nat 17)) (refl (c "Nat") (.nat 17)), "ok"⟩,
  ⟨"a negative Int is below a positive one, decided", nowSig,
    factBody (eq boolTy (apps (c "Int.blt") [intNum (-3), intNum 2]) (c "Bool.true")) (refl boolTy (c "Bool.true")), "ok"⟩,
  ⟨"Int.ble decides the order of two negatives", nowSig,
    factBody (eq boolTy (apps (c "Int.ble") [intNum (-2), intNum (-3)]) (c "Bool.false")) (refl boolTy (c "Bool.false")), "ok"⟩,
  ⟨"Int.blt is strict", nowSig,
    factBody (eq boolTy (apps (c "Int.blt") [intNum 5, intNum 5]) (c "Bool.true")) (refl boolTy (c "Bool.true")), "core.syntax.terms"⟩,
  ⟨"Int.beq tells the constructors apart", nowSig,
    factBody (eq boolTy (apps (c "Int.beq") [intNum (-1), intNum 0]) (c "Bool.false")) (refl boolTy (c "Bool.false")), "ok"⟩,
  ⟨"Bool.and of the deciders", nowSig,
    factBody (eq boolTy (apps (c "Bool.and") [apps (c "Nat.beq") [.nat 4, .nat 4], apps (c "Nat.ble") [.nat 9, .nat 2]]) (c "Bool.false")) (refl boolTy (c "Bool.false")), "ok"⟩,
  ⟨"a negative Int below a positive one, by its decider", nowSig,
    factBody (apps (c "Int.lt") [intNum (-3), intNum 2])
      (apps (c "Int.blt.sound") [intNum (-3), intNum 2, refl boolTy (c "Bool.true")]), "ok"⟩,
  ⟨"two negatives ordered by their decider", nowSig,
    factBody (apps (c "Int.le") [intNum (-9), intNum (-4)])
      (apps (c "Int.ble.sound") [intNum (-9), intNum (-4), refl boolTy (c "Bool.true")]), "ok"⟩,
  ⟨"a strict order its decider refutes", nowSig,
    factBody (apps (c "Int.lt") [intNum 5, intNum 5])
      (apps (c "Int.blt.sound") [intNum 5, intNum 5, refl boolTy (c "Bool.true")]), "core.syntax.terms"⟩,
  ⟨"Nat order by its decider", nowSig,
    factBody (apps (c "Nat.le") [.nat 3, .nat 9])
      (apps (c "Nat.ble.sound") [.nat 3, .nat 9, refl boolTy (c "Bool.true")]), "ok"⟩,
  ⟨"Int equality by its decider", nowSig,
    factBody (eq (c "Int") (intNum (-7)) (intNum (-7)))
      (apps (c "Int.beq.sound") [intNum (-7), intNum (-7), refl boolTy (c "Bool.true")]), "ok"⟩,
  ⟨"an Int equality its decider refutes", nowSig,
    factBody (eq (c "Int") (intNum 7) (intNum (-7)))
      (apps (c "Int.beq.sound") [intNum 7, intNum (-7), refl boolTy (c "Bool.true")]), "core.syntax.terms"⟩,
  ⟨"Int and of two negatives", nowSig, factBody (intFact "Int.land" (-6) (-11) (-16)).1 (intFact "Int.land" (-6) (-11) (-16)).2, "ok"⟩,
  ⟨"Int and of mixed signs", nowSig, factBody (intFact "Int.land" 13 (-6) 8).1 (intFact "Int.land" 13 (-6) 8).2, "ok"⟩,
  ⟨"Int or of mixed signs", nowSig, factBody (intFact "Int.lor" 5 (-8) (-3)).1 (intFact "Int.lor" 5 (-8) (-3)).2, "ok"⟩,
  ⟨"Int or of two negatives", nowSig, factBody (intFact "Int.lor" (-6) (-11) (-1)).1 (intFact "Int.lor" (-6) (-11) (-1)).2, "ok"⟩,
  ⟨"Int xor of mixed signs", nowSig, factBody (intFact "Int.xor" 5 (-8) (-3)).1 (intFact "Int.xor" 5 (-8) (-3)).2, "ok"⟩,
  ⟨"Int xor is not or", nowSig, factBody (intFact "Int.xor" (-6) (-11) (-1)).1 (intFact "Int.xor" (-6) (-11) (-1)).2, "core.syntax.terms"⟩,
  ⟨"a right shift of a negative Int floors", nowSig,
    factBody (eq (c "Int") (apps (c "Int.shr") [intNum (-7), .nat 1]) (intNum (-4))) (refl (c "Int") (intNum (-4))), "ok"⟩,
  ⟨"a left shift of a negative Int", nowSig,
    factBody (eq (c "Int") (apps (c "Int.shl") [intNum (-3), .nat 2]) (intNum (-12))) (refl (c "Int") (intNum (-12))), "ok"⟩,
  ⟨"the complement of an Int", nowSig,
    factBody (eq (c "Int") (.app (c "Int.lnot") (intNum 5)) (intNum (-6))) (refl (c "Int") (intNum (-6))), "ok"⟩,
  ⟨"Nat xor on numerals", nowSig,
    factBody (eq (c "Nat") (apps (c "Nat.xor") [.nat 12, .nat 10]) (.nat 6)) (refl (c "Nat") (.nat 6)), "ok"⟩,
  ⟨"Int inequality by its decider", nowSig,
    factBody (.pi (eq (c "Int") (intNum 7) (intNum (-7))) (c "False"))
      (apps (c "Int.beq.refute") [intNum 7, intNum (-7), refl boolTy (c "Bool.false")]), "ok"⟩,
  ⟨"a Nat order refuted by its decider", nowSig,
    factBody (.pi (apps (c "Nat.le") [.nat 9, .nat 3]) (c "False"))
      (apps (c "Nat.ble.refute") [.nat 9, .nat 3, refl boolTy (c "Bool.false")]), "ok"⟩,
  ⟨"a true order is not refuted", nowSig,
    factBody (.pi (apps (c "Int.lt") [intNum (-1), intNum 0]) (c "False"))
      (apps (c "Int.blt.refute") [intNum (-1), intNum 0, refl boolTy (c "Bool.false")]), "core.syntax.terms"⟩]


/-! ## Array and slice contents (RFC 0031) -/

/-- `List.length (fst b) = n` for `b : [u8; 2]`. -/
def arrayLenIs (n : Nat) : KTm :=
  let E := intTy 8 false
  apps (c "Eq" [1]) [c "Nat", listLen E (arrayList E (.nat 2) (v "b")), .nat n]

/-- `fn main(b: [u8; 2]) -> bool gives(@(len(b) = n)) { true # (snd b) }`:
the length of an array's list is its type's, a fact its snapshot carries.
The list is the prelude's (`Lists.withLists`). -/
def listCases : List TraitCase :=
  let arr : Ty := .array u8 (.lit 2)
  let E := intTy 8 false
  let snd : KTm := apps (c "PSigma.snd" [1, 0]) [listTy E, arrayRange E (.nat 2), v "b"]
  let main (n : Nat) : Sig :=
    { params := [("b", .val, arr)], ret := .owned .bool, gives := [("pf", .ty (arrayLenIs n))] }
  let case (name : String) (n : Nat) (expect : String) : TraitCase :=
    { name, sig := main n, body := .ret (.const (.bool true)) [.term snd], expect }
  -- the library's `List` bound to the prelude's (`core.check.bound`)
  let L := Lists.listInductive
  let swapped : ProofKernel.Inductive := { L with ctors := L.ctors.reverse }
  let twoParams : ProofKernel.Inductive :=
    { L with params := 2, type := .pi (.sort 1) L.type }
  let bound (name : String) (d : ProofKernel.Inductive) (expect : String) : TraitCase :=
    { case name 2 expect with bound := [("List", .inductive d)] }
  [case "an array's list has the array's length" 2 "ok",
   case "an array's list said to have another length" 3 "core.check.join",
   bound "the library's list declared as the prelude's" L "ok",
   bound "the library's list with its constructors the other way round" swapped "core.check.bound",
   bound "the library's list with two parameters" twoParams "core.check.bound",
   { bound "a library declaration bound to no prelude inductive" L "core.check.bound" with bound := [("Lst", .inductive { L with name := "Lst" })] },
   -- `Asset` is reserved to the prelude: a program may name the type,
   -- but not build an asset or take one apart
   { case "a definition that names the asset type" 2 "ok" with
       definitions := [{ name := "AssetOfNat", type := .sort 1, value := .app (.constant "Asset" []) (.constant "Nat" []) }] },
   { case "a definition that builds an asset" 2 "core.syntax.decls" with
       definitions := [{ name := "forged", type := .app (.constant "Asset" []) (.constant "Nat" [])
                         value := .app (.app (.constant "Asset.mk" []) (.constant "Nat" [])) (.nat "0") }] },
   { case "a definition that names the asset recursor" 2 "core.syntax.decls" with
       definitions := [{ name := "key", type := .pi (.app (.constant "Asset" []) (.constant "Nat" [])) (.constant "Nat" [])
                         value := .lam (.app (.constant "Asset" []) (.constant "Nat" []))
                           (.app (.app (.app (.app (.constant "Asset.rec" [1]) (.constant "Nat" []))
                             (.lam (.app (.constant "Asset" []) (.constant "Nat" [])) (.constant "Nat" [])))
                             (.lam (.constant "Nat" []) (.bound 0))) (.bound 0)) }] }]

/-- The library's deed rules and `Charter` bound to the prelude's
(`core.check.bound`): equal up to the names of a rule's binders. -/
def boundCases : List TraitCase :=
  let arr : Ty := .array u8 (.lit 2)
  let E := intTy 8 false
  let snd : KTm := apps (c "PSigma.snd" [1, 0]) [listTy E, arrayRange E (.nat 2), v "b"]
  let main : Sig :=
    { params := [("b", .val, arr)], ret := .owned .bool, gives := [("pf", .ty (arrayLenIs 2))] }
  let case (name : String) (bound : List (String × BoundDecl)) (expect : String) : TraitCase :=
    { name, sig := main, body := .ret (.const (.bool true)) [.term snd], expect, bound }
  let split := Deeds.split
  let renamed := sigRenamed split ((sigBinders split).map (· ++ "'"))
  let C : KTm := .var "C"
  let w : KTm := .var "w"
  let otherNeed : FnSig KTm KTy :=
    { split with needs := [{ name := "k", perm := true,
                             ty := Deeds.deed C w (.var "x") (.var "a") }] }
  let fewerGives : FnSig KTm KTy := { split with gives := split.gives.take 1 }
  let T := Deeds.charterTrait
  let key := Pointers.observationType "CellId"
  let location := Pointers.observationType "Addr"
  [case "pointer observations bind to the library" [("Addr", .inductive location),
     ("CellId", .inductive key)] "ok",
   case "pointer observations cannot exchange types" [("Addr", .inductive key)] "core.check.bound",
   { case "pointer observations have no public cell constructor" [] "core.syntax.decls" with
     definitions := [{ name := "madeUp", type := .constant "CellId" []
                       value := .app (.constant "CellId.mk" []) (.nat "1") }] },
   { case "pointer observations have no public address constructor" [] "core.syntax.decls" with
     definitions := [{ name := "madeUp", type := .constant "Addr" []
                       value := .app (.constant "Addr.mk" []) (.nat "1") }] },
   case "the library's split declared as the prelude's" [("Deed::split", .trusted split)] "ok",
   case "the library's split with binders of its own names" [("Deed::split", .trusted renamed)] "ok",
   case "the library's split taking a deed of another stake" [("Deed::split", .trusted otherNeed)] "core.check.bound",
   case "the library's split giving one deed" [("Deed::split", .trusted fewerGives)] "core.check.bound",
   case "a library rule bound to no prelude rule" [("Deed::fuse", .trusted split)] "core.check.bound",
   case "the library's charter declared as the prelude's" [("Charter", .trait T)] "ok",
   case "the library's charter with an associated type" [("Charter", .trait { T with assocs := ["Part"] })] "core.check.bound",
   case "the library's charter with a parameter" [("Charter", .trait { T with params := ["P"] })] "core.check.bound"]

def u32 : Ty := .int 32 false false
def usz : Ty := .int 64 false true
def u32c (n : Nat) : Operand KTm KTy := .const (.int n 32 false false)
def ixc (n : Nat) : Operand KTm KTy := .const (.int n 64 false false)

/-- `fn main() -> (u32; pf: @(result = want))` -/
def u32Main (want : Nat) : Sig :=
  { params := [], ret := .owned u32, gives := [("pf", .ty (eq (intTy 32 false) (v "result") (intConst want 32 false)))] }

/-- `var a: [u32; n]; a := <init>; <rest>` -/
def withArray (n : Nat) (init : RVal KTm KTy) (rest : S) : S :=
  .var "a" (.array u32 (.lit n)) (.assign (loc "a") init rest)

/-- `var r: u32; r := copy a[i; i < 3]; return copy r [proof]` -/
def readAt (i : Nat) (proof : KTm) : S :=
  .var "y" u32 (.assign (loc "y") (.use (.copy (.elem (loc "a") (ixc i) (embed (numeralLe (i + 1) 3)))))
    (.ret (.copy (loc "y")) [.term proof]))

/-- `fn put(x: &mut u32) -> ((); pf: @(final x = 9))`, trusted. -/
def putSig : Sig :=
  { params := [("x", .mut, u32)], ret := .owned (.tuple [])
    gives := [("pf", .ty (eq (intTy 32 false) (v (finalName "x")) (intConst 9 32 false)))] }

/-- Test both the machine result and the range proof in the snapshot. -/
def sliceLengthAt (width : Nat) : TraitCase :=
  let E := intTy 8 false
  let n := listLen E (seqList E (sliceRange width E) (v "s"))
  let size := CTy.int width false true
  { name := s!"slice length at {width} bits"
    sig := { params := [("s", .shr, .slice u8)], ret := .owned size
             gives := [("pf", .ty (eq (c "Nat") (intModel width false "result") n))] }
    body := .var "r" size (.assign (loc "r") (.len (loc "s"))
      (.ret (.copy (loc "r")) [.term (refl (c "Nat") n)]))
    expect := "ok" }

/-- The contents of slices, ranges and array values (`core.check.len`,
`core.check.element`): lists of the prelude, which the kernel computes
where they are built of constants. -/
def seqCases : List TraitCase :=
  let E8 := intTy 8 false
  let E32 := intTy 32 false
  let sList := seqList E8 (sliceRange 64 E8) (v "s")
  let lenSig (want : KTm) : Sig :=
    { params := [("s", .shr, .slice u8)], ret := .owned usz
      gives := [("pf", .ty (eq (c "Nat") (intModel 64 false "result") want))] }
  let lenBody (p : Place KTm KTy) (proof : KTm) : S :=
    .var "r" usz (.assign (loc "r") (.len p) (.ret (.copy (loc "r")) [.term proof]))
  let lit := RVal.array u32 [u32c 1, u32c 2, u32c 3]
  let range := Place.range (loc "a") (ixc 1) (ixc 3)
    (apps (c "And.intro") [natLe (.nat 1) (.nat 3), natLe (.nat 3) (.nat 4),
      embed (numeralLe 1 3), embed (numeralLe 3 4)])
  let put (i : Nat) (rest : S) : S :=
    .var "u" (.tuple []) (.assign (loc "u")
      (.call { callee := .fn "put" } [.mut (.elem (loc "a") (ixc i) (embed (numeralLe (i + 1) 3)))] [] ["h"] []) rest)
  let case (name : String) (sig : Sig) (body : S) (expect : String) : TraitCase :=
    { name, sig, body, expect }
  let restore (i want : Nat) : S :=
    let sub := Place.range (loc "a") (ixc 1) (ixc 3)
      (apps (c "And.intro") [natLe (.nat 1) (.nat 3), natLe (.nat 3) (.nat 3),
        embed (numeralLe 1 3), embed (numeralLe 3 3)])
    let index := Place.elem (loc "b") (ixc 0) (embed (numeralLe 1 2))
    withArray 3 lit (.hold "b" true sub [] (.var "old" u32
      (.assign (loc "old") (.replace index (u32c 12))
        (.release "b" [] (readAt i (refl E32 (intConst want 32 false)))))))
  [case "a range write updates its parent" (u32Main 12) (restore 1 12) "ok",
   case "a range write preserves its neighbor" (u32Main 1) (restore 0 1) "ok",
   case "a range write invalidates the old payload" (u32Main 2) (restore 1 2) "core.check.join",
   case "a slice's len is its list's length" (lenSig (listLen E8 sList))
     (lenBody (loc "s") (refl (c "Nat") (listLen E8 sList))) "ok",
   case "a slice's len said to be zero" (lenSig (.nat 0))
     (lenBody (loc "s") (refl (c "Nat") (.nat 0))) "core.check.join",
   case "an element of an array literal, computed" (u32Main 2)
     (withArray 3 lit (readAt 1 (refl E32 (intConst 2 32 false)))) "ok",
   case "another element of an array literal" (u32Main 3)
     (withArray 3 lit (readAt 1 (refl E32 (intConst 3 32 false)))) "core.check.join",
   case "an element of a repeated value" (u32Main 7)
     (withArray 3 (.repeated (u32c 7) (.lit 3)) (readAt 2 (refl E32 (intConst 7 32 false)))) "ok",
   case "the len of a range of an array, computed"
     { params := [], ret := .owned usz, gives := [("pf", .ty (eq (c "Nat") (intModel 64 false "result") (.nat 2)))] }
     (.var "a" (.array u32 (.lit 4)) (.assign (loc "a") (.array u32 [u32c 1, u32c 2, u32c 3, u32c 4])
       (lenBody range (refl (c "Nat") (.nat 2))))) "ok",
   { name := "an element written through by a call", fns := [("pair_get", pairGetSig), ("put", putSig)], sig := u32Main 9
     body := withArray 3 lit (put 1 (readAt 1 (v "h"))), expect := "ok" },
   { name := "another element than the one written", fns := [("pair_get", pairGetSig), ("put", putSig)], sig := u32Main 9
     body := withArray 3 lit (put 1 (readAt 0 (v "h"))), expect := "core.check.join" }]

/-- `fn f(a: &mut [Opt; 2], i: u64, j: u64; hi: @(i < 2), hj: @(j < 2)) -> bool` -/
def twoIndexSig : Sig :=
  { params := [("a", .mut, .array opt (.lit 2)), ("i", .val, .int 64 false false), ("j", .val, .int 64 false false)]
    needs := [{ name := "hi", ty := .ty (natLt (intModel 64 false "i") (.nat 2)) },
              { name := "hj", ty := .ty (natLt (intModel 64 false "j") (.nat 2)) }]
    ret := .owned .bool }

/-- `case &mut a[j] { None => return false | Some => o := replace(&mut a[i],
None); return copy a[j]@Some.0 }`: `i` and `j` may be one index, so the
write forgets what the `case` fixed of `a[j]` (`core.check.case`). With
`readFirst`, the payload is read before the write. -/
def caseThenReplace (readFirst : Bool) : S :=
  let aj : Place KTm KTy := .elem (loc "a") (.copy (loc "j")) (v "hj")
  let ai : Place KTm KTy := .elem (loc "a") (.copy (loc "i")) (v "hi")
  let none_ : RVal KTm KTy := .variant opt "None" [] []
  let write (rest : S) : S :=
    .var "n" opt (.assign (loc "n") none_ (.var "o" opt (.assign (loc "o") (.replace ai (.move (loc "n"))) rest)))
  let read (rest : S) : S :=
    .var "r" .bool (.assign (loc "r") (.use (.copy (.field (.payload aj "Some") "0"))) rest)
  let ret : S := .ret (.copy (loc "r")) []
  .casePlace true aj "h"
    [("None", .ret (.const (.bool false)) []),
     ("Some", if readFirst then read (write ret) else write (read ret))]

/-- `replace(&mut p, o)` (`core.check.replace`): the old content is the
value and the place then holds the operand's. -/
def replaceCases : List TraitCase :=
  let E32 := intTy 32 false
  let lit := RVal.array u32 [u32c 1, u32c 2, u32c 3]
  let at_ (i : Nat) : Place KTm KTy := .elem (loc "a") (ixc i) (embed (numeralLe (i + 1) 3))
  /- `var o: u32; o := replace(&mut p, v); rest` -/
  let repl (p : Place KTm KTy) (val : Operand KTm KTy) (rest : S) : S :=
    .var "o" u32 (.assign (loc "o") (.replace p val) rest)
  let retOld (want : Nat) : S := .ret (.copy (loc "o")) [.term (refl E32 (intConst want 32 false))]
  let case (name : String) (sig : Sig) (body : S) (expect : String) : TraitCase :=
    { name, sig, body, expect }
  [case "an element replaced holds the new value" (u32Main 9)
     (withArray 3 lit (repl (at_ 1) (u32c 9) (readAt 1 (refl E32 (intConst 9 32 false))))) "ok",
   case "an element beside the one replaced keeps its value" (u32Main 9)
     (withArray 3 lit (repl (at_ 1) (u32c 9) (readAt 0 (refl E32 (intConst 9 32 false))))) "core.check.join",
   case "the value of a replace is the old element" (u32Main 2)
     (withArray 3 lit (repl (at_ 1) (u32c 9) (retOld 2))) "ok",
   case "the value of a replace said to be the new element" (u32Main 9)
     (withArray 3 lit (repl (at_ 1) (u32c 9) (retOld 9))) "core.check.join",
   case "a whole local replaced" (u32Main 5)
     (.var "x" u32 (.assign (loc "x") (.use (u32c 1)) (repl (loc "x") (u32c 5)
       (.ret (.copy (loc "x")) [.term (refl E32 (intConst 5 32 false))])))) "ok",
   case "a moved-out local is not replaced" (u32Main 1)
     (.var "x" u32 (repl (loc "x") (u32c 5) (retOld 1))) "core.check.replace",
   case "an element replaced by a value of another type" (u32Main 2)
     (withArray 3 lit (repl (at_ 1) (.const (.bool true)) (retOld 2))) "core.check.replace",
   { name := "a variant fact about an element ends at a write at another index term"
     enums := [plainOpt], sig := twoIndexSig, body := caseThenReplace false,
     expect := "core.check.select" },
   { name := "a variant fact about an element is used before a write at another index term"
     enums := [plainOpt], sig := twoIndexSig, body := caseThenReplace true, expect := "ok" }]

/-! ## Unions (`types.union`, `core.check.select`) -/

/-- `union Slot<T> { Empty, Full(T) }`, at `t`. -/
def slotDecl (plain : Bool) : EnumDecl :=
  { name := "Slot", typeParams := [{ name := "T" }], variants := [("Empty", []), ("Full", [.param "T"])],
    plain, union := true }
def slot (t : Ty) : Ty := .named "Slot" [t] []

/-- `@(s === Full(..))` at a `Slot` of payload snapshot type `A`: its
`cases` into `Bool` is `true` (`isVariant`). -/
def slotShape (A : KTm) (name : String) : Shape :=
  .enum name (.ofList
    [("Empty", positional (name ++ "::Empty") []), ("Full", positional (name ++ "::Full") [.scalar A])])

def slotIs (A : KTm) (s : KTm) (want : String) (name := "Slot") : KTy :=
  let shape := slotShape A name
  let arm (w : String) (fields : List KTm) : KTm :=
    fields.foldr (fun d body => .lam d body) (c (if w == want then "Bool.true" else "Bool.false"))
  .ty (eq (c "Bool") (.cases shape s (c "Bool") (.ofList [arm "Empty" [], arm "Full" [.shapeTy (.scalar A)]]))
    (c "Bool.true"))

/-- A wrapper owns its inner permission even when it has no state of
its own. Opening it once returns the same Box at the same asset. -/
def wrappedBox (name : String) (changeAsset reopen : Bool) (expect : String) : TraitCase :=
  let shell : PermRecord :=
    { name := "Shell", linear := true
      indices := [("a", Deeds.asset U)], fields := [("storage", box.type [v "a"])] }
  let sig : Sig :=
    { generic := [("x", .ty (Deeds.asset U)), ("y", .ty (Deeds.asset U))]
      needs := [{ name := "owned", ty := boxTy, perm := true }]
      ret := .owned .bool, gives := [("out", boxTy)] }
  let openShell (r : String) (rest : S) : S :=
    .erasedCall [r] {callee := .fn "Shell::open", indices := [v "x"]} [k "sealed"] rest
  let finish := retTrue [k "returned"]
  let body : S :=
    .erasedCall ["sealed", "state"] {callee := .fn "Shell::new", indices := [v (if changeAsset then "y" else "x")]}
      [k "owned"] (openShell "returned" (if reopen then openShell "again" finish else finish))
  { name, expect, records := [shell], impls := [], sig, body }

/-- Even an unused declaration cannot hide a linear permission.
The inner field may be a permission record or an opaque permission. -/
def linearWrapper (name : String) (nested outer inner : Bool) (expect : String) : TraitCase :=
  let ticket : PermRecord := { name := "Ticket", linear := inner, values := [("value", boolTy)] }
  let held := if nested then ticket.type [] else KTy.perm "Token" .nil
  let envelope : PermRecord := { name := "Envelope", linear := outer, fields := [("held", held)] }
  { name, expect, records := [ticket, envelope], impls := [], sig := addressSig, body := retTrue [] }

/-- A wrapper exposes the value described by its inner permission.
Its proof must mention that permission and the stored state. -/
def certifiedBox (name : String) (opening stale : Bool) (expect : String) : TraitCase :=
  let tag (record : String) (value : KTm) : KTy :=
    .ty (eq boolTy (.field (v record) "tag") value)
  let live : PermRecord :=
    { name := "Live", linear := true, indices := [("x", Deeds.asset U)]
      values := [("state", boolTy)]
      fields := [("storage", boxTy), ("matches", tag "storage" (v "state"))] }
  let wrapper := live.type [v "x"]
  let packSig : Sig :=
    { generic := [("x", .ty (Deeds.asset U)), ("a", .ty boolTy), ("b", .ty boolTy)]
      needs := [{ name := "owned", ty := boxTy, perm := true },
                { name := "proof", ty := tag "owned" (v "a") }]
      ret := .owned .bool, gives := [("out", wrapper)] }
  let unpackSig : Sig :=
    { generic := [("x", .ty (Deeds.asset U)), ("b", .ty boolTy)]
      needs := [{ name := "incoming", ty := wrapper, perm := true }]
      ret := .owned .bool, gives := [("out", boxTy),
        ("same", tag "out" (if stale then v "b" else .field (v "incoming") "state"))] }
  let body : S := if opening then
      .erasedCall ["returned", "witness"] {callee := .fn "Live::open", indices := [v "x"]}
        [k "incoming"] (retTrue [k "returned", .term (v "witness")])
    else
      .erasedCall ["sealed", "stateEq"] {callee := .fn "Live::new", indices := [v "x"]}
        [.term (v (if stale then "b" else "a")), k "owned", .term (v "proof")]
        (retTrue [k "sealed"])
  { name, expect, records := [live], impls := [], sig := if opening then unpackSig else packSig, body }

/-- A full slot must contain the advertised payload. The right tag
alone cannot justify a different value. -/
def certifiedPayload (name : String) (stale : Bool) (expect : String) : TraitCase :=
  let shape := slotShape boolTy "Slot"
  let payload (r : String) (t : KTm) :=
    KTy.ty (eq (.shapeTy shape) (.field (v r) "slot") (.variant shape "Full" (.ofList [t])))
  let store : PermRecord :=
    { name := "Store", linear := true, values := [("slot", .shapeTy shape)] }
  let live : PermRecord :=
    { name := "Live", linear := true, values := [("state", boolTy)]
      fields := [("storage", store.type []), ("full", payload "storage" (v "state"))] }
  let sig : Sig :=
    { generic := [("a", .ty boolTy), ("b", .ty boolTy)]
      needs := [{name := "owned", ty := store.type [], perm := true},
                {name := "evidence", ty := payload "owned" (v "a")}]
      ret := .owned .bool, gives := [("out", live.type [])] }
  let body : S := .erasedCall ["sealed", "eqn"] {callee := .fn "Live::new"}
    [.term (v (if stale then "b" else "a")), k "owned", .term (v "evidence")] (retTrue [k "sealed"])
  {name, expect, impls := [], sig, body, records := [store, live]}

/-- Hold the address index fixed. Even a proof of address equality
does not authorize changing the suppressed cell index. -/
def cellReceipt (name which expect : String) : TraitCase :=
  let store : PermRecord :=
    { name := "Store", linear := true, indices := [("id", c "CellId"), ("addr", c "Addr")]
      values := [("slot", boolTy)] }
  let addrAt x := apps (c "Ptr.addr") [boolTy, v x]
  let receipt x := store.type [cellAt x, addrAt "p"]
  let sig : Sig :=
    { generic := [("p", .ty ptrSnap), ("q", .ty ptrSnap)]
      needs := [{ name := "owned", ty := receipt "p", perm := true },
                { name := "same", ty := .ty (eq (c "Addr") (addrAt "p") (addrAt "q")) }]
      ret := .owned .bool, gives := [("out", receipt which)] }
  { name, expect, impls := [], sig, body := retTrue [k "owned"], records := [store] }

/-- State in a permission field survives projection from the runtime
owner. A second owner of the same type need not have that state. -/
def receiptField (name rhs expect : String) : TraitCase :=
  let r : PermRecord := { name := "Receipt", linear := true, values := [("saved", boolTy)] }
  let holder : StructDecl :=
    { name := "Holder", linear := true, fields := [("receipt", .logical (r.type []))] }
  let h : Ty := .named "Holder" [] []
  let read x := KTm.field (.field (v x) "receipt") "saved"
  let sig : Sig :=
    { params := [("a", .shr, h), ("b", .shr, h)], ret := .owned .bool
      gives := [("same", .ty (eq boolTy (read "a") (read rhs)))] }
  let body := retTrue [.term (apps (c "Eq.refl" [1]) [boolTy, read "a"])]
  { name, expect, impls := [], sig, body, records := [r], structs := [holder] }

/-- The evidence in a permission can depend on a runtime sibling.
The outer index and the inner saved value must come from one owner. -/
def indexedReceipt (name rhs expect : String) : TraitCase :=
  let r : PermRecord :=
    { name := "Receipt", linear := true, indices := [("row", boolTy)], values := [("saved", boolTy)]
      fields := [("same", .ty (eq boolTy (v "saved") (v "row")))] }
  let holder : StructDecl :=
    { name := "Holder", linear := true,
      fields := [("key", .bool), ("receipt", .logical (r.type [v "key"]))] }
  let h : Ty := .named "Holder" [] []
  let read f := KTm.field (.field (v "a") "receipt") f
  let sig : Sig :=
    { params := [("a", .shr, h), ("b", .shr, h)], ret := .owned .bool
      gives := [("same", .ty (eq boolTy (read "saved") (.field (v rhs) "key")))] }
  { name, expect, impls := [], sig, body := retTrue [.term (read "same")],
    records := [r], structs := [holder] }

/-- Packing compares a permission with the declared field at the
actual sibling value, including reduction of the saved index. -/
def packReceipt (name rhs expect : String) : TraitCase :=
  let r : PermRecord := { name := "Receipt", linear := true, indices := [("row", boolTy)] }
  let holder : StructDecl :=
    { name := "Holder", linear := true,
      fields := [("key", .bool), ("receipt", .logical (r.type [v "key"]))] }
  let h : Ty := .named "Holder" [] []
  let saved := KTm.app (.lam boolTy (.bound 0)) (v rhs)
  let sig : Sig :=
    { params := [("a", .val, .bool), ("b", .val, .bool)], ret := .owned h
      needs := [{name := "ticket", ty := r.type [saved], perm := true}] }
  let p : Place KTm KTy := .loc "holder"
  let body := Stmt.var "holder" h <| .unpack p <|
    .assign (.field p "key") (.use (.copy (.loc "a"))) <|
    .put (.field p "receipt") "ticket" <| .pack p [] <| .ret (.move p) []
  { name, expect, impls := [], sig, body, records := [r], structs := [holder] }

/-- A proof-only receipt has no observable state beyond its indices.
Reading even that snapshot checks the binding before constructing
the unique empty value. A stateful receipt keeps its actual fields. -/
def receiptEquality (name : String) (stateful : Bool) (rhs expect : String) : TraitCase :=
  let r : PermRecord :=
    { name := "Receipt", linear := true
      indices := [("id", boolTy)]
      values := if stateful then [("value", boolTy)] else []
      fields := [("evidence", .ty (eq boolTy (v "id") (v "id")))] }
  let shape := r.shape [v "id"]
  let state := KTm.shapeTy shape
  let read := fun x => if stateful then v x else KTm.letE state (v x) (.record shape .nil)
  let sig : Sig :=
    { generic := [("id", .ty boolTy)]
      needs := [{name := "a", mode := .shr, ty := r.type [v "id"], perm := true},
                {name := "b", mode := .shr, ty := r.type [v "id"], perm := true}]
      ret := .owned .bool, gives := [("same", .ty (eq state (read "a") (read rhs)))] }
  let body := retTrue [.term (apps (c "Eq.refl" [1]) [state, read "a"])]
  {name, expect, impls := [], sig, body, records := [r]}

/-- A deed depends on both its record's index and current value.
A successful shared read still permits a later owned open. -/
def readDeedField (name expect : String) (field : String := "authority")
    (assetName : String := "id") (old moved : Bool := false) : TraitCase :=
  let r : PermRecord :=
    { name := "Stamp", linear := true, indices := [("id", Deeds.asset U)]
      values := [("value", boolTy)], fields := [("authority", deedOf (v "id") (v "value"))] }
  let state := KTm.field (v "receipt") "value"
  let sig : Sig :=
    { generic := [("id", .ty (Deeds.asset U)), ("other", .ty (Deeds.asset U))]
      needs := [{name := "receipt", ty := r.type [v "id"], perm := true}]
      ret := .owned .bool, gives := [("out", deedOf (v "id") state)] }
  let read (rest : S) := Stmt.erasedCall ["valid"]
    (rule "validate" [v assetName, if old then no else state])
    [.place (.field (.loc "receipt") field) false] rest
  let unpack (rest : S) := Stmt.erasedCall ["d"]
    {callee := .fn "Stamp::open", indices := [v "id"]} [k "receipt"] rest
  let result := retTrue [k "d"]
  let body := if moved then unpack (read result) else read (unpack result)
  {name, expect, impls := [], sig, body, records := [r]}

/-- The child and the parent are two uses of the same permission.
Only two shared uses can coexist. -/
def deedAndParent (name : String) (mode : Mode) (expect : String) : TraitCase :=
  let loan : Sig :=
    { erased := true, generic := [("x", .ty (Deeds.asset U))]
      needs := [{name := "d", mode := .shr, ty := deedOf (v "x") star, perm := true},
                {name := "r", mode, ty := boxTy, perm := true}]
      ret := .owned (.tuple []) }
  let sig : Sig :=
    { generic := loan.generic, needs := [{name := "owner", ty := boxTy, perm := true}]
      ret := .owned .bool }
  let body := Stmt.erasedCall [] {callee := .fn "useBoth", indices := [v "x"]}
    [.place (.field (.loc "owner") "d") false, .perm "owner" mode] (retTrue [])
  { name, expect, impls := [], sig, body, fns := [("useBoth", loan)]
    bodies := [("useBoth", retUnit [])] }

/-- A stored snapshot is duplicable and the owned field is linear.
The equation checked at construction comes back with the field.
A different receipt at the same index cannot supply that equation. -/
def savedInner (name : String) (opening stale : Bool) (expect : String) : TraitCase :=
  let ty := KTm.shapeTy (box.shape [v "x"])
  let agree (a b : KTm) := KTy.ty (eq ty a b)
  let r : PermRecord :=
    { name := "Envelope", linear := true, indices := [("x", Deeds.asset U)]
      values := [("saved", ty)]
      fields := [("held", boxTy), ("same", agree (v "held") (v "saved"))] }
  let wrapper := r.type [v "x"]
  let shared : NeedsParam KTy := { name := "other", ty := boxTy, mode := .shr, perm := true }
  let owned : NeedsParam KTy := { name := "owned", ty := if opening then wrapper else boxTy, perm := true }
  let saved := KTm.field (v "owned") "saved"
  let sig : Sig :=
    { generic := [("x", .ty (Deeds.asset U))]
      needs := [owned, shared], ret := .owned .bool
      gives := if opening then [("child", boxTy),
        ("proof", agree (v "child") (if stale then v "other" else saved))] else [("out", wrapper)] }
  let body := if opening then
      Stmt.erasedCall ["child", "h"] {callee := .fn "Envelope::open", indices := [v "x"]}
        [k "owned"] (retTrue [k "child", .term (v "h")])
    else Stmt.erasedCall ["out", "state"] {callee := .fn "Envelope::new", indices := [v "x"]}
        [.term (v (if stale then "other" else "owned")), k "owned", .term (refl ty (v "owned"))]
        (retTrue [k "out"])
  {name, expect, impls := [], sig, body, records := [r]}

/-- A borrowed permission record exposes its *own* saved state to
the callee. The two children of the same type may disagree. -/
def borrowInner (name expect : String) (field : String := "held")
    (linked : Bool := true) (stale : Bool := false) (assetName : String := "x")
    (runtime : Bool := false) : TraitCase :=
  let ty := KTm.shapeTy (box.shape [v "x"])
  let agree (a b : KTm) := KTy.ty (eq ty a b)
  let r : PermRecord :=
    { name := "Envelope", linear := true, indices := [("x", Deeds.asset U)]
      values := [("saved", ty), ("old", ty)]
      fields := [("held", boxTy), ("second", boxTy)] ++
        if linked then [("same", agree (v "held") (v "saved"))] else [] }
  let tag (t : KTm) := KTm.field t "tag"
  let reports (t : KTm) := KTy.ty (eq boolTy (tag t) (tag t))
  let loan : Sig :=
    { erased := !runtime, generic := [("x", .ty (Deeds.asset U))]
      needs := [{name := "b", mode := .shr, ty := boxTy, perm := true}]
      ret := .owned (if runtime then .bool else .tuple []), gives := [("seen", reports (v "b"))] }
  let saved := KTm.field (v "owner") (if stale then "old" else "saved")
  let sig : Sig :=
    { generic := loan.generic ++ [("other", .ty (Deeds.asset U))]
      needs := [{name := "owner", ty := r.type [v "x"], mode := .shr, perm := true}]
      ret := .owned .bool, gives := [("seen", reports saved)] }
  let target : Target KTm KTy := {callee := .fn "read", indices := [v assetName]}
  let args : List (LArg KTm KTy) := [.place (.field (.loc "owner") field) false]
  let result := retTrue [.term (v "proof")]
  let body := if runtime then Stmt.var "out" .bool
      (.assign (loc "out") (.call target [] args ["proof"] []) result)
    else Stmt.erasedCall ["proof"] target args result
  let give : List (LArg KTm KTy) := [.term (refl boolTy (tag (v "b")))]
  { name, expect, impls := [], sig, body, records := [r], fns := [("read", loan)]
    bodies := [("read", if runtime then retTrue give else retUnit give)] }

/-- A borrowed record carries its proof about its own stored state.
The caller deliberately uses the field name as an index variable. -/
def certifiedBorrow (name field source index expect : String) (nested := false) : TraitCase :=
  let ty := if nested then KTm.shapeTy (.record "Child" (.ofList [("live", .scalar boolTy)])) else boolTy
  let tag (t : KTm) := if nested then KTm.field t "live" else t
  let r : PermRecord :=
    { name := "Certified", linear := true, indices := [("wanted", boolTy)]
      values := [("tag", ty)]
      fields := [("evidence", .ty (eq boolTy (tag (v "tag")) (v "wanted")))] }
  let sig : Sig :=
    { generic := [("tag", .ty boolTy), ("other", .ty boolTy)]
      needs := [{name := "a", mode := .shr, ty := r.type [v "tag"], perm := true},
                {name := "b", mode := .shr, ty := r.type [v "tag"], perm := true}]
      ret := .owned .bool
      gives := [("same", .ty (eq boolTy (tag (.field (v source) "tag")) (v index)))] }
  {name, expect, impls := [], sig, body := retTrue [.term (.field (v "a") field)], records := [r]}

/-- The exact charter implementation is part of a deed index even
when another implementation has the same carrier. -/
def borrowCarrier (name witness expect : String) : TraitCase :=
  let C := v "C"
  let w := v "w"
  let r : PermRecord :=
    { name := "Receipt", linear := true
      indices := [("C", .sort 1), ("w", Deeds.charter C), ("id", Deeds.asset C)]
      values := [("stake", C)]
      fields := [("held", Deeds.deed C w (v "id") (v "stake"))] }
  let sig : Sig :=
    { generic := [("C", .ty (.sort 1)), ("w", .ty (Deeds.charter C)),
                  ("other", .ty (Deeds.charter C)), ("id", .ty (Deeds.asset C))]
      needs := [{name := "r1", mode := .shr, ty := r.type [C, w, v "id"], perm := true}]
      ret := .owned .bool
      gives := [("out", .ty (Deeds.valid C w (.field (v "r1") "stake")))] }
  let body := Stmt.erasedCall ["valid"]
    {callee := .fn "Deed::validate", indices := [C, v witness, v "id", .field (v "r1") "stake"]}
    [.place (.field (.loc "r1") "held") false] (retTrue [.term (v "valid")])
  {name, expect, impls := [], sig, body, records := [r]}

def wrappedCases : List TraitCase := [
  packReceipt "pack reduces a permission index at the stored key" "a" "ok",
  packReceipt "pack rejects a different key after reduction" "b" "core.check.pack",
  indexedReceipt "a permission proof refers to its owner's key" "a" "ok",
  indexedReceipt "a permission proof cannot borrow another key" "b" "core.check.join",
  receiptField "a runtime owner retains its permission state" "a" "ok",
  receiptField "a different owner has its own permission state" "b" "core.check.join",
  borrowCarrier "a borrowed deed keeps its generic charter witness" "w" "ok",
  borrowCarrier "a borrowed deed rejects a different charter on the same carrier" "other" "core.check.call",
  certifiedBorrow "a borrowed proof can read a saved child" "evidence" "a" "tag" "ok" true,
  certifiedBorrow "a saved child proof cannot certify its sibling" "evidence" "b" "tag" "core.check.join" true,
  certifiedBorrow "a borrowed record carries evidence about its state" "evidence" "a" "tag" "ok",
  certifiedBorrow "borrowed evidence belongs to its own state" "evidence" "b" "tag" "core.check.join",
  certifiedBorrow "borrowed evidence keeps the supplied index" "evidence" "a" "other" "core.check.join",
  certifiedBorrow "a borrowed value cannot serve as evidence" "tag" "a" "tag" "core.check.join",
  borrowInner "a runtime call reads the owned child" "ok" (runtime := true),
  borrowInner "a runtime call rejects a sibling equation" "core.check.call" (field := "second") (runtime := true),
  borrowInner "a borrowed child exposes its saved snapshot" "ok",
  borrowInner "a saved description without its equation cannot stand for a child" "core.check.call" (linked := false),
  borrowInner "a sibling equation cannot authorize a child" "core.check.call" (field := "second"),
  borrowInner "a shared child retains its asset" "core.check.call" (assetName := "other"),
  borrowInner "a shared child cannot supply an unrelated snapshot" "core.check.join" (stale := true),
  savedInner "a wrapper records its owned child snapshot" false false "ok",
  savedInner "a wrapper cannot record a different child" false true "core.check.call",
  savedInner "an opened child retains its own snapshot" true false "ok",
  savedInner "an opened child is not a different receipt" true true "core.check.join",
  deedAndParent "a deed and its parent can both be read" .shr "ok",
  deedAndParent "a deed loan blocks moving its parent" .val "core.check.call",
  deedAndParent "a deed loan blocks exclusive access to its parent" .mut "core.check.call",
  readDeedField "a borrowed deed leaves its parent available" "ok",
  readDeedField "a deed field keeps its asset" "core.check.call" (assetName := "other"),
  readDeedField "a deed field keeps its state" "core.check.call" (old := true),
  readDeedField "a state field grants no deed" "core.check.call" (field := "value"),
  readDeedField "an opened record cannot lend a deed" "core.ctx" (moved := true),
  receiptEquality "agreement of proof-only receipts" false "b" "ok",
  receiptEquality "agreement still checks a missing receipt" false "gone" "core.check.join",
  receiptEquality "agreement of a snapshot with itself" true "a" "ok",
  receiptEquality "agreement needs evidence for different snapshots" true "b" "core.check.join",
  certifiedPayload "a wrapper keeps the exact full payload" false "ok",
  certifiedPayload "a wrapper rejects a different full payload" true "core.check.call",
  cellReceipt "a wrapper keeps the logical cell" "p" "ok",
  cellReceipt "a wrapper cannot change cell at equal addresses" "q" "core.check.call",
  certifiedBox "a wrapper accepts proof of its stored state" false false "ok",
  certifiedBox "a wrapper rejects proof of another state" false true "core.check.call",
  certifiedBox "a wrapper opens with proof of its state" true false "ok",
  certifiedBox "a wrapper cannot prove an unrelated state" true true "core.check.join",
  { name := "a wrapper cannot hide a snapshot as proof", expect := "core.syntax.decls",
    records := [{ name := "Wrong", fields := [("proof", .snap (.scalar boolTy))] }],
    impls := [], sig := addressSig, body := retTrue [] },
  { name := "a wrapper cannot hide data as proof", expect := "core.syntax.decls",
    records := [{ name := "Wrong", fields := [("proof", .ty boolTy)] }],
    impls := [], sig := addressSig, body := retTrue [] },
  linearWrapper "a wrapper declared linear keeps its ticket" true true true "ok",
  linearWrapper "a wrapper can discard a discardable field" true false false "ok",
  linearWrapper "a wrapper cannot hide a linear ticket" true false true "core.syntax.decls",
  linearWrapper "a wrapper cannot hide an opaque token" false false false "core.syntax.decls",
  wrappedBox "a wrapper returns its inner permission" false false "ok",
  wrappedBox "a wrapper keeps its inner asset" true false "core.check.call",
  wrappedBox "a wrapper opens only once" false true "core.check.call"]

/-- A record carries both type identity and snapshot. Substituting
only the latter would authorize an unrelated cell of the same width. -/
def storageArgument (name : String) (received wanted : Ty) (expect : String) : TraitCase :=
  let r : PermRecord :=
    { name := "Storage", linear := true
      indices := [(identityName "A", .sort 1), ("A", .sort 1), ("id", c "Nat")]
      values := [("value", v "A")] }
  let need (t : Ty) (snap : KTm) : NeedsParam KTy :=
    { name := "s", mode := .shr, perm := true
      ty := r.type [(permissionIdentity t).getD (.unrepresented "identity"), snap, .nat 1] }
  let sig : Sig := { typeParams := [{ name := "T", maybeLinear := true }]
                     needs := [need (.param "T") (v "T")], ret := .owned .bool }
  let me : Sig := { needs := [need received (intTy 64 false)], ret := .owned .bool }
  let body : S := .var "x" .bool (.assign (loc "x")
    (.call {callee := .fn "read", types := [wanted]} [] [.perm "s" .shr] [] [])
    (.ret (.copy (loc "x")) []))
  { name, expect, records := [r], impls := [], sig := me, body, fns := [("read", sig)]
    bodies := [("read", retTrue [])] }

/-- The same abstract function runs in the source interpreter and after
both shared and specialized erasure. The second proof names an equation
about the payload, which cannot establish fullness. -/
def partibleRoundTrip (name h expect : String) (loan : Option Bool := none) : TraitCase :=
  let t : Ty := .param "T"
  let a : Ty := .assoc partibleTrait "Partial" [t] []
  let tr : TraitDecl :=
    { name := partibleTrait, assocs := ["Partial"]
      interface := .lam (.sort 1) (.lam (.sort 1) boolTy) }
  let d := {slotDecl true with name := "std::partial::Slot"}
  let i : Impl :=
    { ty := u32, trait := partibleTrait, witness := star
      assocTys := [("Partial", .named d.name [u32] [])] }
  let sig : Sig :=
    { typeParams := [{name := "T", maybeLinear := true, bounds := [{trait := partibleTrait}]}]
      params := [("x", .val, t)], ret := .owned t }
  let endProof := match loan with
    | some true => "%7"
    | some false => "%1"
    | none => h
  let finish : S := .var "out" t (.assign (loc "out")
    (.partible (.move (loc "staged")) t (some (v endProof))) (.ret (.move (loc "out")) []))
  let finish : S := match loan with
    | none => finish
    | some ex => .view "b" ex (loc "staged") t (v h) [] (.release "b" [] finish)
  let convert : S := .var "staged" a (.assign (loc "staged")
    (.partible (.move (loc "x")) a none) finish)
  let call : S := .var "r" u32 (.assign (loc "r")
    (.call {callee := .fn "convert", types := [u32]} [.val (u32c 12)] [] [] [])
    (.ret (.copy (loc "r")) []))
  { name, expect, traits := [tr], enums := [d], impls := [i]
    fns := [("convert", sig)], bodies := [("convert", convert)]
    sig := {ret := .owned u32}, body := call }

/-- The caller has to prove the specialized tag. The callee knows
only its own parameter and the evidence named by the contract. -/
def abstractFull (name : String) (full : Bool) (expect : String) : TraitCase :=
  let base := partibleRoundTrip name "%1" expect
  let t : Ty := .param "T"
  let a : Ty := .assoc partibleTrait "Partial" [t] []
  let pred := v (assocName "T" partibleTrait "Partial" ++ "::full")
  let convert : S := .var "out" t (.assign (loc "out")
    (.partible (.move (loc "staged")) t (some (v "h"))) (.ret (.move (loc "out")) []))
  let sig : Sig :=
    { typeParams := [{name := "T", maybeLinear := true, bounds := [{trait := partibleTrait}]}]
      params := [("staged", .val, a)], ret := .owned t
      needs := [{name := "h", ty := .ty (.app pred (v "staged"))}] }
  let slots : Ty := .named "std::partial::Slot" [u32] []
  let init : RVal KTm KTy := if full then .variant slots "Full" [u32c 12] [] else .variant slots "Empty" [] []
  let call : S := .var "r" u32 (.assign (loc "r")
    (.call {callee := .fn "convert", types := [u32]} [.val (.move (loc "p"))]
      [.term (refl boolTy (c "Bool.true"))] [] []) (.ret (.copy (loc "r")) []))
  { base with fns := [("convert", sig)], bodies := [("convert", convert)]
              body := .var "p" slots (.assign (loc "p") init call) }

/-- Constructing an associated companion gives only its empty
snapshot. The same parameter's opened value cannot be discarded. -/
def abstractEmpty (name : String) (useWhole opened : Bool) (expect : String) : TraitCase :=
  let t := partibleRoundTrip name "%1" expect
  let a : Ty := .assoc partibleTrait "Partial" [.param "T"] []
  let dest := if useWhole then CTy.param "T" else a
  let op : RVal KTm KTy := if opened then .partible (.move (loc "x")) a none else .partialEmpty dest
  let ret : S := if opened then .ret (u32c 12) [] else .ret (.move (loc "x")) []
  let body : S := .var "p" dest (.assign (loc "p") op (.endE "p" ret))
  let fns := if opened then t.fns.map (fun (n, f) => (n, { f with ret := .owned u32 })) else t.fns
  { t with fns, bodies := [("convert", body)] }

/-- A floating-point leaf may use the generic conversion with its
own opaque snapshot. The witness must still name the right payload. -/
def floatLeaf (name : String) (w payload : Nat) (expect : String) : TraitCase :=
  let t := partibleRoundTrip name "%1" expect
  let i : Impl :=
    { ty := .float w, trait := partibleTrait, witness := star
      assocTys := [("Partial", .named "std::partial::Slot" [.float payload] [])] }
  let sig : Sig := {params := [("a", .val, .float w)], ret := .owned (.float w)}
  let call : S := .var "r" (.float w) (.assign (loc "r")
    (.call {callee := .fn "convert", types := [.float w]} [.val (.copy (loc "a"))] [] [] [])
    (.ret (.copy (loc "r")) []))
  {t with impls := i :: t.impls, fns := t.fns ++ [("pass", sig)], bodies := t.bodies ++ [("pass", call)]}

/-- Read back an array field after replacing the record through its
view. An unrelated record with the same fields has no such authority. -/
def recordView (name : String) (designated : Bool) (h expect : String) : TraitCase :=
  let d := {slotDecl true with name := "std::partial::Slot"}
  let tr : TraitDecl :=
    { name := partibleTrait, assocs := ["Partial"]
      interface := .lam (.sort 1) (.lam (.sort 1) boolTy) }
  let a := CTy.array u32 (.lit 2)
  let slots := CTy.array (.named d.name [u32] []) (.lit 2)
  let stage : StructDecl := {name := "Stage", fields := [("row",slots)], plain := true}
  let whole : StructDecl := {name := "Whole", fields := [("row",a)], plain := true}
  let s : Ty := .named "Stage" [] []
  let t : Ty := .named "Whole" [] []
  let i : Impl :=
    { ty := t, trait := partibleTrait, witness := star, assocTys := [("Partial",s)] }
  let read : S := .var "out" u32 (.assign (loc "out") (.use (.copy
    (.elem (.field (loc "q") "row") (ixc 1) (embed (numeralLe 2 2)))))
    (.release "q" [] (.ret (.copy (loc "out")) [])))
  let again := Stmt.view "q" false (loc "p") t (v h) [] read
  let write := Stmt.clear (loc "b") (.assign (loc "b")
    (.struct t [("row",.copy (loc "new"))] []) (.release "b" [] again))
  let view := Stmt.view "b" true (loc "p") t (v "%1") [] write
  let init := Stmt.var "p" s (.assign (loc "p") (.struct s [("row",.move (loc "slots"))] []) view)
  let body := withArray 2 (.array u32 [u32c 7, u32c 8]) (.var "slots" slots
    (.assign (loc "slots") (.slotArray (.copy (loc "a")) slots none)
      (.var "new" a (.assign (loc "new") (.array u32 [u32c 3, u32c 12]) init))))
  { name, expect, traits := [tr], enums := [d], structs := [stage, whole]
    impls := if designated then [i] else []
    sig := {ret := .owned u32}, body }

/-- A borrowed slice has a dynamic bound. Its caller supplies each
tag at exactly that bound, even when the body only reads the length. -/
def sliceView (name : String) (ex : Bool) (want expect : String) : TraitCase :=
  let d := {slotDecl true with name := "std::partial::Slot"}
  let t : Ty := .slice (.named d.name [u32] [])
  let A := intTy 32 false
  let E := Shape.asType (some (slotShape A d.name))
  let xs := seqList E (sliceRange 64 E) (v "s")
  let x := apps (c "List.get") [E, xs, .bound 1, .bound 0]
  let tag := match slotIs A x want d.name with
    | .ty t => t
    | _ => c "False"
  let full := KTm.pi (c "Nat") (.pi (natLt (.bound 0) (listLen E xs)) tag)
  let body : S := .view "b" ex (loc "s") (.slice u32) (v "h") []
    (.var "n" usz (.assign (loc "n") (.len (loc "b"))
      (.release "b" [] (.ret (.copy (loc "n")) []))))
  { name, expect, enums := [d], body
    sig := { params := [("s", if ex then .mut else .shr, t)]
             needs := [{name := "h", ty := .ty full}], ret := .owned usz } }

def unionCases : List TraitCase :=
  let readSig (want : String) : Sig :=
    { params := [("s", .val, slot .bool)], needs := [{ name := "h", ty := slotIs boolTy (v "s") want }]
      ret := .owned .bool }
  let read : S := .var "r" .bool (.assign (loc "r")
    (.use (.copy (.field (.payload (loc "s") "Full") "0"))) (.ret (.copy (loc "r")) []))
  let takeSig : Sig :=
    { typeParams := [{ name := "T" }], params := [("s", .val, slot (.param "T"))]
      needs := [{ name := "h", ty := slotIs (.var "T") (v "s") "Full" }], ret := .owned (.param "T") }
  let case_ (name : String) (decl : EnumDecl) (sig : Sig) (body : S) (expect : String) : TraitCase :=
    { name, enums := [decl], fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)], sig, body, expect }
  let roundTrip (name h expect : String) : TraitCase :=
    let a := CTy.array u32 (.lit 2)
    let slots := CTy.array (slot u32) (.lit 2)
    let out : S := .ret (.copy (.elem (loc "r") (ixc 1) (embed (numeralLe 2 2)))) []
    let finish : S := .var "r" a (.assign (loc "r")
      (.slotArray (.move (loc "s")) a (some (v h))) out)
    let body := withArray 2 (.array u32 [u32c 7, u32c 12]) (.var "s" slots
      (.assign (loc "s") (.slotArray (.copy (loc "a")) slots none) finish))
    case_ name (slotDecl true) { ret := .owned u32 } body expect
  let loan (name : String) (ex : Bool) (h : String) (conflict : Bool) (expect : String) : TraitCase :=
    let a := CTy.array u32 (.lit 2)
    let slots := CTy.array (slot u32) (.lit 2)
    let elt := fun x => Place.elem (loc x) (ixc 1) (embed (numeralLe 2 2))
    let finish : S := .var "r" a (.assign (loc "r")
      (.slotArray (.move (loc "s")) a (some (v (if ex then "%7" else "%1"))))
      (.ret (.copy (elt "r")) []))
    let release := Stmt.release "b" [] finish
    let body : S :=
      if conflict then .hold "other" true (loc "s") [] (.release "other" [] release)
      else if ex then .clear (loc "b") (.assign (loc "b") (.array u32 [u32c 7, u32c 12]) release)
      else .var "v" u32 (.assign (loc "v") (.use (.copy (elt "b"))) (.release "b" [] (.ret (.copy (loc "v")) [])))
    let prog := withArray 2 (.array u32 [u32c 7, u32c 8]) (.var "s" slots
      (.assign (loc "s") (.slotArray (.copy (loc "a")) slots none)
        (.view "b" ex (loc "s") a (v h) [] body)))
    case_ name (slotDecl true) { ret := .owned u32 } prog expect
  [ storageArgument "storage accepts its exact integer type" (.int 64 false false) (.int 64 false false) "ok",
    storageArgument "storage rejects same width usize" (.int 64 false false) (.int 64 false true) "core.check.call",
    abstractFull "full contract accepts the matching tag" true "ok",
    abstractFull "full contract rejects an empty argument" false "core.check.call",
    abstractEmpty "empty companion may end" false false "ok",
    abstractEmpty "empty companion cannot construct a payload" true false "core.check.trait",
    abstractEmpty "empty companion does not authorize ending an opened value" false true "core.check.end",
    floatLeaf "floating leaf preserves single precision" 32 32 "ok",
    floatLeaf "floating leaf preserves double precision" 64 64 "ok",
    floatLeaf "floating leaf rejects a different width" 64 32 "core.check.trait",
    partibleRoundTrip "abstract shared view keeps the payload" "%1" "ok" (some false),
    partibleRoundTrip "abstract mutable view restores fullness" "%1" "ok" (some true),
    partibleRoundTrip "abstract view requires fullness" "%2" "core.check.select" (some true),
    sliceView "shared slice view reads its length" false "Full" "ok",
    sliceView "mutable slice view restores its elements" true "Full" "ok",
    sliceView "slice view rejects empty elements" true "Empty" "core.check.select",
    recordView "record view restores the final field" true "%7" "ok",
    recordView "record view rejects a lookalike" false "%7" "core.check.select",
    recordView "record view rejects stale fullness" true "%1" "core.check.select",
    loan "mutable array view restores the changed payload" true "%1" false "ok",
    loan "shared array view reads the original payload" false "%1" false "ok",
    loan "array view requires fullness" true "%2" false "core.check.select",
    loan "array view excludes a competing hold" false "%1" true "core.check.apart",
    partibleRoundTrip "abstract conversion keeps the payload" "%1" "ok",
    partibleRoundTrip "abstract conversion requires fullness" "%2" "core.check.select",
    roundTrip "slot array conversion preserves element order" "%1" "ok",
    roundTrip "slot array conversion needs fullness evidence" "%2" "core.check.select",
    case_ "a union's variant fixed by select, its payload read" (slotDecl true) (readSig "Full")
      (.select (loc "s") "Full" (v "h") read) "ok",
    case_ "a union's payload read with no variant fixed" (slotDecl true) (readSig "Full") read
      "core.check.select",
    case_ "a union's variant fixed by a proof of another variant" (slotDecl true) (readSig "Empty")
      (.select (loc "s") "Full" (v "h") read) "core.check.select",
    case_ "a case on a union" (slotDecl true) (readSig "Full")
      (.case (.move (loc "s")) "g" [("Empty", none, retBool true), ("Full", some ["x"], retBool true)])
      "core.check.case",
    case_ "a union's payload moved out by a select by value" (slotDecl true) takeSig
      (.selectVal (.move (loc "s")) "Full" (v "h") "g" ["x"] (.ret (.move (loc "x")) [])) "ok",
    case_ "a union selected by value with a name for no payload" (slotDecl true) takeSig
      (.selectVal (.move (loc "s")) "Full" (v "h") "g" ["x", "y"] (.ret (.move (loc "x")) []))
      "core.check.select",
    case_ "a union selected by value, then read" (slotDecl true) takeSig
      (.selectVal (.move (loc "s")) "Full" (v "h") "g" ["x"]
        (.ret (.move (.field (.payload (loc "s") "Full") "0")) [])) "core.check.case",
    case_ "a union selected by value with a proof of another variant" (slotDecl true)
      { takeSig with needs := [{ name := "h", ty := slotIs (.var "T") (v "s") "Empty" }] }
      (.selectVal (.move (loc "s")) "Full" (v "h") "g" ["x"] (.ret (.move (loc "x")) []))
      "core.check.select",
    case_ "a union with a payload that is not plain dropped" (slotDecl true)
      { takeSig with ret := .owned (.tuple []) }
      (.select (loc "s") "Full" (v "h") (.var "u" (.tuple [])
        (.assign (loc "u") (.call { callee := .fn "drop", types := [slot (.param "T")] } [.val (.move (loc "s"))] [] [] [])
          (.ret (.const .unit) [])))) "core.ctx.drop" ]

/-- A copied argument is a read at the call. The loan comes from
the other argument. Switching them would lend a local. -/
def accessorCopyCases : List TraitCase :=
  let borrow : Sig := { params := [("byValue", .val, .bool), ("place", .shr, .bool)]
                        ret := .places [(false, .bool)] }
  let wrapper : Sig := { params := [("x", .val, .bool), ("v", .shr, .bool)]
                         ret := .places [(false, .bool)] }
  let call := fun val src =>
    Stmt.holdCall "held" { callee := .fn "borrow" }
      [.val (.copy (loc val)), .shr (loc src)] [] [] [] (.retPlaces [loc "held"] [])
  let scenario := fun name val src expect => ({
    name, impls := [], fns := [("borrow", borrow)]
    bodies := [("borrow", .retPlaces [loc "place"] [])]
    sig := wrapper, body := call val src, expect } : TraitCase)
  [scenario "a copy does not root the returned place" "x" "v" "ok",
   scenario "the borrowed argument must itself be rooted" "v" "x" "core.check.accessor-def"]

/-- Each case as a program of its own: its function is `main`, after the
declarations of `withDecls`. The base program needs `DeedLitmus.withWitnesses`
and `Deeds.withDeeds`. -/
def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  (cases ++ filledCases ++ arithCases ++ elemCases).map (fun t =>
    (s!"kernel proofs, {t.name}", { P with fns := P.fns ++ [("main", t.sig)], bodies := [("main", t.body)] })) ++
  wrappedCases.map (fun t => (s!"kernel proofs, {t.name}", traitProgram P t)) ++
  traitCases.map (fun t => (s!"trait members, {t.name}", traitProgram P t)) ++
  staticCases.map (fun t => (s!"statics, {t.name}", traitProgram P t)) ++
  primCases.map (fun t => (s!"primitive operations, {t.name}", traitProgram P t)) ++
  joinCases.map (fun t => (s!"joins, {t.name}", traitProgram P t)) ++
  dropCases.map (fun t => (s!"drops, {t.name}", traitProgram P t)) ++
  clearCases.map (fun t => (s!"clears, {t.name}", traitProgram P t)) ++
  consumeCases.map (fun t => (s!"consuming arms, {t.name}", traitProgram P t)) ++
  copyCases.map (fun t => (s!"copies, {t.name}", traitProgram P t)) ++
  dropDefCases.map (fun t => (s!"drop definitions, {t.name}", traitProgram P t)) ++
  listCases.map (fun t => (s!"array contents, {t.name}", traitProgram P t)) ++
  boundCases.map (fun t => (s!"bound declarations, {t.name}", traitProgram P t)) ++
  seqCases.map (fun t => (s!"sequence contents, {t.name}", traitProgram P t)) ++
  replaceCases.map (fun t => (s!"replace, {t.name}", traitProgram P t)) ++
  accessorCopyCases.map (fun t => (s!"accessor arguments, {t.name}", traitProgram P t)) ++
  unionCases.map fun t => (s!"unions, {t.name}", traitProgram P t)

/-- Each fill case as a program of its own, its function `main`. -/
def fillPrograms (base : Program) : List (String × Program) :=
  let P := withDecls base
  fillCases.map fun t =>
    (s!"holes, {t.name}", { P with fns := P.fns ++ [("main", t.sig)], bodies := [("main", t.body)] })

end Proverb.CoreSpec.Kernel.KernelLitmus
