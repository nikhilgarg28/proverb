import Proverb.CoreSpec.Shares
import Proverb.CoreSpec.Pointers
import Proverb.CoreSpec.Integers
import Proverb.CoreSpec.Lists
import Proverb.CoreSpec.Exact

/-!
# Chapter 13 programs whose proofs are kernel terms

Small programs whose proofs sit at the sites chapter 13 gives them: the
`gives` proofs at `return`, the `needs` proofs at a call, and the arguments
of the six share rules, which are steps like any other (`CoreSpec.Shares`).
Each accepted program stands beside the same program with one planted
mistake, which must be rejected by the named rule.

`CoreSpecKernelTests.lean` checks each against its expected rule, and
`Export.lean` writes them to `litmus-chapter13/` beside the share litmus
programs, so the compiler's checker is compared with the model on them.
-/
namespace Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel

abbrev S := Stmt KTm KTy
abbrev Sig := FnSig KTm KTy

def pair : Ty := .named "Pair" [] [] []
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

/-! ## The `bool` charter, and erased functions (`fn.erase`, RFC 0023) -/

section Shares
open Proverb.CoreSpec.Kernel.Shares
/-- The charter of `bool` from the model's litmus programs: `join` is
"or", every stake is valid, and `valid(a)` is `a = a`. -/
def boolWitness : KTm :=
  embed (charterWitness (.constant "Bool" []) Proverb.GenericLitmus.boolCharterFields)

def U : KTm := boolTy
def star : KTm := c "Bool.true"
def no : KTm := c "Bool.false"
def W : KTm := boolWitness

def retTrue (gs : List (LArg KTm KTy)) : S := .ret (.const (.bool true)) gs
def retUnit (gs : List (LArg KTm KTy)) : S := .ret (.const .unit) gs

/-- `#[derive(Phantom)] struct Tok { _seal: () }`, sealed to `std`, or the
same declared `!Discard` as `LinTok` (RFC 0080: a permission is an
ordinary Phantom struct). -/
def tokDecl (name : String) (linear : Bool) : StructDecl :=
  { name, fields := [("_seal", .tuple [])], plain := !linear, linear, phantom := true, sealed := some "std" }
def tokTy : Ty := .named "Tok" [] [] []

/-- The snapshot shape of `Tok`, and its one value: a record whose only
field is `()`. Two snapshots `a`, `b` of it are not convertible as
variables (the kernel's structure and unit eta need one side to be a
constructor), but each converts to the canonical value, so `Eq.refl` of
that value proves `a === b`: what `Fungible::same` over a Phantom struct
is proved by (RFC 0080 D22). -/
def tokShape : Shape := .named "Tok" .nil
def tokCanonical : KTm := .record tokShape (.cons (c "PUnit.unit" [1]) .nil)
def sameTokSig : Sig :=
  { params := [], ret := .owned (.tuple []),
    needs := [{ name := "a", ty := .ty (.shapeTy tokShape) }, { name := "b", ty := .ty (.shapeTy tokShape) }],
    gives := [("h", .ty (eq (.shapeTy tokShape) (.var "a") (.var "b")))] }
def sameTok (w : KTm) : S := retUnit [.term (refl (.shapeTy tokShape) w)]
def linTokTy : Ty := .named "LinTok" [] [] []

/-- `std`'s trusted erased `pass(t: Tok) -> Tok`. -/
def passSig : Sig :=
  { params := [("t", .val, tokTy)], ret := .owned tokTy, erased := true, module := some "std" }

/-- `fn round(t: Tok) -> ()`, erased. -/
def erasedRoundSig : Sig :=
  { params := [("t", .val, tokTy)], ret := .owned (.tuple []), erased := true }

/-- `var u: Tok; u := pass(move t); <rest>` -/
def erasedRound (rest : S := retUnit []) : S :=
  .var "u" tokTy (.assign (loc "u") (.call { callee := .fn "pass" } [.val (.move (loc "t"))] [] [] []) rest)

/-- Planted: a runtime local in an erased body. -/
def erasedWithLocal : S :=
  .var "n" .bool (.assign (.loc "n") (.use (.const (.bool true))) (.endE "n" erasedRound))

/-- Planted: an erased body that ends in a loop. -/
def erasedLoop : S :=
  erasedRound (.loop "l" [] [] [] [] [] (.continue "l" []) (retUnit []))

/-- Planted: an erased body that calls a runtime function. -/
def erasedCallsRuntime : S :=
  .var "r" (.tuple []) (.assign (.loc "r") (.call { callee := .fn "check" } [.val (.const (.bool true))] [] [] [])
    (.endE "r" erasedRound))

/-- Planted: an erased body that aborts. -/
def erasedAborts : S := Shares.abortCall "t"

/-- A runtime function that takes the address of an erased one. -/
def addressSig : Sig := { params := [], ret := .owned .bool }
def addressBody : S :=
  .var "p" (.fnPtr [.val] [tokTy] tokTy) (.assign (.loc "p") (.use (.fnAddr "pass" [] [])) (retTrue []))

end Shares

/-! ## Enums (`core.check.case`; payload names bound by an equation) -/

/-- `enum Opt { None, Some(bool) }` -/
def optTy : Ty := .named "Opt" [] [] []
def optShape : Shape := .named "Opt" .nil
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

/-- `fn look(o: &Opt) -> (bool; pf: @(o = Some(result)))`: the payload read
through `o@Some.0` is the arm's name `h.0`, so `h` is the proof. -/
def lookSig : Sig :=
  { params := [("o", .shr, optTy), ("ab", .shr, Shares.abortTy)], ret := .owned .bool
    gives := [("pf", .ty (eq (.shapeTy optShape) (v "o") (some_ (v "result"))))] }
def lookBody : S :=
  .casePlace false (loc "o") "h"
    [("None", Shares.abortCall "ab"),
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
  { params := [("o", .val, optTy), ("ab", .shr, Shares.abortTy)], ret := .owned .bool
    gives := [("pf", .ty (eq (.shapeTy optShape) (v "o") expected))] }
def unwrapOptBody : S :=
  .case (.move (loc "o")) "h"
    [("None", none, Shares.abortCall "ab"), ("Some", some ["x"], .ret (.copy (loc "x")) [.term (v "h")])]

/-- `fn wrap(b: bool) -> (Opt; pf: @(result = Some(b)))` -/
def wrapOptSig : Sig :=
  { params := [("b", .val, .bool)], ret := .owned optTy
    gives := [("pf", .ty (eq (.shapeTy optShape) (v "result") (some_ (v "b"))))] }
def wrapOptBody (proof : KTm) : S :=
  .var "o" optTy (.assign (.loc "o") (.variant optTy "Some" [.copy (loc "b")] [])
    (.ret (.move (loc "o")) [.term proof]))

/-! ## Pointers (`core.syntax.types`: `Ptr T` is `Copy` and plain) -/

def ptrBool : Ty := .ptr .bool
def ptrSnap : KTm := c "Ptr" []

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
    gives := [("pf", .ty (eq (c "Addr" []) (.app (c "Ptr.addr" []) (v "result"))
      (.app (c "Ptr.addr" []) (v "q"))))] }
def addrBody : S :=
  .ret (.copy (loc "p")) [.term (refl (c "Addr" []) (.app (c "Ptr.addr" []) (v "q")))]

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
  { name := "flag_pair", ty := pair, trait := "Flag", witness := star, assocTys := [("Out", out)],
    members := [("get", f)] }

/-- The evidence elaboration writes for `T: Flag` here
(`core.check.evidence`): the first bound at a type parameter, `Wrap<U>`'s
implementation at `U` with `U`'s evidence, and `Pair`'s implementation
for any other type, which proves nothing there. -/
def flagEv : Ty → Ev
  | .param a => .bound (.param a) 0 []
  | .named "Wrap" [T] [] _ => .impl "flag_wrap" [T] [] [flagEv T]
  | _ => .impl "flag_pair" [] [] []

def getOf (T : Ty) (x : String) (ev : Ev := flagEv T) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Flag" [T] "get", evidence := [ev] } [.shr (loc x)] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- `fn main(p: Pair) -> bool { Flag::get<Pair>(&p) }` -/
def concreteSig : Sig := { params := [("p", .val, pair)], ret := .owned .bool }
/-- `fn main<T: Flag>(x: &T) -> bool { Flag::get<T>(&x) }` -/
def boundSig (bounds : List Bound) : Sig :=
  { typeParams := [{ name := "T", bounds }], params := [("x", .shr, .param "T")], ret := .owned .bool }
/-- `fn main() -> <Pair as Flag>::Out[e] { true }`: a projection at a concrete
receiver, normalized by its evidence (`core.check.evidence`). -/
def outSig (e : Ev := flagEv pair) : Sig := { params := [], ret := .owned (.assoc "Flag" "Out" [pair] [] [e]) }

/-- `T::Out` for the bound `T: Flag`. -/
def outOf : Ty → Ty
  | .param a => .assoc "Flag" "Out" [.param a] [] []
  | T => .assoc "Flag" "Out" [T] [] [flagEv T]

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
    (.assign (loc "r") (.call { callee := .fn "id_out", types := [pair], evidence := [flagEv pair] }
        [.val (.const (.bool b))] [] ["pf"] [])
      (.ret (.copy (loc "r")) []))

/-- A program-level case: the declarations it changes, its `main`, and the
rule that rejects it, or `"ok"`. -/
structure TraitCase where
  name : String
  impls : List Impl := [flagImpl]
  fns : List (String × Sig) := [("pair_get", pairGetSig)]
  bodies : List (String × S) := [("pair_get", pairGetBody)]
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
  /-- The trait that is the language item `scope`, if the case names one. -/
  scopeTrait : Option String := none
  /-- Likewise the language item `scope_mut`. -/
  scopeTraitMut : Option String := none
  /-- Likewise the language items `during` and `during_mut`. -/
  duringTrait? : Option String := none
  duringTraitMut? : Option String := none
  /-- Likewise the struct `one_thread`. -/
  oneThread : Option String := none
  /-- Library declarations bound to prelude inductives. -/
  bound : List (String × BoundDecl) := []
  /-- Logical inductive types after the base program's. -/
  inductives : List ProofKernel.Inductive := []

/-- `struct Wrap<T> { v: T }`. -/
def wrapDecl : StructDecl :=
  { name := "Wrap", typeParams := [{ name := "T" }], fields := [("v", .param "T")], plain := true }
def wrapOf (T : Ty) : Ty := .named "Wrap" [T] [] []

/-- `impl<T: Flag> Flag for Wrap<T> { type Out = bool; get = wrap_get; }`. -/
def wrapImpl (ps : List TyParam := [{ name := "T", bounds := ["Flag"] }]) (ty : Ty := wrapOf (.param "T")) : Impl :=
  { name := "flag_wrap", typeParams := ps, ty, trait := "Flag", witness := star, assocTys := [("Out", .bool)],
    members := [("get", "wrap_get")] }

/-- `fn wrap_get<T: Flag>(x: &Wrap<T>) -> bool { true }`. -/
def wrapGetSig (ps : List TyParam := [{ name := "T", bounds := ["Flag"] }]) : Sig :=
  { typeParams := ps, params := [("x", .shr, wrapOf (.param "T"))], ret := .owned .bool }

/-- A permutation of the parameter names cannot change which argument
the trait promises to return. Both candidate bodies meet their own contracts. -/
def binderCases : List TraitCase :=
  let signature (x y r selected : String) : Sig :=
    { params := [(x, .val, .bool), (y, .val, .bool)], ret := .owned .bool, result := r
      gives := [("h", .ty (eq boolTy (v r) (v selected)))] }
  let choose : TraitDecl :=
    { name := "Choose", interface := .lam (.sort 1) boolTy
      members := [("first", signature "a" "b" "result" "a")] }
  let example_ (r selected expect : String) : TraitCase :=
    { name := s!"parameter permutation returns {selected}", traits := [choose]
      impls := [{ ty := pair, trait := "Choose", witness := star, members := [("first", "pick")] }]
      fns := [("pick", signature "b" "a" r selected)]
      bodies := [("pick", .ret (.copy (loc selected)) [.term (refl boolTy (v selected))])]
      sig := { ret := .owned .bool }, body := retBool true, expect }
  [example_ "value" "b" "ok", example_ "result" "a" "core.check.trait"] ++
  -- A member's own type parameters are matched by position, not by name:
  -- `fn keep<U, W>(x: U, y: &W) -> U` is met by `fn<V, X>(x: V, y: &X) -> V`
  -- and not by `fn<V, X>(x: X, y: &V) -> X`, which names the same ones.
  let generic (a b : String) (order : List String := [a, b]) : Sig :=
    { typeParams := order.map fun n => { name := n }
      params := [("x", .val, .param a), ("y", .shr, .param b)], ret := .owned (.param a) }
  let keep : TraitDecl :=
    { name := "Keep", interface := .lam (.sort 1) boolTy, members := [("keep", generic "U" "W")] }
  let renamed (name : String) (sig : Sig) (expect : String) : TraitCase :=
    { name, traits := [keep]
      impls := [{ ty := pair, trait := "Keep", witness := star, members := [("keep", "pair_keep")] }]
      fns := [("pair_keep", sig)], bodies := [("pair_keep", .ret (.move (loc "x")) [])]
      sig := { ret := .owned .bool }, body := retBool true, expect }
  [renamed "a member whose own type parameters are renamed" (generic "V" "X") "ok",
    renamed "a member whose own type parameters are swapped" (generic "X" "V" ["V", "X"]) "core.check.trait"]

/-- What a member asks of its own type parameters (`core.check.trait`,
`core.check.generic`): the function of an implementation asks the same, since
a call that knows only the trait checks only the member's. `trait Ask
{ fn keep<U: ..>(x: U) -> U; }` with an implementation by
`fn pair_keep<V: ..>(x: V) -> V`. -/
def askCases : List TraitCase :=
  let sealTrait : TraitDecl := { name := "Seal", interface := .lam (.sort 1) boolTy }
  let tagged : TraitDecl :=
    { name := "Tagged", interface := .lam (.sort 1) boolTy, indices := [("by", .ty (c "Nat"))] }
  let keep (q : TyParam) (generic : List (String × KTy) := []) (closed : List String := []) : Sig :=
    { typeParams := [q], generic, params := [("x", .val, .param q.name)], ret := .owned (.param q.name), closed }
  let case_ (name : String) (member own : Sig) (expect : String) : TraitCase :=
    let copies := own.typeParams.any (·.copy)
    { name
      traits := [sealTrait, tagged, { name := "Ask", interface := .lam (.sort 1) boolTy, members := [("keep", member)] }]
      impls := [flagImpl, { name := "ask_pair", ty := pair, trait := "Ask", witness := star, members := [("keep", "pair_keep")] }]
      fns := [("pair_get", pairGetSig), ("pair_keep", own)]
      bodies := [("pair_get", pairGetBody), ("pair_keep", .ret (if copies then .copy (loc "x") else .move (loc "x")) [])]
      sig := { ret := .owned .bool }, body := retBool true, expect }
  -- `trait Ask { fn keep<U: ..>(x: U) -> U { x } }`, which nothing implements
  let default_ (name : String) (member own : List String) (expect : String) : TraitCase :=
    let u : TyParam := { name := "U" }
    let self : TyParam := { name := "Self", bounds := ["Ask"], maybeLinear := true }
    { name
      traits := [{ name := "Ask", interface := .lam (.sort 1) boolTy, members := [("keep", keep u [] member)]
                   defaults := [("keep", "dflt_keep")] }]
      fns := [("pair_get", pairGetSig), ("dflt_keep", { keep u [] own with typeParams := [self, u] })]
      bodies := [("pair_get", pairGetBody), ("dflt_keep", .ret (.move (loc "x")) [])]
      sig := { ret := .owned .bool }, body := retBool true, expect }
  let differ := "core.check.trait"
  let one (name : String) (u v : TyParam) (expect : String) :=
    case_ name (keep { u with name := "U" }) (keep { v with name := "V" }) expect
  let flagAt (T : Ty) : Bound := { trait := "Flag", bindings := [("Out", T)] }
  -- A trait's bound may name itself, `U: Flag<Out = <U as Flag>::Out>`: it
  -- fixes nothing, whatever the function's bound says under its own.
  let outOf (tr x : String) : Ty := .assoc tr "Out" [.param x] [] []
  let twinAt (T : Ty) : Bound := { trait := "Twin", bindings := [("Out", T)] }
  let twin : TraitDecl := { flagTrait with name := "Twin", members := [] }
  -- the member gives `<U as Flag>::Out`, and the function a `bool`
  let gives (name : String) (asked given : List Bound) : TraitCase :=
    let sig (x : String) (bounds : List Bound) (ret : Ty) : Sig :=
      { typeParams := [{ name := x, bounds }], params := [("x", .val, .bool)], ret := .owned ret }
    let t := case_ name (sig "U" asked (outOf "Flag" "U")) (sig "V" given .bool) differ
    { t with traits := twin :: t.traits,
             bodies := [("pair_get", pairGetBody), ("pair_keep", retBool true)] }
  -- the conditions as the bounds of hidden parameters, after the member's own
  let hidden (name : String) (asked given : List (List Bound)) :=
    let sig (u : String) (conditions : List (List Bound)) : Sig :=
      let sig := keep { name := u }
      { sig with typeParams := sig.typeParams ++ conditions.mapIdx fun i bounds => { name := s!"$where{i}", bounds } }
    case_ name (sig "U" asked) (sig "V" given)
  let tag (x : String) (n : KTm) : Sig :=
    keep { name := "U", bounds := [{ trait := "Tagged", indices := [n] }] } [(x, .ty (c "Nat"))]
  -- a class that only one of the two has
  [one "a method that asks for the classes its trait does" { name := "", copy := true } { name := "", copy := true } "ok",
    one "a method that asks for a Copy type and its trait does not" { name := "" } { name := "", copy := true } differ,
    one "a method that does not ask for the Copy type its trait does" { name := "", copy := true } { name := "" } differ,
    one "a method that takes linear types as its trait does" { name := "", maybeLinear := true } { name := "", maybeLinear := true } "ok",
    one "a method that takes no linear type and its trait does" { name := "", maybeLinear := true } { name := "" } differ,
    one "a method that takes linear types and its trait does not" { name := "" } { name := "", maybeLinear := true } differ,
    one "a method that takes no type of one thread and its trait does" { name := "", maybeLocal := true } { name := "" } differ,
    one "a method that asks for a Phantom type and its trait does not" { name := "" } { name := "", phantom := true } differ,
    -- bounds, in the same order: a call passes what meets them by position
    one "a method with the bounds of its trait" { name := "", bounds := ["Flag", "Seal"] }
      { name := "", bounds := ["Flag", "Seal"] } "ok",
    one "a method with the bounds of its trait in another order" { name := "", bounds := ["Flag", "Seal"] }
      { name := "", bounds := ["Seal", "Flag"] } differ,
    one "a method with a bound that its trait lacks" { name := "", bounds := ["Flag"] }
      { name := "", bounds := ["Flag", "Seal"] } differ,
    one "a method without a bound of its trait" { name := "", bounds := ["Flag", "Seal"] }
      { name := "", bounds := ["Flag"] } differ,
    -- the associated type that a bound fixes
    one "a method whose bound fixes the type its trait does" { name := "", bounds := [flagAt .bool] }
      { name := "", bounds := [flagAt .bool] } "ok",
    one "a method whose bound fixes a type and its trait's does not" { name := "", bounds := ["Flag"] }
      { name := "", bounds := [flagAt .bool] } differ,
    one "a method whose bound fixes another type than its trait's" { name := "", bounds := [flagAt pair] }
      { name := "", bounds := [flagAt .bool] } differ,
    -- a bound's index is a logical parameter of the member
    case_ "a method whose bound is at its own logical parameter" (tag "n" (v "n")) (tag "m" (v "m")) "ok",
    case_ "a method whose bound is at another index than its trait's" (tag "n" (v "n")) (tag "m" (.nat 0)) differ,
    case_ "a method that asks for a closed type as its trait does" (keep { name := "U" } [] ["U"])
      (keep { name := "V" } [] ["V"]) "ok",
    case_ "a method that asks for a closed type and its trait does not" (keep { name := "U" })
      (keep { name := "V" } [] ["V"]) differ,
    -- conditions on types that the implementation fixes
    hidden "a method with its trait's conditions on fixed types" [["Flag"], ["Seal"]] [["Flag"], ["Seal"]] "ok",
    hidden "a method without its trait's conditions on fixed types" [["Flag"], ["Seal"]] [[], []] "ok",
    hidden "a method without the last of its trait's conditions" [["Flag"], ["Seal"]] [["Flag"], []] "ok",
    hidden "a method with only the last of its trait's conditions" [["Flag"], ["Seal"]] [[], ["Seal"]] differ,
    hidden "a method with a condition that its trait lacks" [["Flag"], []] [["Flag"], ["Seal"]] differ,
    default_ "a default that asks for a closed type as its trait does" ["U"] ["U"] "ok",
    default_ "a default that asks for a closed type and its trait does not" [] ["U"] differ,
    gives "a method that fixes a type that its trait's bound only names"
      [flagAt (outOf "Flag" "U")] [flagAt .bool],
    gives "a method that fixes two types that its trait's bounds only name"
      [flagAt (outOf "Twin" "U"), twinAt (outOf "Flag" "U")] [flagAt .bool, twinAt .bool]]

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
    case_ "a generic implementation whose bound does not hold" (wrapOf .bool) "core.check.evidence",
    { case_ "generic implementation evidence at another type argument" (wrapOf pair) "core.check.evidence" with
      body := getOf (wrapOf pair) "p" (.impl "flag_wrap" [.bool] [] [flagEv pair]) },
    { case_ "generic implementation evidence missing its requirement's" (wrapOf pair) "core.check.evidence" with
      body := getOf (wrapOf pair) "p" (.impl "flag_wrap" [pair] [] []) },
    { case_ "generic implementation evidence whose requirement's evidence is wrong" (wrapOf pair)
        "core.check.evidence" with
      body := getOf (wrapOf pair) "p" (.impl "flag_wrap" [pair] [] [.impl "flag_wrap" [pair] [] [flagEv pair]]) },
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
      (.assign (loc "r") (.call { callee := .fn "dict_of", types := [T], evidence := [flagEv T] } [] [] ["pf"] [])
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

/-- A type that proofs can't describe, such as a function, may implement a
trait whose laws don't speak about it (`core.check.trait`). -/
def standInCases : List TraitCase :=
  let fnTy : Ty := .fnPtr [.val] [.bool] .bool
  let case_ (name : String) (ty : Ty) : TraitCase :=
    { name, impls := [flagImpl, { flagImpl with name := "flag_stand_in", ty, members := [("get", "stand_in_get")] }]
      fns := [("pair_get", pairGetSig), ("stand_in_get", { params := [("x", .shr, ty)], ret := .owned .bool })]
      bodies := [("pair_get", pairGetBody), ("stand_in_get", retBool true)]
      sig := { ret := .owned .bool }, body := retBool true, expect := "ok" }
  [ case_ "an implementation for a function pointer type" fnTy,
    case_ "an implementation for a tuple that holds a function pointer" (.tuple [fnTy, .bool]) ]

/-- `trait Src { type Item; }`, and `trait One<M>`, whose law says that `M`
has one value: `logic fn all(x: ModelOf<M>, y: ModelOf<M>) -> @(x === y);`. -/
def srcTrait : TraitDecl :=
  { name := "Src", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Item"] }
def oneTrait : TraitDecl :=
  { name := "One", params := ["M"]
    interface := .lam (.sort 1) (.lam (.sort 1)
      (.pi (.bound 0) (.pi (.bound 1) (apps (c "Eq" [1]) [.bound 2, .bound 1, .bound 0])))) }
/-- `trait Far { type Next: Src; }` -/
def farTrait : TraitDecl :=
  { name := "Far", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Next"]
    assocBounds := [("Next", { trait := "Src" })] }

/-- `trait Made<M> { logic fn it() -> ModelOf<M>; }`: a value of `M`'s model. -/
def madeTrait : TraitDecl :=
  { name := "Made", params := ["M"], interface := .lam (.sort 1) (.lam (.sort 1) (.bound 0)) }

/-- No type stands in for one that proofs can't describe (`core.check.trait`).
`fn made<T, C: Made<(T, No)>>() gives(ModelOf<(T, No)>) { C::it() }`, where
`No` is a number with a proof of `0 === 1`, is right, and `main` takes the `No`
out of what it gives. Nothing is of that model type. An implementation of
`Made<(A, No)>` that gives the number `0` must be refused at every `A`, also at
a function, which has no model type, and at a type nested too deep to be read.
`depth` is that of the type that `made` names, around `T`. -/
def noStandInCases : List TraitCase :=
  let no : KTm := apps (c "PSigma" [1, 0]) [c "Nat", .lam (c "Nat") (apps (c "Eq" [1]) [c "Nat", .nat 0, .nat 1])]
  let deep (n : Nat) (T : Ty) : Ty := n.repeat .static T
  let ofBoth (T : Ty) : Ty := .tuple [T, .logical (.ty no) .plain] []
  let case_ (name : String) (depth : Nat) (A : Ty) : TraitCase :=
    let made (T : Ty) : Ty := deep depth (ofBoth T)
    let given : KTy := .ty (.shapeTy (.record "()" (.ofList [("0", .scalar (.var (modelName "T"))), ("1", .scalar no)])))
    { name, traits := [madeTrait]
      impls := [flagImpl, { name := "made", ty := pair, trait := "Made", args := [made A], witness := .nat 0, members := [] }]
      fns := [("pair_get", pairGetSig),
        ("made", { typeParams := [{ name := "T" }, { name := "C", bounds := [{ trait := "Made", args := [made (.param "T")] }] }]
                   ret := .owned .bool, gives := [("pf", given)] })]
      bodies := [("pair_get", pairGetBody), ("made", .ret (.const (.bool true)) [.term (v "C::Made")])]
      sig := { ret := .owned .bool, gives := [("pf", .ty no)] }
      body := .var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "made", types := [A, pair], evidence := [.impl "made" [] [] []] } [] [] ["pf"] [])
          (.ret (.copy (loc "r")) [.term (.field (v "pf") "1")]))
      expect := "core.check.trait" }
  [ case_ "a law about a tuple that holds a number is not a law about numbers" 0 u8,
    case_ "a law about a tuple that holds a function is not a law about numbers" 0 (.fnPtr [.val] [.bool] .bool),
    case_ "a law about a deeply nested type is not a law about numbers" 40 (deep 40 (.tuple [])) ]

/-- A function has no model type, so an implementation for one gives a
trait's interface at any type, as long as the interface says nothing about
that parameter (`core.check.trait`). `Sized<M>` holds a number, `Holds<M>` a
value of `M`, and `Over<M>` holds one of the two. -/
def idleParameterCases : List TraitCase :=
  let fnTy : Ty := .fnPtr [.val] [.bool] .bool
  let decl (name : String) (field : ProofKernel.Term) : ProofKernel.Inductive :=
    { name, params := 1, type := .pi (.sort 1) (.sort 1)
      ctors := [{ name := s!"{name}.mk", type := .pi (.sort 1) (.pi field (.app (.constant name []) (.bound 1))) }] }
  let at0 (name : String) : ProofKernel.Term := .app (.constant name []) (.bound 0)
  let sized := decl "Sized" (.constant "Nat" [])
  let holds := decl "Holds" (.bound 0)
  let value (name : String) : KTm := apps (c s!"{name}.mk") [c "Nat", .nat 0]
  let case_ (name : String) (inductives : List ProofKernel.Inductive) (interface : String) (witness : KTm)
      (expect : String) : TraitCase :=
    { name, inductives
      traits := [{ name := "Told", interface := .lam (.sort 1) (.app (c interface) (.bound 0)) }]
      impls := [flagImpl, { name := "told", ty := fnTy, trait := "Told", witness, members := [] }]
      fns := [("pair_get", pairGetSig)], bodies := [("pair_get", pairGetBody)]
      sig := { ret := .owned .bool }, body := retBool true, expect }
  let over (inner : String) : KTm := apps (c "Over.mk") [c "Nat", value inner]
  [ case_ "an implementation for a function of a trait whose laws are not about it" [sized] "Sized" (value "Sized") "ok",
    case_ "an implementation for a function of a trait whose supertrait's laws are not about it"
      [sized, decl "Over" (at0 "Sized")] "Over" (over "Sized") "ok",
    case_ "a law about a function is not a law about numbers" [holds] "Holds" (value "Holds") "core.check.trait",
    case_ "a supertrait's law about a function is not a law about numbers"
      [holds, decl "Over" (at0 "Holds")] "Over" (over "Holds") "core.check.trait" ]

/-- A law of a bound is about the type that the bound names, also where the
body can't tell which type that is (`core.check.trait`, `core.any.open`).
Each program has a law of `One<U>` for some type `U` that depends on the
function's type parameter, or on another opened type. The wrong ones use it
as a law of all numbers, which would prove `0 === 1`. -/
def openedBoundCases : List TraitCase :=
  let T : Ty := .param "T"
  let item (R : Ty) : Ty := .assoc "Src" "Item" [R] [] [.bound R 0 []]
  let next : Ty := .assoc "Far" "Next" [T] [] [.bound T 0 []]
  let one (U : Ty) : Bound := { trait := "One", args := [U] }
  let numbers : KTy := .ty (apps (c "Eq" [1]) [c "Nat", .nat 0, .nat 1])
  let wrong (law : String) : KTm := apps (v law) [.nat 0, .nat 1]
  -- the law itself, about the values of the model type `M`
  let law (M : KTm) : KTy := .ty (.pi M (.pi (M.lift 1 0) (apps (c "Eq" [1]) [M.lift 2 0, .bound 1, .bound 0])))
  let ret (proof : KTm) : S := .ret (.const (.bool true)) [.term proof]
  let opened (A : Ty) (names : List String) (proof : KTm) : S :=
    .openAny (loc "d") A names [] <| .pack (loc "d") [] <| ret proof
  let values (bounds : List (List (String × List Ty))) : Ty :=
    .any (bounds.map fun b => (b.map fun (I, args) => (I, args, []), false)) [] .bool
  let B (i : Nat) : Ty := .param (anyBinder 0 i)
  let base : TraitCase :=
    { name := "", traits := [srcTrait, oneTrait, farTrait], sig := callerSig, body := ret star, expect := "ok" }
  let opens (A : Ty) (names : List String) (gives : KTy) (proof : KTm) : TraitCase :=
    { base with
      sig := { typeParams := [{ name := "T", bounds := ["Src"] }], params := [("d", .val, A)]
               ret := .owned .bool, gives := [("pf", gives)] }
      body := opened A names proof }
  let far (gives : KTy) (proof : KTm) : TraitCase :=
    { base with
      sig := { typeParams := [{ name := "T", bounds := ["Far"] }, { name := "C", bounds := [one (item next)] }]
               params := [], ret := .owned .bool, gives := [("pf", gives)] }
      body := ret proof }
  let ofItem : Ty := values [[("One", [item T])]]
  let both : Ty := values [[("Src", [])], [("One", [item (B 0)])]]
  [ { opens ofItem ["S"] (law (v (modelName (assocName "T" "Src" "Item")))) (v "S::One") with
        name := "an opened type's law about an associated type of a parameter" },
    { opens ofItem ["S"] numbers (wrong "S::One") with
        name := "an opened type's law about an associated type of a parameter, used for numbers"
        expect := "core.check.join" },
    { opens both ["R", "S"] numbers (wrong "S::One") with
        name := "an opened type's law about an associated type of another opened type, used for numbers"
        expect := "core.check.join" },
    { far (.ty (eq boolTy star star)) (refl boolTy star) with
        name := "a law about an associated type of an associated type, not used" },
    { far numbers (wrong "C::One") with
        name := "a law about an associated type of an associated type, used for numbers"
        expect := "core.check.join" },
    { base with
        name := "two types that a body opens, of one name"
        sig := { params := [("d", .val, values [[("Src", [])]]), ("e", .val, values [[("Flag", [])]])], ret := .owned .bool }
        body := .openAny (loc "d") (values [[("Src", [])]]) ["S"] [] <| .pack (loc "d") [] <|
          .openAny (loc "e") (values [[("Flag", [])]]) ["S"] [] <| .pack (loc "e") [] <| retBool true
        expect := "core.any.open" } ]

/-- A bounded struct's instance (`core.check.instance`, `core.check.evidence`):
`struct Held<T: Flag> { v: bool }` read at `Held<pair>`, its `Flag`
evidence carried by the type. Core reads a bounded instance's fields and
variants only once its evidence proves the bounds, so evidence that does
not leaves it with none, as an unmet bound did before evidence. -/
def heldCases : List TraitCase :=
  let held : StructDecl :=
    { name := "Held", typeParams := [{ name := "T", bounds := ["Flag"] }], fields := [("v", .bool)], plain := true }
  let case_ (name : String) (es : List Ev) (expect : String) : TraitCase :=
    { name, structs := [wrapDecl, held], impls := [flagImpl, wrapImpl],
      fns := [("pair_get", pairGetSig), ("wrap_get", wrapGetSig)],
      bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)],
      sig := { params := [("p", .shr, .named "Held" [pair] [] es)], ret := .owned .bool },
      body := .ret (.copy (.field (loc "p") "v")) [], expect }
  [ case_ "a bounded struct read at a type its evidence proves meets the bound" [flagEv pair] "ok",
    case_ "a bounded struct whose evidence names an implementation at another type"
      [.impl "flag_wrap" [pair] [] [flagEv pair]] "core.syntax.places",
    case_ "a bounded struct whose evidence is a bound at a concrete type" [.bound pair 0 []] "core.syntax.places",
    case_ "a bounded struct with more evidence than bounds" [flagEv pair, flagEv pair] "core.syntax.places" ]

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
  { name := "Owned", indices := [("a", .ty (c "Nat"))], fields := [("b", .bool)], plain := true }
def ownedOf (a : KTm) : Ty := .named "Owned" [] [a] []

/-- `trait Tagged<; by: Nat> { fn tag(x: &Self) -> bool; }`. -/
def taggedTrait : TraitDecl :=
  { name := "Tagged", interface := .lam (.sort 1) boolTy, indices := [("by", .ty (c "Nat"))]
    members := [("tag", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }

/-- `impl<; a: Nat> Tagged<; a> for Owned<; a> { tag = owned_tag; }`. -/
def taggedImpl (traitIndices : List KTm := [v "a"]) (ty : Ty := ownedOf (v "a")) : Impl :=
  { name := "tagged_owned", indices := [("a", .ty (c "Nat"))], ty, trait := "Tagged", witness := star, traitIndices,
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

/-- The evidence for `T: Tagged<; _>` here: the first bound at a type
parameter, `Owned<; n>`'s implementation at `n` (`core.check.evidence`). -/
def tagEv : Ty → Ev
  | .named "Owned" [] [n] _ => .impl "tagged_owned" [] [n] []
  | T => .bound T 0 []

/-- `Tagged<T; i>::tag(&x)`. -/
def tagOf (T : Ty) (i : KTm) (x : String) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Tagged" [T] "tag" [i], evidence := [tagEv T] }
        [.shr (loc x)] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- A bounded type whose index is a sibling (`core.check.evidence`,
`types.tuple.dependent`): `h.v` read in
`struct Pack { k: Nat, h: Held<Owned<; k>> }` and in the tuple
`(k: Nat, Held<Owned<; k>>)`, where `struct Held<T: Flag> { v: bool }`. The
evidence names the sibling as the type does, and evidence at another index
proves nothing. -/
def siblingEvidenceCases : List TraitCase :=
  let nat := c "Nat"
  let held : StructDecl :=
    { name := "Held", typeParams := [{ name := "T", bounds := ["Flag"] }], fields := [("v", .bool)], plain := true }
  let heldAt (k e : KTm) : Ty := .named "Held" [ownedOf k] [] [.impl "flag_owned" [] [e] []]
  let flagOwned : Impl :=
    { flagImpl with name := "flag_owned", indices := [("a", .ty nat)], ty := ownedOf (v "a")
                    members := [("get", "owned_flag")] }
  let pack (e : KTm) : StructDecl :=
    { name := "Pack", fields := [("k", .logical (.ty nat) .plain), ("h", heldAt (v "k") e)], plain := true }
  let case_ (name : String) (e : KTm) (T : Ty) (h : String) (expect : String) : TraitCase :=
    { name, impls := [flagImpl, flagOwned], structs := [ownedDecl, held, pack e]
      fns := [("pair_get", pairGetSig), ("owned_flag", ownedTagSig)]
      bodies := [("pair_get", pairGetBody), ("owned_flag", .ret (.copy (.field (loc "x") "b")) [])]
      sig := { params := [("p", .shr, T)], ret := .owned .bool }
      body := .ret (.copy (.field (.field (loc "p") h) "v")) [], expect }
  let packTy : Ty := .named "Pack" [] [] []
  let tup (e : KTm) : Ty := .tuple [.logical (.ty nat) .plain, heldAt (.bound 0) e] []
  [ case_ "a bounded field whose evidence names an earlier field" (v "k") packTy "h" "ok",
    case_ "a bounded field whose evidence is at another index" (.nat 3) packTy "h" "core.syntax.places",
    case_ "a bounded component whose evidence names an earlier component" (v "k") (tup (.bound 0)) "1" "ok",
    case_ "a bounded component whose evidence is at another index" (v "k") (tup (.nat 3)) "1"
      "core.syntax.places" ]

/-- Evidence for an implementation of arrays (`core.check.evidence`):
`impl<T: Flag, const N: usize> Flag for [T; N] { type Out = [T; N]; .. }`.
Evidence gives the length as the const argument it is; its head, and what
it defines, are at that length. -/
def arrayEvidenceCases : List TraitCase :=
  let own : Ty := .array (.param "T") (.param "N")
  let params : List TyParam := [{ name := "T", bounds := ["Flag"] }, { name := "N", const := true }]
  let flagArray : Impl :=
    { name := "flag_array", typeParams := params
      ty := own, trait := "Flag", witness := star, assocTys := [("Out", own)], members := [("get", "array_get")] }
  let arrayGet : Sig := { typeParams := params, params := [("x", .shr, own)], ret := .owned .bool }
  let ev (T : Ty) (n : Len) (e : Ev := flagEv pair) : Ev := .impl "flag_array" [T, .const n] [] [e]
  let base (sig : Sig) (body : S) (name expect : String) : TraitCase :=
    { name, impls := [flagImpl, flagArray], sig, body, expect
      fns := [("pair_get", pairGetSig), ("array_get", arrayGet)]
      bodies := [("pair_get", pairGetBody), ("array_get", retBool true)] }
  let call (T : Ty) (e : Ev) (consts : List String := []) :=
    base { typeParams := consts.map fun x => { name := x, const := true }
           params := [("p", .val, T)], ret := .owned .bool } (getOf T "p" e)
  let project (T : Ty) (e : Ev) :=
    base { params := [("p", .val, T)], ret := .owned (.assoc "Flag" "Out" [T] [] [e]) } (.ret (.move (loc "p")) [])
  let declare (T : Ty) (name : String) : TraitCase :=
    { call pair (flagEv pair) (name := name) (expect := "ok") with
        impls := [flagImpl, { flagArray with ty := T }]
        fns := [("pair_get", pairGetSig), ("array_get", { arrayGet with params := [("x", .shr, T)] })] }
  let two : Ty := .array pair (.lit 2)
  let grid : Ty := .array two (.lit 3)
  let open_ (x : String) : Ty := .array pair (.param x)
  [ call two (ev pair (.lit 2)) (name := "an array's evidence at its length") (expect := "ok"),
    call two (ev pair (.lit 3)) (name := "an array's evidence at another length") (expect := "core.check.evidence"),
    call grid (ev two (.lit 3) (ev pair (.lit 2))) (name := "the evidence of an array of arrays") (expect := "ok"),
    call grid (ev two (.lit 3) (ev pair (.lit 3))) (name := "the evidence of an array of arrays at another inner length")
      (expect := "core.check.evidence"),
    call (open_ "M") (ev pair (.param "M")) (consts := ["M"])
      (name := "an array's evidence at the caller's length") (expect := "ok"),
    -- the implementation's `N` is not the caller's
    call (open_ "N") (ev pair (.param "M")) (consts := ["N", "M"])
      (name := "an array's evidence at another length of the caller's") (expect := "core.check.evidence"),
    project two (ev pair (.lit 2)) (name := "an associated type at an array's length") (expect := "ok"),
    project grid (ev two (.lit 3) (ev pair (.lit 2))) (name := "an associated type at an array of arrays")
      (expect := "ok"),
    declare (.tuple [own, .bool] []) "an implementation whose length stands inside a tuple",
    declare (.array own (.lit 2)) "an implementation whose length stands inside another array" ]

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
      (.assign (loc "r") (.call { callee := .fn "tagged_at", types := [ownedOf (.nat 3)], indices := [i], evidence := [tagEv (ownedOf (.nat 3))] }
          [.shr (loc "p")] [] [] [])
        (.ret (.copy (loc "r")) []))
  let concrete : Sig := { params := [("p", .val, ownedOf (.nat 3))], ret := .owned .bool }
  let generic (bound : List KTm) : Sig :=
    { typeParams := [{ name := "T", bounds := [{ trait := "Tagged", indices := bound }] }]
      generic := [("b", .ty (c "Nat"))], params := [("x", .shr, .param "T")], ret := .owned .bool }
  -- The trait names its index by. A different implementation index
  -- with that name must not capture it in the bound on P.
  let uses : TraitDecl :=
    { name := "Uses", interface := .lam (.sort 1) (.lam (.sort 1) boolTy)
      indices := [("by", .ty (c "Nat"))], params := ["P"]
      paramDecls := [{ name := "P", bounds := [{ trait := "Tagged", indices := [v "by"] }] }] }
  let indexed (n : String) : TraitCase :=
    let good := n == "c"
    let u : Impl :=
      { name := "uses_bool", ty := .bool, trait := "Uses", witness := star
        indices := (if good then ["c"] else ["c", n]).map fun x => (x, .ty (c "Nat"))
        traitIndices := [v "c"], args := [ownedOf (v n)], argumentEvidence := [tagEv (ownedOf (v n))] }
    { case_ s!"indexed argument bound at {n}" { params := [], ret := .owned .bool } (retBool true)
        (if good then "ok" else "core.check.evidence") [taggedImpl, u] with traits := [taggedTrait, uses] }
  [indexed "c", indexed "by", indexed "d"] ++
  [ case_ "a member called at the indices its implementation's head fixes" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "ok",
    case_ "a member called at a trait index its implementation's head does not agree with" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 4) "p") "core.check.evidence",
    case_ "a member called through a bound at its indices" (generic [v "b"])
      (tagOf (.param "T") (v "b") "x") "ok",
    case_ "a member called through a bound at other indices" (generic [v "b"])
      (tagOf (.param "T") (.nat 0) "x") "core.check.evidence",
    case_ "a generic function whose bound names its index, called at the implementation's index"
      concrete (taggedAt (.nat 3)) "ok",
    case_ "a generic function whose bound names its index, called at another index"
      concrete (taggedAt (.nat 4)) "core.check.evidence",
    case_ "a bound that gives none of its trait's indices" concrete
      (.var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "tagged_any", types := [ownedOf (.nat 3)], evidence := [tagEv (ownedOf (.nat 3))] }
            [.shr (loc "p")] [] [] [])
          (.ret (.copy (loc "r")) []))) "core.check.evidence",
    case_ "two implementations whose heads differ only in indices" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait"
      (impls := [taggedImpl, { taggedImpl [.nat 1] (ownedOf (.nat 1)) with indices := [] }]),
    case_ "an implementation's function that does not take its indices first" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait" (tagSig := ownedTagSig []),
    case_ "an implementation index that its head does not fix" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait"
      (impls := [taggedImpl [.nat 0] (ownedOf (.nat 0))]),
    case_ "an implementation whose witness uses an index only the trait's indices fix" concrete
      (tagOf (ownedOf (.nat 3)) (.nat 3) "p") "core.check.trait"
      (impls := [{ taggedImpl (ty := pair) with witness := apps (c "Nat.succ" []) [v "a"] }]) ] ++
  -- A witness may name an index its implementation's type fixes: `trait
  -- Named { logic fn id() -> Nat; }`, `impl<; a: Nat> Named for Owned<; a>
  -- { id = a; }` and `impl<T: Named> Named for Wrap<T> { id = T::id; }`.
  let named : TraitDecl := { name := "Named", interface := .lam (.sort 1) (c "Nat") }
  let ownedNamed : Impl :=
    { name := "named_owned", indices := [("a", .ty (c "Nat"))], ty := ownedOf (v "a"), trait := "Named", witness := v "a" }
  let wrapNamed : Impl :=
    { name := "named_wrap", typeParams := [{ name := "T", bounds := ["Named"] }], ty := wrapOf (.param "T"), trait := "Named",
      witness := v "T::Named" }
  -- `fn id_of<T: Named>() -> bool gives(pf: @(T::id() === T::id()))`
  let idOfSig : Sig :=
    { typeParams := [{ name := "T", bounds := ["Named"] }], ret := .owned .bool
      gives := [("pf", .ty (eq (c "Nat") (v "T::Named") (v "T::Named")))] }
  let namedEv (a : Nat) : Ev := .impl "named_owned" [] [.nat a] []
  let idCase (name : String) (T : Ty) (ev : Ev) (claim : KTm) (expect : String) : TraitCase :=
    { name, impls := [ownedNamed, wrapNamed], traits := [named], structs := [ownedDecl, wrapDecl]
      fns := [("id_of", idOfSig)]
      bodies := [("id_of", .ret (.const (.bool true)) [.term (refl (c "Nat") (v "T::Named"))])]
      sig := { ret := .owned .bool, gives := [("h", .ty (eq (c "Nat") claim (.nat 3)))] }
      body := .var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "id_of", types := [T], evidence := [ev] } [] [] ["pf"] [])
          (.ret (.copy (loc "r")) [.term (v "pf")])), expect }
  [ idCase "a witness that names the index its implementation's type fixes, at that index"
      (ownedOf (.nat 3)) (namedEv 3) (.nat 3) "ok",
    idCase "a witness that names the index its implementation's type fixes, at another index"
      (ownedOf (.nat 4)) (namedEv 4) (.nat 3) "core.check.join",
    idCase "a generic implementation's witness from an indexed type's"
      (wrapOf (ownedOf (.nat 3))) (.impl "named_wrap" [ownedOf (.nat 3)] [] [namedEv 3]) (.nat 3) "ok",
    idCase "a generic implementation's witness from an indexed type's, at another index"
      (wrapOf (ownedOf (.nat 4))) (.impl "named_wrap" [ownedOf (.nat 4)] [] [namedEv 4]) (.nat 3) "core.check.join" ]

/-- `trait Strict: Flag {}`: no members of its own. -/
def strictTrait (supers : List Bound := ["Flag"]) : TraitDecl :=
  { name := "Strict", interface := .lam (.sort 1) boolTy, supers }

/-- `impl Strict for Pair`, or `impl<T: Strict> Strict for Wrap<T>`, with
the evidence that its type meets `Flag`: `Wrap<T>`'s implementation at
`T`, whose `Flag` is its `Strict` bound's supertrait. -/
def strictImpl (ps : List TyParam := []) (ty : Ty := pair)
    (supers : List Ev := [match ty with
      | .named "Wrap" [T] [] _ => .impl "flag_wrap" [T] [] [.bound T 0 [0]]
      | T => flagEv T]) : Impl :=
  { name := if ps.isEmpty then "strict_pair" else "strict_wrap", typeParams := ps, ty, trait := "Strict",
    witness := star, supers }

/-- Supertraits (`core.check.trait`): a bound brings its supertraits, and an
implementation needs one of each supertrait for its type. -/
def superCases : List TraitCase :=
  let strictT : List TyParam := [{ name := "T", bounds := ["Strict"] }]
  let base : TraitCase :=
    { name := "", traits := [strictTrait], impls := [flagImpl, strictImpl], sig := boundSig ["Strict"],
      body := getOf (.param "T") "x" (.bound (.param "T") 0 [0]), expect := "ok" }
  [ { base with name := "a member of a supertrait called through a bound" },
    { base with name := "a member of a trait called through a bound on another trait"
                traits := [strictTrait []], impls := [flagImpl, strictImpl (supers := [])]
                expect := "core.check.evidence" },
    { base with name := "an implementation whose type does not implement its supertrait"
                impls := [strictImpl], sig := concreteSig, body := getOf pair "p", expect := "core.check.evidence" },
    { base with name := "an implementation with no evidence for its supertrait"
                impls := [flagImpl, strictImpl (supers := [])], expect := "core.check.evidence" },
    { base with name := "an implementation whose supertrait evidence names an implementation of another trait"
                impls := [flagImpl, strictImpl (supers := [.impl "strict_pair" [] [] []])]
                expect := "core.check.evidence" },
    { base with name := "a generic implementation whose supertrait evidence is a bound at another type"
                structs := [wrapDecl]
                impls := [flagImpl, wrapImpl, strictImpl, strictImpl [{ name := "T", bounds := ["Flag"] }] (wrapOf (.param "T"))
                  [.bound (wrapOf (.param "T")) 0 []]]
                fns := [("pair_get", pairGetSig), ("wrap_get", wrapGetSig)]
                bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)]
                expect := "core.check.evidence" },
    { base with name := "a generic implementation whose supertrait holds through its bound"
                structs := [wrapDecl], impls := [flagImpl, wrapImpl, strictImpl, strictImpl strictT (wrapOf (.param "T"))]
                fns := [("pair_get", pairGetSig), ("wrap_get", wrapGetSig)]
                bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)] },
    { base with name := "a trait that is its own supertrait"
                traits := [strictTrait ["Flag", "Strict"]], expect := "core.check.trait" } ]

/-- `trait Sure: Flag { law sure: @(flag(Self) === true) }`, where `Flag`'s
interface is its flag: `Sure`'s interface takes the receiver's `Flag`
dictionary after its own parameters (`TraitDecl.superDicts`), so its law
names the supertrait's member. -/
def sureTrait (supers superDicts : List Bound := ["Flag"]) : TraitDecl :=
  { name := "Sure", supers, superDicts
    interface := .lam (.sort 1) (.lam boolTy (eq boolTy (.bound 0) star)) }

/-- `impl Sure for Pair`: its witness proves the flag of `Pair`'s `Flag`
implementation is `true`. -/
def sureImpl : Impl :=
  { name := "sure_pair", ty := pair, trait := "Sure", witness := refl boolTy star, supers := [flagEv pair] }

/-- Supertrait dictionaries in an interface (`core.check.trait`): the
witness is checked at the dictionary of the implementation of the
supertrait, and a bound's dictionary is typed at the bound's own. -/
def superDictCases : List TraitCase :=
  let base : TraitCase :=
    { name := "", traits := [sureTrait], impls := [flagImpl, sureImpl], sig := boundSig ["Sure"],
      body := getOf (.param "T") "x" (.bound (.param "T") 0 [0]), expect := "ok" }
  [ { base with name := "an interface over a supertrait's dictionary, through a bound" },
    { base with name := "an implementation whose witness holds at the supertrait's witness"
                sig := concreteSig, body := getOf pair "p" },
    { base with name := "an implementation whose witness fails at the supertrait's witness"
                impls := [{ flagImpl with witness := no }, sureImpl], sig := concreteSig
                body := getOf pair "p", expect := "core.check.trait" },
    { base with name := "an interface over the dictionary of a trait that is not a supertrait"
                traits := [sureTrait [] ["Flag"]], impls := [flagImpl, sureImpl]
                sig := concreteSig, body := getOf pair "p", expect := "core.check.trait" } ]

/-- `fn fixed<T: Flag<Out = bool>>(x: T::Out) -> bool { x }`: a bound that
fixes an associated type. -/
def fixedSig (bound : Bound := { trait := "Flag", bindings := [("Out", .bool)] }) : Sig :=
  { typeParams := [{ name := "T", bounds := [bound] }], params := [("x", .val, outOf (.param "T"))]
    ret := .owned .bool }

/-- `let r = fixed::<T>(true); r`, with the evidence of `fixed`'s bound. -/
def fixedCall (T : Ty) (ev : Ev := flagEv T) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .fn "fixed", types := [T], evidence := [ev] }
        [.val (.const (.bool true))] [] [] [])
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
    { base with name := "a call missing its bound's evidence"
                body := .var "r" .bool (.assign (loc "r")
                  (.call { callee := .fn "fixed", types := [pair] } [.val (.const (.bool true))] [] [] [])
                  (.ret (.copy (loc "r")) []))
                expect := "core.check.evidence" },
    { base with name := "a call where the implementation gives another type than the bound fixes"
                impls := [flagImpl (.int 8 false false)], expect := "core.check.evidence" },
    { base with name := "an associated type a supertrait's bound fixes"
                traits := [strictFixed], impls := [flagImpl, strictImpl]
                fns := [("pair_get", pairGetSig), ("fixed", fixedSig "Strict")]
                body := fixedCall pair (.impl "strict_pair" [] [] []) },
    { base with name := "an implementation whose supertrait's bound fixes another type"
                traits := [strictFixed], impls := [flagImpl (.int 8 false false), strictImpl]
                fns := [("pair_get", pairGetSig), ("fixed", fixedSig "Strict")]
                body := retBool true, expect := "core.check.evidence" } ] ++
  -- `impl<T: Flag> Flag for Wrap<T> { type Out = T::Out; .. }`: what the
  -- bound fixes is read by the evidence for the implementation's own bound
  let forwards (out : Ty) : TraitCase :=
    { base with structs := [wrapDecl]
                impls := [flagImpl out, { wrapImpl with assocTys := [("Out", outOf (.param "T"))] }]
                fns := base.fns ++ [("wrap_get", wrapGetSig)]
                bodies := base.bodies ++ [("wrap_get", retBool true)]
                body := fixedCall (wrapOf pair) }
  [ { forwards .bool with name := "an implementation that forwards the type the bound fixes" },
    { forwards (.int 8 false false) with name := "an implementation that forwards another type than the bound fixes"
                                         expect := "core.check.evidence" } ] ++
  -- `fn given<T: Flag<Out = bool>, F: Give<bool>>(x: O) -> O`, `O` being
  -- `<F as Give<T::Out>>::Out`:
  -- the projection is of the bound at `bool`, as `T`'s bound makes it
  let give : TraitDecl :=
    { name := "Give", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)), params := ["R"]
      assocs := ["Out"], members := [] }
  let given (out : Ty) : TraitCase :=
    let O : Ty := .assoc "Give" "Out" [.param "F", outOf (.param "T")] [] []
    { base with
      traits := [give]
      impls := [flagImpl, { name := "give_pair", ty := pair, trait := "Give", args := [.bool], witness := star
                            assocTys := [("Out", out)] }]
      fns := [("pair_get", pairGetSig),
        ("given", { typeParams := [{ name := "T", bounds := [{ trait := "Flag", bindings := [("Out", .bool)] }] },
                      { name := "F", bounds := [{ trait := "Give", args := [.bool] }] }]
                    params := [("x", .val, O)], ret := .owned O })]
      bodies := [("pair_get", pairGetBody), ("given", .ret (.move (loc "x")) [])]
      body := .var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "given", types := [pair, pair]
                                    evidence := [flagEv pair, .impl "give_pair" [] [] []] }
            [.val (.const (.bool true))] [] [] [])
          (.ret (.copy (loc "r")) [])) }
  [ { given .bool with name := "a projection at another parameter's associated type a bound fixes" },
    { given (.int 8 false false) with
        name := "a projection at another parameter's associated type of another type", expect := "core.check.call" } ]

/-- `fn own<U: Flag<Out = Snap<U>>>() -> bool { true }`: a bound that fixes
an associated type to the receiver's snapshot type, a logical type. -/
def ownSig (out : KTm := .var "U") : Sig :=
  { typeParams := [{ name := "U", bounds := [{ trait := "Flag", bindings := [("Out", .logical (.ty out) .plain)] }] }]
    params := [], ret := .owned .bool }

/-- `let r = own::<T>(); r`. -/
def ownCall (T : Ty) (ev : Ev) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .fn "own", types := [T], evidence := [ev] } [] [] [] [])
      (.ret (.copy (loc "r")) []))

/-- Bindings that name the receiver's snapshot type (`core.ty.assoc`,
`core.check.trait`): `trait Strict: Flag<Out = Snap<Self>>`. Substituting
the supertrait's `Self` also replaces its logical variables: by the
implementation's type's snapshot type at an implementation, and by the
bound's parameter's at a bound. -/
def snapBindingCases : List TraitCase :=
  let strictSnap := strictTrait [{ trait := "Flag", bindings := [("Out", .logical (.ty (.var "Self")) .plain)] }]
  let boolFlag (out : KTm := boolTy) : Impl :=
    { name := "flag_bool", ty := .bool, trait := "Flag", witness := star, assocTys := [("Out", .logical (.ty out) .plain)]
      members := [("get", "bool_get")] }
  let strictBool := strictImpl [] .bool (supers := [.impl "flag_bool" [] [] []])
  -- `Flag` as the supertrait that the bound `Strict` brings
  let brought : Ev := .bound (.param "T") 0 [0]
  let boolGetSig : Sig := { params := [("x", .shr, .bool)], ret := .owned .bool }
  let strictT : Sig :=
    { typeParams := [{ name := "T", bounds := ["Strict"] }], params := [], ret := .owned .bool }
  let base : TraitCase :=
    { name := "", traits := [strictSnap], impls := [boolFlag, strictBool]
      fns := [("bool_get", boolGetSig), ("own", ownSig)]
      bodies := [("bool_get", retBool true), ("own", retBool true)]
      sig := callerSig, body := retBool true, expect := "ok" }
  [ { base with name := "an implementation whose supertrait's bound fixes the receiver's snapshot type" },
    { base with name := "an implementation whose supertrait's bound fixes another type than the receiver's snapshot type"
                impls := [boolFlag (c "Nat"), strictBool], expect := "core.check.evidence" },
    { base with name := "a bound whose supertrait fixes the receiver's snapshot type, met at a type parameter"
                sig := strictT, body := ownCall (.param "T") brought },
    { base with name := "a bound whose supertrait fixes the receiver's snapshot type, unmet at another type"
                fns := [("bool_get", boolGetSig), ("own", ownSig (c "Nat"))]
                sig := strictT, body := ownCall (.param "T") brought, expect := "core.check.evidence" } ]

/-- `trait Rank: Flag { logic fn rank(x: ModelOf<<Self as Flag>::Out>) ->
Nat; }`, whose interface takes the supertrait's associated type as its own
`Of` (`core.check.trait`). -/
def rankTrait : TraitDecl :=
  { name := "Rank", supers := ["Flag"], assocs := ["Of"]
    interface := .lam (.sort 1) (.lam (.sort 1) (.pi (.bound 0) (c "Nat"))) }

def rankImpl (of : Ty := .bool) (domain : KTm := boolTy) : Impl :=
  { name := "rank_pair", ty := pair, trait := "Rank", witness := .lam domain (.nat 0), assocTys := [("Of", of)]
    supers := [flagEv pair] }

/-- A supertrait's associated type in an interface: `fn ranked<T: Rank<Of =
<T as Flag>::Out>>() -> bool gives(pf: @(T::rank === T::rank))`. The type of
`T`'s dictionary for `Rank` names a variable of the bound `Flag`, which
`Rank` brings and which has its slot after it (`Kernel.scopeContext`). -/
def superAssocCases : List TraitCase :=
  let rank : KTy :=
    .ty (eq (.pi (v (modelName (assocName "T" "Flag" "Out"))) (c "Nat")) (v "T::Rank") (v "T::Rank"))
  let ranked : Sig :=
    { typeParams := [{ name := "T", bounds := [{ trait := "Rank", bindings := [("Of", outOf (.param "T"))] }] }]
      params := [], ret := .owned .bool, gives := [("pf", rank)] }
  let call : S :=
    .var "r" .bool
      (.assign (loc "r") (.call { callee := .fn "ranked", types := [pair], evidence := [.impl "rank_pair" [] [] []] } [] [] ["pf"] [])
        (.ret (.copy (loc "r")) []))
  let proof : KTm := refl (.pi (v (modelName (assocName "T" "Flag" "Out"))) (c "Nat")) (v "T::Rank")
  let base : TraitCase :=
    { name := "", traits := [rankTrait], impls := [flagImpl, rankImpl]
      fns := [("pair_get", pairGetSig), ("ranked", ranked)]
      bodies := [("pair_get", pairGetBody), ("ranked", .ret (.const (.bool true)) [.term proof])]
      sig := callerSig, body := call, expect := "ok" }
  [ { base with name := "an interface over a supertrait's associated type, through a bound" },
    { base with name := "an interface over a supertrait's associated type, where the implementation has another type"
                impls := [flagImpl, rankImpl (.int 8 false false) (c "Nat")], expect := "core.check.evidence" } ]

/-- `trait Above: Rank<Of = <Self as Flag>::Out>`: a trait's bound on
`Self` fixes a type to one that `Self` has by a trait further up
(`core.check.trait`). At an implementation that type is found by the
implementation's own evidence. -/
def superProjectionCases : List TraitCase :=
  let above : TraitDecl :=
    { name := "Above", interface := .lam (.sort 1) boolTy
      supers := [{ trait := "Rank", bindings := [("Of", outOf (.param "Self"))] }] }
  let aboveImpl : Impl :=
    { name := "above_pair", ty := pair, trait := "Above", witness := star, supers := [.impl "rank_pair" [] [] []] }
  let base : TraitCase :=
    { name := "", traits := [rankTrait, above], impls := [flagImpl, rankImpl, aboveImpl]
      sig := callerSig, body := retBool true, expect := "ok" }
  [ { base with name := "an implementation whose supertrait's bound names a type from further up" },
    { base with name := "an implementation whose supertrait's bound names a type from further up, unmet"
                impls := [flagImpl, rankImpl (.int 8 false false) (c "Nat"), aboveImpl]
                expect := "core.check.evidence" } ]

/-- `trait Step { type Item; type Image; }`, where `Image` stands for the
snapshot type of `Item`. -/
def stepTrait : TraitDecl :=
  { name := "Step", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy))
    assocs := ["Item", "Image"] }

/-- `Step<Image = image>`, and with `Item = bool` where `known`. -/
def stepBound (image : KTm) (known : Bool := false) : Bound :=
  { trait := "Step"
    bindings := (if known then [("Item", .bool)] else []) ++ [("Image", .logical (.ty image) .plain)] }

/-- A binding that names the snapshot type of an associated type of an
implementation's parameter: `impl<I: Step<Image = Snap<I::Item>>> Step for
(I, bool) { type Item = I::Item; type Image = Snap<I::Item>; }`. Where `I`
is a type whose `Item` a bound fixes, that snapshot type is the fixed
type's (`core.check.trait`). -/
def assocSnapCases : List TraitCase :=
  let ofItem : KTm := .var "I::Step::Item"
  let lift (T : Ty) : Ty := .tuple [T, .bool]
  let given : Ev := .bound (.param "I") 0 []
  let lifted (T : Ty) (ev : Ev) : Ev := .impl "step_lift" [T] [] [ev]
  let liftImpl : Impl :=
    { name := "step_lift", typeParams := [{ name := "I", bounds := [stepBound ofItem] }], ty := lift (.param "I")
      trait := "Step", witness := star
      assocTys := [("Item", .assoc "Step" "Item" [.param "I"] [] [given]), ("Image", .logical (.ty ofItem) .plain)] }
  let own (image : KTm) : Sig :=
    { typeParams := [{ name := "J", bounds := [stepBound image true] }], params := [], ret := .owned .bool }
  let I : Ty := .param "I"
  let base : TraitCase :=
    { name := "", traits := [stepTrait], impls := [liftImpl], fns := [("own", own boolTy)]
      bodies := [("own", retBool true)], sig := { typeParams := [{ name := "I", bounds := [stepBound boolTy true] }], params := [], ret := .owned .bool }
      body := ownCall (lift I) (lifted I given), expect := "ok" }
  [ { base with name := "an associated type's snapshot type, at a parameter whose bound fixes the associated type" },
    { base with name := "an associated type's snapshot type, through two implementations"
                body := ownCall (lift (lift I)) (lifted (lift I) (lifted I given)) },
    { base with name := "an associated type's snapshot type, where the bound wants another"
                fns := [("own", own (c "Nat"))], expect := "core.check.evidence" } ]

/-- Bindings that name the other logical variables of an implementation's
parameter: `impl<T, I: Flag<Out = image>> Strict for (I, T)`, where `image`
is over the model type or the layout of `T`. Where the implementation is
used, each is that of the type `T` stands for (`core.check.trait`), as for a
`Ref<T>`, whose snapshot type holds `T`'s model type. -/
def paramVarCases : List TraitCase :=
  let at_ (T : Ty) : Ty := .tuple [.bool, T]
  let strictPair (image : KTm) : Impl :=
    { name := "strict_tuple", typeParams := [{ name := "T" }, { name := "I", bounds := [{ trait := "Flag", bindings := [("Out", .logical (.ty image) .plain)] }] }]
      ty := .tuple [.param "I", .param "T"], trait := "Strict", witness := star }
  let boolFlag (out : KTm) : Impl :=
    { name := "flag_bool", ty := .bool, trait := "Flag", witness := star, assocTys := [("Out", .logical (.ty out) .plain)]
      members := [("get", "bool_get")] }
  let own : Sig :=
    { typeParams := [{ name := "U", bounds := ["Strict"] }], params := [], ret := .owned .bool }
  let max := 2 ^ 63 - 1
  -- the layout of a pointer of `2 ^ n` bytes
  let pointer (n : Nat) : KTm := apps (c "Layout.pointer") [.nat max, .nat n]
  -- a type that names a layout
  let size (l : KTm) : KTm := .pi (eq (layoutType max) l l) (c "Nat")
  let base (T : Ty) (image out : KTm) : TraitCase :=
    { name := "", traits := [strictTrait []], impls := [boolFlag out, strictPair image]
      fns := [("bool_get", { params := [("x", .shr, .bool)], ret := .owned .bool }), ("own", own)]
      bodies := [("bool_get", retBool true), ("own", retBool true)]
      sig := callerSig, body := ownCall (at_ T) (.impl "strict_tuple" [T, .bool] [] [.impl "flag_bool" [] [] []]), expect := "ok" }
  let model : KTm := .var (modelName "T")
  let layout : KTm := size (.var (layoutName "T"))
  -- a type that names an exact type, and the one of a pointer to the
  -- built-in type of number `n`
  let over (e : KTm) : KTm := .pi (apps (c "Eq" [2]) [c "ExactType", e, e]) (c "Nat")
  let pointerTo (n : Nat) : KTm :=
    let name (n : Nat) := KTm.app (c "ExactType.Name") (.nat n)
    .app (.lam (.sort 1) (apps (c "ExactType.Apply") [name ExactHead.ptr.number, name n])) unitTy
  let exact : KTm := over (.app (.var (exactName "T")) unitTy)
  [ { base (.int 8 false false) model (c "Nat") with name := "a parameter's model type, in the bound of another of an implementation" },
    { base (.int 8 false false) model boolTy with
        name := "a parameter's model type, in the bound of another of an implementation, where it is another type"
        expect := "core.check.evidence" },
    { base (.ptr .bool) layout (size (pointer 3)) with
        name := "a parameter's layout, in the bound of another of an implementation" },
    { base (.ptr .bool) layout (size (pointer 2)) with
        name := "a parameter's layout, in the bound of another of an implementation, where it is another layout"
        expect := "core.check.evidence" },
    { base (.ptr .bool) exact (over (pointerTo 3)) with
        name := "a parameter's exact type, in the bound of another of an implementation" },
    { base (.ptr .bool) exact (over (pointerTo 4)) with
        name := "a parameter's exact type, in the bound of another of an implementation, where it is another type"
        expect := "core.check.evidence" } ]

/-- `trait Weigh { logic fn weight() -> Nat; }`, whose dictionary is that
number, 3 for `u8`. -/
def weighTrait : TraitDecl :=
  { name := "Weigh", interface := .lam (.sort 1) (c "Nat") }

/-- An associated type that names the dictionary of an implementation's
parameter: `impl<T: Weigh> Flag for (bool, T) { type Out = Sized<T>; }`,
where `Sized<T>` is a type over `T::weight()`. Where the implementation is
used, the dictionary is the one that the evidence for its bound gives
(`core.check.evidence`): an implementation's witness, or the variable of a
bound in scope. A struct's snapshot type names its parameters' dictionaries
like this. -/
def dictBindingCases : List TraitCase :=
  let sized (w : KTm) : KTy := .ty (.pi (eq (c "Nat") w w) (c "Nat"))
  let weighU8 : Impl := { name := "weigh_u8", ty := u8, trait := "Weigh", witness := .nat 3 }
  -- `(bool, T)` weighs one more than `T`
  let weighPair : Impl :=
    { name := "weigh_pair", typeParams := [{ name := "T", bounds := ["Weigh"] }], ty := .tuple [.bool, .param "T"]
      trait := "Weigh", witness := .app (c "Nat.succ") (.var "T::Weigh") }
  let flagPair : Impl :=
    { name := "flag_pair", typeParams := [{ name := "T", bounds := ["Weigh"] }], ty := .tuple [.bool, .param "T"]
      trait := "Flag", witness := star, assocTys := [("Out", .logical (sized (.var "T::Weigh")) .plain)]
      members := [("get", "pair_flag_get")] }
  let getSig : Sig :=
    { typeParams := [{ name := "T", bounds := ["Weigh"] }], params := [("x", .shr, .tuple [.bool, .param "T"])]
      ret := .owned .bool }
  let own (w : KTm) (scope : List TyParam := []) : Sig :=
    { typeParams := scope ++ [{ name := "U", bounds := [{ trait := "Flag", bindings := [("Out", .logical (sized w) .plain)] }] }]
      params := [], ret := .owned .bool }
  let at_ (T : Ty) (ev : Ev) : S := ownCall (.tuple [.bool, T]) (.impl "flag_pair" [T] [] [ev])
  let base (T : Ty) (ev : Ev) (w : KTm) : TraitCase :=
    { name := "", traits := [weighTrait], impls := [weighU8, weighPair, flagPair]
      fns := [("pair_flag_get", getSig), ("own", own w)]
      bodies := [("pair_flag_get", retBool true), ("own", retBool true)]
      sig := callerSig, body := at_ T ev, expect := "ok" }
  let byU8 : Ev := .impl "weigh_u8" [] [] []
  let ofV : Ev := .bound (.param "V") 0 []
  let V : List TyParam := [{ name := "V", bounds := ["Weigh"] }]
  [ { base u8 byU8 (.nat 3) with name := "a parameter's dictionary, in an implementation's associated type" },
    { base u8 byU8 (.nat 2) with
        name := "a parameter's dictionary, in an implementation's associated type, where it is another dictionary"
        expect := "core.check.evidence" },
    { base (.tuple [.bool, u8]) (.impl "weigh_pair" [u8] [] [byU8]) (.app (c "Nat.succ") (.nat 3)) with
        name := "a parameter's dictionary, in an implementation's associated type, through two implementations" },
    { base (.param "V") ofV (.nat 3) with
        name := "a parameter's dictionary, in an implementation's associated type, at a type parameter"
        fns := [("pair_flag_get", getSig), ("own", own (.var "V::Weigh") V)]
        sig := { typeParams := V, params := [], ret := .owned .bool }
        body := .var "r" .bool
          (.assign (loc "r") (.call { callee := .fn "own", types := [.param "V", .tuple [.bool, .param "V"]]
                                      evidence := [ofV, .impl "flag_pair" [.param "V"] [] [ofV]] } [] [] [] [])
            (.ret (.copy (loc "r")) [])) },
    { base (.param "V") ofV (.nat 3) with
        name := "a parameter's dictionary, in an implementation's associated type, at a type parameter whose dictionary is not known"
        sig := { typeParams := V, params := [], ret := .owned .bool }
        expect := "core.check.evidence" } ]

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
      (.assign (loc "r") (.call { callee := .member "Dflt" [pair] "get", evidence := [.impl "dflt_pair" [] [] []] }
          [.shr (loc "p")] [] [] [])
        (.ret (.copy (loc "r")) []))
  let base : TraitCase :=
    { name := "", traits := [dfltTrait], impls := [flagImpl, { name := "dflt_pair", ty := pair, trait := "Dflt", witness := star }]
      fns := [("pair_get", pairGetSig), ("dflt_get", dfltGetSig)]
      bodies := [("pair_get", pairGetBody), ("dflt_get", retBool true)]
      sig := concreteSig, body := call, expect := "ok" }
  [ { base with name := "a member called where the implementation uses the default" },
    { base with name := "a default body that does not take Self first"
                fns := [("pair_get", pairGetSig), ("dflt_get", dfltGetSig [])], expect := "core.check.trait" },
    { base with name := "a default body that asks Discard of Self, at a type with it"
                fns := [("pair_get", pairGetSig), ("dflt_get", dfltGetSig [{ name := "Self", bounds := ["Dflt"] }])] },
    { base with name := "a default body for something that is not a member"
                traits := [{ dfltTrait [("get", "dflt_get"), ("other", "dflt_get")] with }], expect := "core.check.trait" },
    { base with name := "an implementation that names no function for a member with no default"
                traits := [dfltTrait []], expect := "core.check.trait" } ]

/-- `trait Pick<R> { fn pick(x: &Self) -> bool; }`, implemented for
`Pair` at `u8` and at `u16`: a trait with an argument, bounded at one. -/
def pickTrait : TraitDecl :=
  { name := "Pick", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["R"]
    members := [("pick", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }

def pickName : Ty → String
  | .int w signed size => s!"pick_{if signed then "i" else "u"}{if size then "size" else toString w}"
  | .tuple _ => "pick_tuple"
  | .named n _ _ _ => s!"pick_{n}"
  | _ => "pick"

def pickImpl (R : Ty) : Impl :=
  { name := pickName R, ty := pair, trait := "Pick", witness := star, args := [R],
    members := [("pick", "pair_get")] }

/-- The evidence for `T: Pick<R>` here: the first bound at a type
parameter, else `Pair`'s implementation at `R` (`core.check.evidence`). -/
def pickEv (T R : Ty) : Ev :=
  match T with
  | .param _ => .bound T 0 []
  | _ => .impl (pickName R) [] [] []

def pickOf (T R : Ty) (x : String) : S :=
  .var "r" .bool
    (.assign (loc "r") (.call { callee := .member "Pick" [T, R] "pick", evidence := [pickEv T R] }
        [.shr (loc x)] [] [] [])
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

/-- The snapshot type of `Wrap<T>`, as a definition written by hand reads
it. -/
def wrapSnaps : TypeDecls :=
  { snaps := [{ name := "Wrap", isStruct := true, params := [("T", .ty (.sort 1))]
                variants := [("mk", .ofList [("v", .scalar (.var "T"))])] }] }

/-- `Wrap<T>`'s own model, `T::model`, read by `wrap_model`, a definition
over `T`'s eight logical variables and a snapshot that reads its field `v`
by `T::model_of` (`types.logical.model.replace`). -/
def wrapModelDef : ProofKernel.Definition :=
  let L := typeVarContext (2 ^ 63 - 1) "T"
  let (names, types) := telescope wrapSnaps L
  let shape := Shape.named "Wrap" (.ofList [.var "T"])
  let value := lower wrapSnaps L names [] (.lam (.shapeTy shape) (.app (.var (modelFnName "T")) (.field (.bound 0) "v")))
  let type := lower wrapSnaps L names [] (.pi (.shapeTy shape) (.var (modelName "T")))
  match value, type with
  | .ok v, .ok t => { name := "wrap_model", type := closePi types t, value := closeLam types v }
  | _, _ => { name := "wrap_model", type := .sort 0, value := .sort 0 }

/-- `wrap_model` written with bound variables only, as elaboration writes a
definition: the snapshot's field type names `T` by the index it has at the
snapshot binder, one binder outside the body that reads the field. -/
def wrapModelBoundDef : ProofKernel.Definition :=
  let shape := Shape.named "Wrap" (.ofList [.bound 7])
  let exact (bind : KTm → KTm → KTm) (body : KTm) : KTm :=
    (exactNames "T").foldr (fun _ b => bind exactVarType b) body
  let value := lower wrapSnaps [] [] []
    (.lam (.sort 1) (.lam (.sort 1) (.lam (.pi (.bound 1) (.bound 1)) (.lam (.app (c "Layout") (.nat (2 ^ 63 - 1)))
      (exact .lam (.lam (.shapeTy shape) (.app (.bound 6) (.field (.bound 0) "v"))))))))
  let type := lower wrapSnaps [] [] []
    (.pi (.sort 1) (.pi (.sort 1) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.app (c "Layout") (.nat (2 ^ 63 - 1)))
      (exact .pi (.pi (.shapeTy shape) (.bound 7)))))))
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

/-- `fn seen<T>(x: &T) -> (bool; pf: @(x.model === x.model))` called at a
`Wrap<u8>` with its own model, then a proof made beside what it gave. What it
gave names `wrap_model` at all eight of `u8`'s logical variables: with one
left out it has no type, and nothing beside it checks. -/
def ownModelGiven : TraitCase :=
  let m := KTm.app (.var (modelFnName "T")) (v "x")
  let zero := eq (c "Nat") (.nat 0) (.nat 0)
  { name := "a struct's own model in what a generic call gives"
    structs := [ownWrap], definitions := [wrapModelDef]
    fns := [("pair_get", pairGetSig),
      ("seen", { typeParams := [{ name := "T" }], params := [("x", .shr, .param "T")], ret := .owned .bool
                 gives := [("pf", .ty (eq (.var (modelName "T")) m m))] })]
    bodies := [("pair_get", pairGetBody), ("seen", .ret (.const (.bool true)) [.term (refl (.var (modelName "T")) m)])]
    sig := { params := [("p", .shr, wrapOf u8)], ret := .owned .bool, gives := [("pf", .ty zero)] }
    body := .var "r" .bool
      (.assign (loc "r") (.call { callee := .fn "seen", types := [wrapOf u8] } [.shr (loc "p")] [] ["h"] [])
        (.ret (.copy (loc "r")) [.term (refl (c "Nat") (.nat 0))]))
    expect := "ok" }

def modelInductive (name : String) (fields : List KTerm) : ProofKernel.Inductive :=
  { name, params := 0, type := .sort 1
    ctors := [{ name := name ++ ".mk"
                type := fields.foldr (fun A B => .pi A (RuntimeModel.shift 1 B)) (.constant name []) }] }

/-- `fn seen<T>(x: &T) -> (bool; pf: @(x.model === x.model))` called at `p:
&arg` by a function that gives `value === value : M` from what it gave: the
model of `p` is `value`. -/
def seenAt (arg : Ty) (structs : List StructDecl) (M value : KTm) (name : String) : TraitCase :=
  { ownModelGiven with
      name := name, structs := structs
      sig := { params := [("p", .shr, arg)], ret := .owned .bool, gives := [("pf", .ty (eq M value value))] }
      body := .var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "seen", types := [arg] } [.shr (loc "p")] [] ["h"] [])
          (.ret (.copy (loc "r")) [.term (v "h")])) }

/-- `struct Keeps { n: Nat, same: @(n = n), w: Wrap<u8> }`, around a struct
with its own model: its model's constructor at that model
(`types.logical.model.structural`), its proof field left out. And `struct
Far { k: Keeps, d: bool }` around that one. -/
def heldOwnCases : List TraitCase :=
  let n := v "n"
  let keeps : StructDecl :=
    { name := "Keeps", plain := true, proofs := ["same"], model := some (c "KeepsM")
      fields := [("n", .logical (.ty (c "Nat")) .plain), ("same", .logical (.ty (eq (c "Nat") n n)) .plain), ("w", wrapOf u8)] }
  let far : StructDecl :=
    { name := "Far", plain := true, model := some (c "FarM")
      fields := [("k", .named "Keeps" [] [] []), ("d", .bool)] }
  let inductives := [modelInductive "KeepsM" [.constant "Nat" [], .constant "Nat" []],
    modelInductive "FarM" [.constant "KeepsM" [], .constant "Bool" []]]
  let kept (x : KTm) := apps (c "KeepsM.mk") [.field x "n", .model (.field (.field x "w") "v") (c "Nat")]
  let at_ (n : String) (value : KTm) (name : String) :=
    { seenAt (.named n [] [] []) [ownWrap, keeps, far] (c (n ++ "M")) value name with inductives }
  [at_ "Keeps" (kept (v "p")) "the model of a struct whose field has its own model",
   at_ "Far" (apps (c "FarM.mk") [kept (.field (v "p") "k"), .field (v "p") "d"])
    "the model of a struct around one whose field has its own model"]

/-- The snapshot type of `struct Flip { a: A, b: A }`, as a definition
written by hand reads it. -/
def flipSnaps (A : KTm) : TypeDecls :=
  { snaps := [{ name := "Flip", isStruct := true
                variants := [("mk", .ofList [("a", .scalar A), ("b", .scalar A)])] }] }

/-- `struct Flip { a: Nat, b: Nat }`, whose own model has its fields the
other way around: the pairs `(Flip, bool)` and `((Flip, bool), bool)`, a
struct around such a pair, and one around a value of an associated type that
is `Flip`. Each reads that model, not the fields of `Flip` in their order
(`types.logical.model.structural`, `types.logical.model.replace`). -/
def flipCases : List TraitCase :=
  let shape := Shape.named "Flip" .nil
  let D := flipSnaps (c "Nat")
  let swap := KTm.lam (.shapeTy shape) (apps (c "PairM.mk") [.field (.bound 0) "b", .field (.bound 0) "a"])
  let flipModel : ProofKernel.Definition :=
    match lower D [] [] [] swap, lower D [] [] [] (.pi (.shapeTy shape) (c "PairM")) with
    | .ok v, .ok t => { name := "flip_model", type := t, value := v }
    | _, _ => { name := "flip_model", type := .sort 0, value := .sort 0 }
  let flip : StructDecl :=
    { name := "Flip", plain := true, own := some { ty := c "PairM", fn := "flip_model" }
      fields := [("a", .logical (.ty (c "Nat")) .plain), ("b", .logical (.ty (c "Nat")) .plain)] }
  let flipTy : Ty := .named "Flip" [] [] []
  let two : Ty := .tuple [flipTy, .bool]
  let holds : StructDecl :=
    { name := "Holds2", plain := true, model := some (c "Holds2M"), fields := [("p", two), ("d", .bool)] }
  let through : StructDecl :=
    { name := "Through", plain := true, model := some (c "ThroughM")
      fields := [("w", .assoc "Flag" "Out" [pair] [] [flagEv pair]), ("d", .bool)] }
  let pairOf (A B : KTm) := positional "()" [.scalar A, .scalar B]
  let twoM := KTm.shapeTy (pairOf (c "PairM") boolTy)
  let twoK := (lower {} [] [] [] twoM).toOption.getD (.sort 0)
  let inductives := [modelInductive "PairM" [.constant "Nat" [], .constant "Nat" []],
    modelInductive "Holds2M" [twoK, .constant "Bool" []],
    modelInductive "ThroughM" [.constant "PairM" [], .constant "Bool" []]]
  let swapped (x : KTm) := apps (c "PairM.mk") [.field x "b", .field x "a"]
  let inOrder (x : KTm) := apps (c "PairM.mk") [.field x "a", .field x "b"]
  let ofTwo (read : KTm → KTm) (x : KTm) :=
    KTm.record (pairOf (c "PairM") boolTy) (.ofList [read (.field x "0"), .field x "1"])
  let p := v "p"
  let both (T : Ty) (M : KTm) (value : (KTm → KTm) → KTm) (name : String) : List TraitCase :=
    let seen := seenAt T [flip, holds, through] M
    [{ seen (value swapped) name with
        inductives, definitions := [flipModel], impls := [flagImpl flipTy] },
     { seen (value inOrder) (name ++ ", not its fields in order") with
        inductives, definitions := [flipModel], impls := [flagImpl flipTy], expect := "core.check.join" }]
  both two twoM (ofTwo · p) "the model of a pair of a value with its own model" ++
  both (.tuple [two, .bool]) (.shapeTy (pairOf twoM boolTy))
    (fun read => .record (pairOf twoM boolTy) (.ofList [ofTwo read (.field p "0"), .field p "1"]))
    "the model of a pair of such a pair" ++
  both (.named "Holds2" [] [] []) (c "Holds2M")
    (fun read => apps (c "Holds2M.mk") [ofTwo read (.field p "p"), .field p "d"])
    "the model of a struct around such a pair" ++
  both (.named "Through" [] [] []) (c "ThroughM")
    (fun read => apps (c "ThroughM.mk") [read (.field p "w"), .field p "d"])
    "the model of a struct around an associated type with its own model"

/-- `trait Size { logic fn size(m: ModelOf<Self>) -> Nat; }`, implemented for
`Wrap<T>` through `T: Size` by a witness that names `T::model`, and `struct
Uses<T: Size> { t: T, is: @(size(t) = size(t)) }`: at `Wrap<u8>` the witness
in its proof field is the implementation's at every logical variable of
`u8` (`core.check.trait`). -/
def genericWitnessInField : TraitCase :=
  let size : TraitDecl := { name := "Size", interface := .lam (.sort 1) (.pi (.bound 0) (c "Nat")) }
  let bound : List TyParam := [{ name := "T", bounds := ["Size"] }]
  let dict := KTm.var (dictName "T" "Size")
  let of (x : String) := KTm.app dict (.app (.var (modelFnName "T")) (v x))
  let uses : StructDecl :=
    { name := "Uses", typeParams := bound, plain := true, proofs := ["is"]
      fields := [("t", .param "T"), ("is", .logical (.ty (eq (c "Nat") (of "t") (of "t"))) .plain)] }
  -- the snapshot type's parameters are what `is` names: `T`, its model
  -- type, its model function and its dictionary
  let wrap := KTm.shapeTy (.named "Wrap" (.ofList [intTy 8 false]))
  let shape := Shape.named "Uses" (.ofList [wrap, c "Nat",
    .lam wrap (.model (.field (.bound 0) "v") (c "Nat")), .lam (c "Nat") (.bound 0)])
  { seenAt (.named "Uses" [wrapOf u8] [] [.impl "size_wrap" [u8] [] [.impl "size_u8" [] [] []]]) [ownWrap, uses] (.shapeTy shape) (v "p")
      "a generic implementation's witness in a field's type" with
    traits := [size]
    impls := [flagImpl, { name := "size_u8", ty := u8, trait := "Size", witness := .lam (c "Nat") (.bound 0) },
      { name := "size_wrap", typeParams := bound, ty := wrapOf (.param "T"), trait := "Size"
        witness := .lam (.var (modelName "T")) (.app dict (.bound 0)) }] }

/-- `struct Wrap<T: Size> { v: T }`, whose own model is `size(v)`, a `Nat`:
its definition also takes the dictionary of `T: Size`, and at `Wrap<u8>` gets
the one of `u8`'s implementation. Without `bounds`, the definition has one
parameter too many (`types.logical.model.replace`). -/
def boundedOwnModel (bounds : List String) (expect name : String) : TraitCase :=
  let size : TraitDecl := { name := "Size", interface := .lam (.sort 1) (.pi (.bound 0) (c "Nat")) }
  let shape := Shape.named "Wrap" (.ofList [.bound 8])
  let exact (bind : KTm → KTm → KTm) (body : KTm) : KTm :=
    (exactNames "T").foldr (fun _ b => bind exactVarType b) body
  let telescope (bind : KTm → KTm → KTm) (body : KTm) :=
    bind (.sort 1) (bind (.sort 1) (bind (.pi (.bound 1) (.bound 1))
      (bind (.app (c "Layout") (.nat (2 ^ 63 - 1)))
        (exact bind (bind (.pi (.bound 6) (c "Nat")) (bind (.shapeTy shape) body))))))
  let value := telescope .lam (.app (.bound 1) (.app (.bound 7) (.field (.bound 0) "v")))
  let defn : ProofKernel.Definition :=
    match lower wrapSnaps [] [] [] value, lower wrapSnaps [] [] [] (telescope .pi (c "Nat")) with
    | .ok v, .ok t => { name := "wrap_size", type := t, value := v }
    | _, _ => { name := "wrap_size", type := .sort 0, value := .sort 0 }
  let decl : StructDecl :=
    { wrapDecl with
      typeParams := [{ name := "T", bounds := ["Size"] }]
      own := some { ty := c "Nat", fn := "wrap_size", bounds } }
  { seenAt (.named "Wrap" [u8] [] [.impl "size_u8" [] [] []]) [decl] (c "Nat")
      (.model (.field (v "p") "v") (c "Nat")) name with
    traits := [size], definitions := [defn], expect
    impls := [flagImpl, { name := "size_u8", ty := u8, trait := "Size", witness := .lam (c "Nat") (.bound 0) }] }

/-- `struct Cap<T> { captured: ModelOf<T> }`: a logical field of its type
parameter's model type (`types.logical.model`). -/
def capDecl : StructDecl :=
  { name := "Cap", typeParams := [{ name := "T" }],
    fields := [("captured", .logical (.ty (.var (modelName "T"))) .plain)], plain := true }

/-- `fn main(c: Cap<u8>) -> (bool; pf: @(c.captured === c.captured : A))`
proved by reflexivity at `A`: the field is the model of `u8`, a `Nat`,
not its snapshot type. -/
def capCase (A : KTm) (expect : String) (name : String) : TraitCase :=
  let cap := KTm.field (v "c") "captured"
  { name, structs := [capDecl], expect, body := .ret (.const (.bool true)) [.term (refl A cap)],
    sig := { params := [("c", .val, .named "Cap" [u8] [] [])], ret := .owned .bool
             gives := [("pf", .ty (eq A cap cap))] } }

/-- `fn main(p: (u8, bool)) -> (bool; pf: @((model p).0 === (model p).0 : A))`
proved by reflexivity at `A`: a field of a tuple's model, whose type is the
snapshot type of its components' models, is the first component's model, a
`Nat`. -/
def tupleModelField (A : KTm) (expect : String) (name : String) : TraitCase :=
  let M : KTm := .shapeTy (positional "()" [.scalar (c "Nat"), .scalar boolTy])
  let fld := KTm.field (.model (v "p") M) "0"
  { name, expect, body := .ret (.const (.bool true)) [.term (refl A fld)],
    sig := { params := [("p", .val, .tuple [u8, .bool])], ret := .owned .bool
             gives := [("pf", .ty (eq A fld fld))] } }

/-- Chained projections must recover the shape of the inner model. -/
def nestedTupleModelField : TraitCase :=
  let inner := positional "()" [.scalar boolTy, .scalar (c "Nat")]
  let M := KTm.shapeTy (positional "()" [.scalar boolTy, .scalar (.shapeTy inner)])
  let fld := KTm.field (.field (.model (v "p") M) "1") "1"
  { name := "a nested tuple model projects through both records", expect := "ok"
    body := .ret (.const (.bool true)) [.term (refl (c "Nat") fld)]
    sig := { params := [("p", .val, .tuple [.bool, .tuple [.bool, u8]])], ret := .owned .bool
             gives := [("pf", .ty (eq (c "Nat") fld fld))] } }

/-- `struct Agree { a: bool, b: bool, same: @(a = b) }`, whose model
`AgreeM` leaves the proof field out (`types.logical.model.structural`). -/
def agreeDecl : StructDecl :=
  { name := "Agree", fields := [("a", .bool), ("b", .bool),
      ("same", .logical (.ty (eq boolTy (v "a") (v "b"))) .plain)], proofs := ["same"], plain := true }

/-- `struct Holds { inner: Agree, d: bool }`, a plain struct around one
with a proof field. -/
def holdsDecl : StructDecl :=
  { name := "Holds", fields := [("inner", .named "Agree" [] [] []), ("d", .bool)], plain := true }

/-- `struct Cell2<; k: Nat> { v: bool, at: @(k = k) }` and `struct Tagged
{ n: Nat, w: Cell2<; n> }`, whose second field's snapshot names the first
(`types.struct.dependent`). -/
def cell2Decl : StructDecl :=
  { name := "Cell2", indices := [("k", .ty (c "Nat"))], plain := true, proofs := ["at"]
    fields := [("v", .bool), ("at", .logical (.ty (eq (c "Nat") (.var "k") (.var "k"))) .plain)] }
def taggedDecl : StructDecl :=
  { name := "Tagged", plain := true
    fields := [("n", .logical (.ty (c "Nat")) .plain), ("w", .named "Cell2" [] [.var "n"] [])] }
def cell2Model : ProofKernel.Inductive := modelInductive "Cell2M" [.constant "Bool" []]
def taggedModel : ProofKernel.Inductive := modelInductive "TaggedM" [.constant "Nat" [], .constant "Cell2M" []]

def agreeModel : ProofKernel.Inductive := modelInductive "AgreeM" [.constant "Bool" [], .constant "Bool" []]
def holdsModel : ProofKernel.Inductive := modelInductive "HoldsM" [.constant "AgreeM" [], .constant "Bool" []]

/-- `fn main(x: T) -> (bool; pf: @(model x === rhs : M))` proved by
reflexivity: the model of a struct with a proof field is its model's
constructor applied to the models of its other fields. -/
def proofFieldModel (T : Ty) (M rhs : KTm) (expect name : String) : TraitCase :=
  let m := KTm.model (v "x") M
  { name, structs := [agreeDecl, holdsDecl, cell2Decl, taggedDecl]
    inductives := [agreeModel, holdsModel, cell2Model, taggedModel], expect
    body := .ret (.const (.bool true)) [.term (refl M m)]
    sig := { params := [("x", .val, T)], ret := .owned .bool
             gives := [("pf", .ty (eq M m rhs))] } }

def agreeTy : Ty := .named "Agree" [] [] []
def holdsTy : Ty := .named "Holds" [] [] []

def proofFieldModelCases : List TraitCase := [
  proofFieldModel agreeTy (c "AgreeM") (apps (c "AgreeM.mk") [.field (v "x") "a", .field (v "x") "b"])
    "ok" "a struct's model leaves its proof field out",
  proofFieldModel agreeTy (c "AgreeM") (apps (c "AgreeM.mk") [.field (v "x") "b", .field (v "x") "a"])
    "core.check.join" "a struct's model keeps its other fields in order",
  proofFieldModel holdsTy (c "HoldsM")
    (apps (c "HoldsM.mk") [apps (c "AgreeM.mk") [.field (.field (v "x") "inner") "a", .field (.field (v "x") "inner") "b"],
      .field (v "x") "d"])
    "ok" "a field with a proof field of its own has that field's model",
  proofFieldModel (.named "Tagged" [] [] []) (c "TaggedM") (.model (v "x") (c "TaggedM"))
    "ok" "a field whose snapshot names a field before it has a model"]

/-- Models that reach a proof field through an enum, a list or a tuple
(`types.logical.model.structural`), where a struct also names a field
before it: `enum Maybe<T> { None, Some(T) }` and `struct Indexed { n: Nat,
one: Maybe<Cell2<; n>>, all: [Cell2<; n>; 2] }`. -/
def nestedProofModelCases : List TraitCase :=
  let maybe : EnumDecl :=
    { name := "Maybe", typeParams := [{ name := "T" }], plain := true
      variants := [("None", []), ("Some", [.param "T"])] }
  let maybeModel (name held : String) : ProofKernel.Inductive :=
    { name, params := 0, type := .sort 1
      ctors := [{ name := name ++ ".None", type := .constant name [] },
                { name := name ++ ".Some", type := .pi (.constant held []) (.constant name []) }] }
  let cell : Ty := .named "Cell2" [] [v "n"] []
  let indexed : StructDecl :=
    { name := "Indexed", plain := true
      fields := [("n", .logical (.ty (c "Nat")) .plain), ("one", .named "Maybe" [cell] [] []), ("all", .array cell (.lit 2))] }
  let indexedModel := modelInductive "IndexedM"
    [.constant "Nat" [], .constant "MaybeCellM" [], .app (.constant "List" [1]) (.constant "Cell2M" [])]
  let case (T : Ty) (M rhs : KTm) (expect name : String) : TraitCase :=
    { proofFieldModel T M rhs expect name with
      structs := [agreeDecl, cell2Decl, indexed], enums := [maybe]
      inductives := [agreeModel, cell2Model, maybeModel "MaybeAgreeM" "AgreeM", maybeModel "MaybeCellM" "Cell2M", indexedModel] }
  -- the model of `Maybe<Agree>`, with the payload's two fields in this order
  let agree : Shape := .named "Agree" .nil
  let shape : Shape := .named "Maybe" (.ofList [.shapeTy agree])
  let byCases (first second : String) : KTm :=
    .cases shape (v "x") (.lam (.shapeTy shape) (c "MaybeAgreeM")) 1 (.ofList [c "MaybeAgreeM.None",
      .lam (.shapeTy agree) (.app (c "MaybeAgreeM.Some")
        (apps (c "AgreeM.mk") [.field (.bound 0) first, .field (.bound 0) second]))])
  let maybeAgree : Ty := .named "Maybe" [agreeTy] [] []
  let whole (T : Ty) (M : KTm) := case T M (.model (v "x") M) "ok"
  let pair : KTm := .shapeTy (positional "()" [.scalar (c "MaybeAgreeM"), .scalar (c "Bool")])
  [case maybeAgree (c "MaybeAgreeM") (byCases "a" "b") "ok" "an enum's model leaves out a payload's proof field",
   case maybeAgree (c "MaybeAgreeM") (byCases "b" "a") "core.check.join" "an enum's model keeps a payload's other fields in order",
   whole (.named "Indexed" [] [] []) (c "IndexedM") "an enum and a list whose snapshots name a field before them have models",
   whole (.tuple [maybeAgree, .bool]) pair "a tuple that holds an enum with a proof field has a model"]

/-- `struct Paired { t: (u8, bool) }`, whose model `PairedM` holds the
tuple's model, the positional record of its components' models. -/
def pairedDecl : StructDecl :=
  { name := "Paired", fields := [("t", .tuple [u8, .bool])], plain := true }
def pairedTupleM : KTm := .shapeTy (positional "()" [.scalar (c "Nat"), .scalar (c "Bool")])

/-- `struct Wrap<T> { v: T }` with its structural model `WrapM`, which takes
its argument's model type alone, as its field uses no more
(`Kernel.modelOfTy`): `WrapM M` holds an `M`. -/
def wrapModelDecl : StructDecl := { wrapDecl with model := some (.app (c "WrapM") (.var (modelName "T"))) }
def wrapModelInductive : ProofKernel.Inductive :=
  { name := "WrapM", params := 1, type := .pi (.sort 1) (.sort 1)
    ctors := [{ name := "WrapM.mk"
                type := .pi (.sort 1) (.pi (.bound 0) (.app (.constant "WrapM" []) (.bound 1))) }] }

/-- `struct Wrap<T> { s: Snap<T>, v: T }`, whose model `SeenM S M` holds an
`S`, its argument's snapshot type, and an `M`, its model type. -/
def seenModelDecl : StructDecl :=
  { wrapDecl with
    fields := [("s", .logical (.ty (.var "T")) (.snap (.param "T"))), ("v", .param "T")]
    model := some (apps (c "SeenM") [.var "T", .var (modelName "T")]) }
def seenModelInductive : ProofKernel.Inductive :=
  { name := "SeenM", params := 2, type := .pi (.sort 1) (.pi (.sort 1) (.sort 1))
    ctors := [{ name := "SeenM.mk"
                type := .pi (.sort 1) (.pi (.sort 1) (.pi (.bound 1) (.pi (.bound 1)
                  (.app (.app (.constant "SeenM" []) (.bound 3)) (.bound 2))))) }] }

/-- The model of `Wrap<u8>` is `WrapM` at `u8`'s model `Nat`, the logical
type `Wrap<Nat>`. That of a struct with a snapshot of its argument is at
`u8`'s snapshot type too. -/
def genericModelCases : List TraitCase :=
  let case (decl : StructDecl) (M : KTm) (expect name : String) : TraitCase :=
    let m := KTm.model (v "x") M
    { name, structs := [decl], inductives := [wrapModelInductive, seenModelInductive], expect
      body := .ret (.const (.bool true)) [.term (refl M m)]
      sig := { params := [("x", .val, wrapOf u8)], ret := .owned .bool
               gives := [("pf", .ty (eq M m m))] } }
  -- an implementation's witness at `Wrap<u8>` has that model type
  let pick (decl : StructDecl) (w : KTm) (expect name : String) : TraitCase :=
    { pickOwn w expect name (decl := decl) with inductives := [wrapModelInductive, seenModelInductive] }
  -- a pointer has no model, so `Wrap<Ptr<u8>>`'s takes its snapshot type
  let pointers : TraitCase :=
    let M := apps (c "WrapM") [c "Ptr"]
    let m := KTm.model (v "x") M
    { name := "a generic struct's model takes a pointer argument's snapshot type as its model"
      structs := [wrapModelDecl], inductives := [wrapModelInductive], expect := "ok"
      body := .ret (.const (.bool true)) [.term (refl M m)]
      sig := { params := [("x", .val, wrapOf (.ptr u8))], ret := .owned .bool
               gives := [("pf", .ty (eq M m m))] } }
  -- `core.check.snapshot.ptr`: pointers to two types are of one type in the
  -- logic, and still two types of runtime value
  let two (target : Ty) (expect name : String) : TraitCase :=
    { name, structs := [wrapModelDecl], inductives := [wrapModelInductive], expect
      body := .ret (.copy (.loc "y")) [.term (.lam (eq (c "Ptr") (v "x") (v "y")) (.bound 0))]
      sig := { params := [("x", .val, .ptr (wrapOf u8)), ("y", .val, .ptr .bool)]
               ret := .owned (.ptr target)
               gives := [("pf", .ty (.pi (eq (c "Ptr") (v "x") (v "y"))
                 (eq (c "Ptr") (v "x") (v "y"))))] } }
  [case wrapModelDecl (apps (c "WrapM") [c "Nat"]) "ok"
     "a generic struct's model takes its argument's model",
   case seenModelDecl (apps (c "SeenM") [intTy 8 false, c "Nat"]) "ok"
     "the model of a struct with a snapshot of its argument takes the snapshot type too",
   pointers,
   two .bool "ok" "a proposition compares pointers to two types",
   two (wrapOf u8) "core.check.return" "a pointer is not one to another type",
   pick wrapModelDecl (apps (c "WrapM.mk") [c "Nat", .nat 0]) "ok"
     "a witness at a generic struct is a value of its model at the argument's model",
   pick wrapModelDecl (apps (c "WrapM.mk") [intTy 8 false, intConst 0 8 false]) "core.check.trait"
     "a witness at a generic struct is not a value of its model at the argument's snapshot type",
   pick seenModelDecl (apps (c "SeenM.mk") [intTy 8 false, c "Nat", intConst 0 8 false, .nat 0]) "ok"
     "a witness at a struct with a snapshot is a value of its model at the argument's snapshot type and model",
   pick seenModelDecl (apps (c "SeenM.mk") [c "Nat", c "Nat", .nat 0, .nat 0]) "core.check.trait"
     "a witness at a struct with a snapshot is not a value of its model at the argument's model alone"]

/-- The model of a struct (or an enum's payload) with a tuple field: the
tuple's model is the product of its components' models
(`Kernel.modelOfTy`). -/
def tupleFieldModelCases : List TraitCase :=
  let M := c "PairedM"
  let tuple := RuntimeModel.productType [.constant "Nat" [], .constant "Bool" []]
    (RuntimeModel.marker { name := "()" }).1
  let ind := modelInductive "PairedM" [tuple]
  let case (rhs : KTm) (expect name : String) : TraitCase :=
    let m := KTm.model (v "x") M
    { name, structs := [pairedDecl], inductives := [ind], expect
      body := .ret (.const (.bool true)) [.term (refl M m)]
      sig := { params := [("x", .val, .named "Paired" [] [] [])], ret := .owned .bool
               gives := [("pf", .ty (eq M m rhs))] } }
  [case (.model (v "x") M) "ok" "a struct with a tuple field has a model",
   case (.app (c "PairedM.mk") (.model (.field (v "x") "t") pairedTupleM))
     "ok" "a tuple field's model is the model of the tuple"]

/-- `struct Kept { s: Snap<u8> }`, whose model `KeptM` holds a snapshot: a
value whose model type is its own type is its own model. -/
def keptModelCases : List TraitCase :=
  let kept : StructDecl :=
    { name := "Kept", fields := [("s", .logical (.ty (intTy 8 false)) .plain)], plain := true, model := some (c "KeptM") }
  let snap : KTerm := .app (.app (.constant "PSigma" [1, 0]) (.constant "Nat" [])) (.constant (fitsName 8 false) [])
  let M := c "KeptM"
  let s := KTm.field (v "x") "s"
  let case (part : KTm) (expect name : String) : TraitCase :=
    let m := KTm.model (v "x") M
    { name, structs := [kept], inductives := [{ modelInductive "KeptM" [snap] with after := some (fitsName 8 false) }], expect
      body := .ret (.const (.bool true)) [.term (refl M m)]
      sig := { params := [("x", .val, .named "Kept" [] [] [])], ret := .owned .bool
               gives := [("pf", .ty (eq M m (.app (c "KeptM.mk") part)))] } }
  [case s "ok" "a snapshot a struct keeps is its own model",
   case (.model s (c "Nat")) "core.check.join" "a snapshot a struct keeps is not modelled by its integer"]

/-- `struct Held<T> { at: Ptr<T>, value: Snap<T> }` and
`struct Tree { v: u8, left: Held<Tree>, right: Held<Tree> }`, a struct that
reaches itself through a pointer and through a snapshot. -/
def heldDecl : StructDecl :=
  { name := "Held", typeParams := [{ name := "T" }]
    fields := [("at", .ptr (.param "T")), ("value", .logical (.ty (v "T")) .plain)] }
def treeTy : Ty := .named "Tree" [] [] []
def treeDecl : StructDecl :=
  { name := "Tree", fields := [("v", u8), ("left", .named "Held" [treeTy] [] []), ("right", .named "Held" [treeTy] [] [])] }

/-- `struct Grow<T> { v: u8, item: T, left: Held<Grow<(T, T)>>, right: .. }`, which
reaches itself twice at larger arguments and never at the same ones. -/
def growDecl : StructDecl :=
  let grown : Ty := .named "Held" [.named "Grow" [.tuple [.param "T", .param "T"]] [] []] [] []
  { name := "Grow", typeParams := [{ name := "T" }], fields := [("v", u8), ("item", .param "T"), ("left", grown), ("right", grown)] }

/-- `struct Nest<T> { v: u8, inner: T }`, inside itself only as an
argument. -/
def nestDecl : StructDecl :=
  { name := "Nest", typeParams := [{ name := "T" }], fields := [("v", u8), ("inner", .param "T")] }

/-- A function that reads a value of `T`, and with `fact` one that also
proves something about it. -/
def recursiveCase (structs : List StructDecl) (T : Ty) (fact : Bool) (expect name : String) : TraitCase :=
  let field := KTm.field (v "x") "v"
  { name, structs, expect
    body := .ret (.const (.bool true)) (if fact then [.term (refl (intTy 8 false) field)] else [])
    sig := { params := [("x", .shr, T)], ret := .owned .bool
             gives := if fact then [("pf", .ty (eq (intTy 8 false) field field))] else [] } }

/-- A struct that holds itself has a snapshot type where an inductive type
may stand (`types.snapshot.recursive`): `Held` stores a value of its
parameter and an address. At larger arguments it may not, so no proof speaks
of a value of `Grow`, which is still passed around. -/
def recursiveCases : List TraitCase :=
  let tree := recursiveCase [heldDecl, treeDecl] treeTy
  [tree false "ok" "a value of a struct that holds itself through a pointer",
   tree true "ok" "a fact about a value of a struct that holds itself",
   recursiveCase [heldDecl, growDecl] (.named "Grow" [u8] [] []) true "core.check.join"
     "a fact about a value of a struct that holds itself at larger arguments",
   recursiveCase [nestDecl] (.named "Nest" [.named "Nest" [u8] [] []] [] []) true "ok" "a fact about a struct whose argument is the same struct"]

/-- Facts about values of types that contain themselves
(`core.check.snapshot.inductive`): each `(A, l, r)` of `facts` is `l = r` at
type `A`, proved by reflexivity of `l`.

`struct Chain { v: u8, next: Maybe<Held<Chain>> }` is a list, and
`enum Bush { Leaf(u8), Fork(Held<Bush>, Held<Bush>) }` a tree. The structs and
enums named `Bad..` have no snapshot type. -/
def selfFactCases : List TraitCase :=
  let held (T : Ty) : Ty := .named "Held" [T] [] []
  let maybeDecl : EnumDecl :=
    { name := "Maybe", typeParams := [{ name := "T" }], variants := [("None", []), ("Some", [.param "T"])] }
  let maybe (T : Ty) : Ty := .named "Maybe" [T] [] []
  let one (n : String) : Ty := .named n [] [] []
  let chainDecl : StructDecl := { name := "Chain", fields := [("v", u8), ("next", maybe (held (one "Chain")))] }
  let bushDecl : EnumDecl :=
    { name := "Bush", variants := [("Leaf", [u8]), ("Fork", [held (one "Bush"), held (one "Bush")])] }
  let shapeOf (n : String) (args : List KTm := []) : Shape := .named n (.ofList args)
  let byte (n : Nat) : KTm := intConst n 8 false
  let U8 := intTy 8 false
  let chain := shapeOf "Chain"
  let heldOf (A : KTm) := shapeOf "Held" [A]
  let maybeChain := shapeOf "Maybe" [.shapeTy (heldOf (.shapeTy chain))]
  let link (v next : KTm) : KTm := .record chain (.ofList [v, next])
  let last : KTm := .variant maybeChain "None" .nil
  let x := v "x"
  let vine := shapeOf "Vine"
  let bush := shapeOf "Bush"
  let leaf (n : Nat) : KTm := .variant bush "Leaf" (.ofList [byte n])
  let H := KTm.shapeTy (heldOf (.shapeTy bush))
  -- the byte of a leaf, and `fork` for a fork
  let read (t : KTm) (fork : Nat) : KTm :=
    .cases bush t (.lam (.shapeTy bush) U8) 1
      (.ofList [.lam U8 (.bound 0), .lam H (.lam H (byte fork))])
  let forkOf (h : KTm) : KTm := .variant bush "Fork" (.ofList [h, h])
  let case (T : Ty) (facts : List (KTm × KTm × KTm)) (expect name : String)
      (structs : List StructDecl := []) (enums : List EnumDecl := []) (more : List (String × Mode × Ty) := []) : TraitCase :=
    { name, structs := heldDecl :: chainDecl :: structs, enums := maybeDecl :: bushDecl :: enums, expect
      body := .ret (.const (.bool true)) (facts.map fun (A, l, _) => .term (refl A l))
      sig := { params := ("x", .shr, T) :: more, ret := .owned .bool
               gives := facts.mapIdx fun i (A, l, r) => (s!"p{i}", .ty (eq A l r)) } }
  let same (T : Ty) (name : String) (structs : List StructDecl := []) (enums : List EnumDecl := []) : TraitCase :=
    case T [(U8, .field x "v", .field x "v")] "core.check.join" name structs enums
  let nat := c "Nat"
  -- a function over `T` and `U`, two type parameters that take types of any
  -- level, which gives `p` by `proof`. `T` has the level 0, `U` the level 2.
  let upper (p proof : KTm) (expect name : String) (enums : List EnumDecl := []) : TraitCase :=
    { case .bool [] expect name (enums := enums) with
      body := .ret (.const (.bool true)) [.term proof]
      sig := { typeParams := [{ name := "T", anyLevel := true }, { name := "U", anyLevel := true }]
               params := [("a", .shr, .param "T"), ("b", .shr, .param "T"), ("d", .shr, .param "U"), ("e", .shr, .param "U")]
               ret := .owned .bool, gives := [("p", .ty p)] } }
  -- `t === r` in `A`, a type of `Sort u`, by computing `t`
  let computes (u : ProofKernel.Univ) (A t r : KTm) : String → String → (enums : List EnumDecl := []) → TraitCase :=
    fun expect name enums => upper (apps (.const "Eq" [u]) [A, t, r]) (apps (.const "Eq.refl" [u]) [A, t]) expect name enums
  -- `match leaf { Leaf(_) => l, Fork(..) => f }` into `A`, said to be of `Sort u`
  let onLeaf (u : ProofKernel.Univ) (A l f : KTm) : KTm :=
    .cases bush (leaf 7) (.lam (.shapeTy bush) A) u (.ofList [.lam U8 l, .lam H (.lam H f)])
  let pick (u : ProofKernel.Univ) (is : String) : String → String → TraitCase :=
    (computes (.param 0) (v "T") (onLeaf u (v "T") (v "a") (v "b")) (v is) · ·)
  -- `enum Reed<T> { Tip(T), More(Snap<Reed<T>>) }`, whose snapshot type has
  -- the level of `T` and contains itself
  let reed := shapeOf "Reed" [v "T"]
  let reedDecl : EnumDecl :=
    { name := "Reed", typeParams := [{ name := "T", anyLevel := true }]
      variants := [("Tip", [.param "T"]), ("More", [.logical (.ty (.shapeTy reed)) .plain])] }
  let onTip (u : ProofKernel.Univ) : KTm :=
    .cases reed (.variant reed "Tip" (.ofList [v "a"])) (.lam (.shapeTy reed) (v "U")) u
      (.ofList [.lam (v "T") (v "d"), .lam (.shapeTy reed) (v "e")])
  let maybeByte := shapeOf "Maybe" [U8]
  let onNone (u : ProofKernel.Univ) (A n s : KTm) : KTm :=
    .cases maybeByte (.variant maybeByte "None" .nil) (.lam (.shapeTy maybeByte) A) u (.ofList [n, .lam U8 s])
  let trueAt (u : ProofKernel.Univ) : KTm := onLeaf u (c "True") (c "True.intro") (c "True.intro")
  let unitAt (u : ProofKernel.Univ) : KTm := .const "PUnit.unit" [u]
  let records (T : Ty) (expect name : String) (structs : List (String × List (String × Ty))) : TraitCase :=
    { case T [(U8, .field x "v", .field x "v")] expect name
        ({ name := "Note", fields := [("seen", .logical (.ty (c "Big")) .plain)] } ::
          structs.map fun (n, fields) => { name := n, fields })
        [{ name := "Carry", variants := [("No", []), ("Yes", [one "Note"])] },
         { name := "Wide", typeParams := [{ name := "T", anyLevel := true }], variants := [("None", []), ("Some", [.param "T"])] }] with
      inductives := [{ name := "Big", params := 0, type := .sort 2
                       ctors := [{ name := "Big.mk", type := .pi (.sort 1) (.constant "Big" []) }] }] }
  [case (one "Chain") [(U8, .field (link (byte 3) last) "v", byte 3), (.shapeTy maybeChain, .field (link (byte 3) last) "next", last),
       (.shapeTy maybeChain, .field (link (byte 3) (.field x "next")) "next", .field x "next")]
     "ok" "the fields of a value of a list",
   case (one "Chain") [(U8, .field (link (byte 3) last) "v", byte 4)] "core.check.join" "a wrong field of a value of a list",
   case (one "Chain") [(.shapeTy chain, .setField x "v" (byte 3), link (byte 3) (.field x "next"))]
     "ok" "a list with one field changed",
   -- an inductive type that contains itself has no eta rule
   case (one "Chain") [(.shapeTy chain, x, link (.field x "v") (.field x "next"))]
     "core.check.join" "a list is not its fields by computation alone",
   case (.named "Nest" [u8] [] []) [(.shapeTy (shapeOf "Nest" [U8]), x, .record (shapeOf "Nest" [U8]) (.ofList [.field x "v", .field x "inner"]))]
     "ok" "a struct that does not contain itself is its fields" [nestDecl],
   case (one "Bush") [(U8, read (leaf 7) 0, byte 7)] "ok" "a match on a leaf of a tree",
   case (one "Bush") [(U8, read (forkOf (v "h")) 9, byte 9)] "ok" "a match on a fork of a tree"
     (more := [("h", .shr, held (one "Bush"))]),
   case (one "Bush") [(U8, read (leaf 7) 0, byte 0)] "core.check.join" "a match on a leaf of a tree is not the fork's",
   case (one "Bush") [(U8, read (.field (v "h") "value") 9, read (.field (v "h") "value") 9)] "ok"
     "a match on a part of a tree" (more := [("h", .shr, held (one "Bush"))]),
   -- a tuple holds its components, so a type may contain itself through one
   case (one "Vine") [(U8, .field x "v", .field x "v"), (.shapeTy vine, .setField x "v" (byte 3), .setField x "v" (byte 3))]
     "ok" "a fact about a struct that contains itself inside a tuple"
     [{ name := "Vine", fields := [("v", u8), ("next", maybe (.tuple [.bool, held (one "Vine")]))] }],
   -- only the snapshot of a type that contains itself is its model
   { case (one "Modeled") [(c "ModeledM", .model x (c "ModeledM"), .model x (c "ModeledM"))] "core.check.join"
       "a list with a structural model"
       [{ name := "Modeled", model := some (c "ModeledM"), fields := [("v", u8), ("next", maybe (held (one "Modeled")))] }] with
     inductives := [{ name := "ModeledM", params := 0, type := .sort 1
                      ctors := [{ name := "ModeledM.mk", type := .pi (.constant "Nat" []) (.constant "ModeledM" []) }] }] },
   same (one "BadArray") "a fact about a struct with an array of itself"
     [{ name := "BadArray", fields := [("v", u8), ("parts", .array (held (one "BadArray")) (.lit 2))] }],
   same (one "BadProof") "a fact about a struct with a proof about its own parts"
     [{ name := "BadProof", proofs := ["h"]
        fields := [("v", u8), ("next", maybe (held (one "BadProof"))),
          ("h", .logical (.ty (eq (.shapeTy (shapeOf "Maybe" [.shapeTy (heldOf (.shapeTy (shapeOf "BadProof")))])) (v "next") (v "next"))) .plain)] }],
   same (one "BadFn") "a fact about a struct with a function that takes it"
     [{ name := "BadFn", fields := [("v", u8), ("f", .logical (.ty (.pi (.shapeTy (shapeOf "BadFn")) nat)) .plain)] }],
   -- a match into a type parameter that takes types of any level
   pick (.param 0) "a" "ok" "a match on a tree that gives a type of any level",
   pick (.param 0) "b" "core.check.join" "a match on a tree that gives a type of any level is not another value of it",
   pick 1 "a" "core.check.join" "a match on a tree at a lower level than the type it gives",
   pick 0 "a" "core.check.join" "a match on a tree into a proposition that gives a type of any level",
   computes (.param 0) (v "T") (onLeaf (.param 2) (v "T") (v "a") (v "b")) (v "a")
     "core.check.join" "a match on a tree at the level of another type parameter" [],
   computes (.param 9) (.const "PUnit" [.param 9]) (onLeaf (.param 9) (.const "PUnit" [.param 9]) (unitAt (.param 9)) (unitAt (.param 9)))
     (unitAt (.param 9)) "core.check.join" "a match on a tree at a level parameter that is not there" [],
   computes 2 (.sort 1) (onLeaf 2 (.sort 1) U8 nat) U8 "ok" "a match on a tree that gives a type" [],
   upper (c "True") (trueAt 1) "core.check.join" "a match on a tree into a proposition at the level of a type",
   computes (.param 2) (v "U") (onTip (.param 2)) (v "d") "ok"
     "a match on a type with a level of its own that contains itself" [reedDecl],
   computes (.param 2) (v "U") (onTip (.param 0)) (v "d") "core.check.join"
     "a match on a type with a level of its own, at that level" [reedDecl],
   computes (.param 0) (v "T") (onNone (.param 0) (v "T") (v "a") (v "b")) (v "a") "ok"
     "a match on an option that gives a type of any level" [],
   computes 2 (.sort 1) (onNone 2 (.sort 1) U8 nat) U8 "ok" "a match on an option that gives a type" [],
   -- `Big` is one level above ordinary types, and so is all that holds one
   records (one "Env") "ok" "a fact about a struct that holds another with a record"
     [("Env", [("v", u8), ("note", one "Note")])],
   records (one "Far") "ok" "a fact about a struct that holds a record two structs further in"
     [("Env", [("v", u8), ("note", one "Note")]), ("Far", [("v", u8), ("env", one "Env"), ("pair", .tuple [u8, one "Note"])])],
   records (one "Env") "ok" "a fact about a struct that holds enums with a record"
     [("Env", [("v", u8), ("some", .named "Wide" [one "Note"] [] []), ("own", one "Carry")])],
   -- the kernel admits no large type inside another type's parameter
   records (one "Log") "core.check.join" "a fact about a list with a record in each part"
     [("Log", [("v", u8), ("note", one "Note"), ("next", maybe (held (one "Log")))])]]

/-- Facts about values of types that contain each other (`types.group`),
whose snapshot types are declared together.

`enum Expr { Lit(u8), Block(Held<Statement>, Held<Expr>) }` and
`enum Statement { Empty, Eval(Held<Expr>), Then(u8, Held<Statement>) }` form a
group, and `struct Odd<T> { v: T, next: Maybe<Held<Even<T>>> }` and
`struct Even<U> { next: Maybe<Held<Odd<U>>> }` one with a parameter that `Even`
has for `Odd` alone. The types named `Bad..` have no snapshot type. -/
def groupFactCases : List TraitCase :=
  let held (T : Ty) : Ty := .named "Held" [T] [] []
  let maybeDecl : EnumDecl :=
    { name := "Maybe", typeParams := [{ name := "T" }], variants := [("None", []), ("Some", [.param "T"])] }
  let maybe (T : Ty) : Ty := .named "Maybe" [T] [] []
  let one (n : String) : Ty := .named n [] [] []
  let shapeOf (n : String) (args : List KTm := []) : Shape := .named n (.ofList args)
  let U8 := intTy 8 false
  let byte (n : Nat) : KTm := intConst n 8 false
  let x := v "x"
  let exprDecl : EnumDecl :=
    { name := "Expr", variants := [("Lit", [u8]), ("Block", [held (one "Statement"), held (one "Expr")])] }
  let statementDecl : EnumDecl :=
    { name := "Statement"
      variants := [("Empty", []), ("Eval", [held (one "Expr")]), ("Then", [u8, held (one "Statement")])] }
  let expr := shapeOf "Expr"
  let statement := shapeOf "Statement"
  let heldOf (s : Shape) := shapeOf "Held" [.shapeTy s]
  let E := KTm.shapeTy (heldOf expr)
  let S := KTm.shapeTy (heldOf statement)
  let ofExpr (t : KTm) : KTm := .cases expr t (.lam (.shapeTy expr) U8) 1
    (.ofList [.lam U8 (.bound 0), .lam S (.lam E (byte 1))])
  let ofStatement (t : KTm) : KTm := .cases statement t (.lam (.shapeTy statement) U8) 1
    (.ofList [byte 2, .lam E (byte 3), .lam U8 (.lam S (.bound 1))])
  let oddDecl (n even : String) (T : Ty) : StructDecl :=
    { name := n, typeParams := [{ name := "T" }]
      fields := [("v", .param "T"), ("next", maybe (held (.named even [T] [] [])))] }
  let evenDecl (n odd : String) : StructDecl :=
    { name := n, typeParams := [{ name := "U" }], fields := [("next", maybe (held (.named odd [.param "U"] [] [])))] }
  let case (T : Ty) (facts : List (KTm × KTm × KTm)) (expect name : String)
      (structs : List StructDecl := []) (enums : List EnumDecl := []) (more : List (String × Mode × Ty) := []) : TraitCase :=
    { name, structs := heldDecl :: structs, enums := maybeDecl :: enums, expect
      body := .ret (.const (.bool true)) (facts.map fun (A, l, _) => .term (refl A l))
      sig := { params := ("x", .shr, T) :: more, ret := .owned .bool
               gives := facts.mapIdx fun i (A, l, r) => (s!"p{i}", .ty (eq A l r)) } }
  let syntaxCase (T : Ty) (facts : List (KTm × KTm × KTm)) (expect name : String) : TraitCase :=
    -- declared in the other order than the group's
    case T facts expect name (enums := [statementDecl, exprDecl])
      (more := [("e", .shr, held (one "Expr")), ("s", .shr, held (one "Statement"))])
  let bad (T : String) (name : String) (structs : List StructDecl) : TraitCase :=
    case (one T) [(U8, .field x "v", .field x "v")] "core.check.join" name structs
  let row (n : String) (fields : List (String × Ty)) : StructDecl := { name := n, fields := ("v", u8) :: fields }
  let lit (n : Nat) : KTm := .variant expr "Lit" (.ofList [byte n])
  let block : KTm := .variant expr "Block" (.ofList [v "s", v "e"])
  let thenOf (n : Nat) : KTm := .variant statement "Then" (.ofList [byte n, v "s"])
  let left := shapeOf "Left"
  let even := shapeOf "Even" [U8]
  let maybeOdd := shapeOf "Maybe" [.shapeTy (heldOf (shapeOf "Odd" [U8]))]
  let maybeEven := shapeOf "Maybe" [.shapeTy (heldOf even)]
  -- two logical types of a group, the second of which needs a snapshot type:
  -- that one goes before both, which stay side by side
  let together := ["FirstM", "SecondM"]
  let logical (n : String) (ctors : List ProofKernel.Ctor) : ProofKernel.Inductive :=
    { name := n, params := 0, type := .sort 1, group := together, ctors := ctors, after := some (fitsName 8 false) }
  let ctor (n : String) (fields : List KTerm) (T : String) : ProofKernel.Ctor :=
    { name := n, type := fields.foldr .pi (.constant T []) }
  let leaf : KTm := .app (c "FirstM.leaf") (.nat 3)
  let logicalPair : TraitCase :=
    { (case (one "Left") [(c "FirstM", leaf, leaf)] "ok" "a logical group that needs a snapshot type"
        [row "Left" []]) with
      inductives :=
        [logical "FirstM" [ctor "FirstM.leaf" [.constant "Nat" []] "FirstM", ctor "FirstM.node" [.constant "SecondM" []] "FirstM"],
         logical "SecondM" [ctor "SecondM.mk" [.constant "Left.snap" [], .constant "FirstM" []] "SecondM"]] }
  [logicalPair,
   syntaxCase (one "Expr") [(U8, ofExpr (lit 7), byte 7), (U8, ofExpr block, byte 1), (U8, ofExpr x, ofExpr x)]
     "ok" "a match on the first type of a group",
   syntaxCase (one "Statement")
     [(U8, ofStatement (.variant statement "Empty" .nil), byte 2), (U8, ofStatement (.variant statement "Eval" (.ofList [v "e"])), byte 3),
      (U8, ofStatement (thenOf 9), byte 9), (U8, ofStatement x, ofStatement x)]
     "ok" "a match on the second type of a group",
   syntaxCase (one "Expr") [(U8, ofStatement (thenOf 9), byte 3)] "core.check.join" "a match on a group's second type takes its own arm",
   syntaxCase (one "Expr") [(U8, ofExpr (.field (v "e") "value"), ofExpr (.field (v "e") "value")),
       (U8, ofStatement (.field (v "s") "value"), ofStatement (.field (v "s") "value"))]
     "ok" "matches on parts of a type of a group",
   case (one "Left") [(U8, .field x "v", .field x "v"), (.shapeTy left, .setField x "v" (byte 3), .setField x "v" (byte 3)),
       (U8, .field (.setField x "v" (byte 3)) "v", byte 3)]
     "ok" "facts about structs that contain each other"
     [row "Left" [("right", maybe (held (one "Right")))], row "Right" [("left", maybe (held (one "Left")))]],
   -- a type of a group has no eta rule
   case (one "Left") [(.shapeTy left, x, .record left (.ofList [.field x "v", .field x "right"]))]
     "core.check.join" "a struct of a group is not its fields by computation alone"
     [row "Left" [("right", maybe (held (one "Right")))], row "Right" [("left", maybe (held (one "Left")))]],
   case (.named "Even" [u8] [] [])
     [(.shapeTy maybeOdd, .field (.record even (.ofList [.field x "next"])) "next", .field x "next"),
      (.shapeTy maybeEven, .field (.record (shapeOf "Odd" [U8]) (.ofList [byte 4, v "y"])) "next", v "y")]
     "ok" "facts about generic structs that contain each other"
     [oddDecl "Odd" "Even" (.param "T"), evenDecl "Even" "Odd"] (more := [("y", .shr, maybe (held (.named "Even" [u8] [] [])))]),
   case (.named "BadOdd" [u8] [] []) [(U8, .field x "v", .field x "v")] "core.check.join"
     "a fact about structs that contain each other at larger arguments"
     [oddDecl "BadOdd" "BadEven" (.tuple [.param "T", .param "T"]), evenDecl "BadEven" "BadOdd"],
   -- one type of the group without a snapshot type leaves the others without
   bad "BadOne" "a fact about a struct of a group whose other type has an array of the first"
     [row "BadOne" [("next", maybe (held (one "BadTwo")))], row "BadTwo" [("parts", .array (held (one "BadOne")) (.lit 2))]],
   bad "BadOne" "a fact about a struct of a group whose other type has a proof about the first"
     [row "BadOne" [("next", maybe (held (one "BadTwo")))],
      { row "BadTwo" [("back", held (one "BadOne")), ("h", .logical (.ty (eq (.shapeTy (heldOf (shapeOf "BadOne"))) (v "back") (v "back"))) .plain)] with
        proofs := ["h"] }],
   -- a type beside the group that holds one of its types
   case (one "Beside") [(.shapeTy left, .field (.record (shapeOf "Beside") (.ofList [byte 1, v "l"])) "part", v "l"),
       (.shapeTy (shapeOf "Beside"), x, .record (shapeOf "Beside") (.ofList [.field x "v", .field x "part"]))]
     "ok" "facts about a struct that holds one of a group"
     [row "Beside" [("part", one "Left")], row "Left" [("right", maybe (held (one "Right")))], row "Right" [("left", maybe (held (one "Left")))]]
     (more := [("l", .shr, one "Left")])]

/-- Core accepts a value of a struct that holds itself at larger arguments
and erasure does not (`Erase.tooLarge`), so it is no program of the corpus,
whose accepted programs all erase. -/
def growingValue : TraitCase :=
  recursiveCase [heldDecl, growDecl] (.named "Grow" [u8] [] []) false "ok"
    "a value of a struct that holds itself at larger arguments"

/-- `struct Flip { a: bool, b: bool }` whose own model is `Pair { x: b, y: a }`,
an inductive type with as many fields (`types.logical.model.replace`), or
its own snapshot with the fields swapped (`swapped`). -/
def flipCase (ps : List (String × Ty)) (facts : List (KTm × KTm)) (expect : String)
    (name : String) (own swapped : Bool := false) (structs : List StructDecl := [])
    (enums : List EnumDecl := []) : TraitCase :=
  let shape := Shape.named "Flip" .nil
  let D := flipSnaps boolTy
  let swap (mk : KTm → KTm → KTm) := mk (.field (.bound 0) "b") (.field (.bound 0) "a")
  let (M, value) := if swapped
    then (KTm.shapeTy shape, swap fun x y => .record shape (.ofList [x, y]))
    else (c "Pair", swap fun x y => apps (c "Pair.mk") [x, y])
  let bool := ProofKernel.Term.constant "Bool" []
  let pair : ProofKernel.Inductive :=
    { name := "Pair", params := 0, type := .sort 1
      ctors := [{ name := "Pair.mk", type := .pi bool (.pi bool (.constant "Pair" [])) }] }
  let model : ProofKernel.Definition :=
    match lower D [] [] [] (.lam (.shapeTy shape) value), lower D [] [] [] (.pi (.shapeTy shape) M) with
    | .ok value, .ok type => { name := "flip_model", type, value }
    | _, _ => { name := "flip_model", type := .sort 0, value := .sort 0 }
  let flip : StructDecl :=
    { name := "Flip", fields := [("a", .bool), ("b", .bool)], plain := true, model := some (c "Pair")
      own := if own then some { ty := M, fn := "flip_model" } else none }
  { name, structs := flip :: structs, enums, inductives := [pair], definitions := [model], expect
    sig := { params := ps.map fun (x, T) => (x, .val, T), ret := .owned .bool
             gives := facts.mapIdx fun i (A, t) => (s!"p{i}", .ty (eq A t t)) }
    body := .ret (.const (.bool true)) (facts.map fun (A, t) => .term (refl A t)) }

/-- The structural model of a value (`KTm.model`) is not its model when it
is modeled through a struct with its own model, wherever that struct is. -/
def ownModelCases : List TraitCase :=
  let flip : Ty := .named "Flip" [] [] []
  let bools := Shape.named "Flip" .nil
  let tup (Ms : List KTm) := KTm.shapeTy (positional "()" (Ms.map .scalar))
  let at_ (T : Ty) (M : KTm) (name : String) (swapped : Bool := false)
      (structs : List StructDecl := []) (enums : List EnumDecl := []) : List TraitCase :=
    let case (own : Bool) := flipCase [("p", T)] [(M, .model (v "p") M)] (own := own)
      (swapped := swapped) (structs := structs) (enums := enums)
    -- without the own model the same term is the value's model
    [case true "core.check.join" s!"the structural model of {name} with its own model",
     case false "ok" s!"the structural model of {name} without its own model"]
  let hold : StructDecl := { name := "Hold", fields := [("f", flip)], plain := true, model := some (c "HoldM") }
  let some_ : EnumDecl := { name := "Some1", variants := [("One", [flip])], plain := true, model := some (c "HoldM") }
  let holdM : ProofKernel.Inductive :=
    { name := "HoldM", params := 0, type := .sort 1
      ctors := [{ name := "HoldM.mk", type := .pi (.constant "Pair" []) (.constant "HoldM" []) }] }
  let withHold (t : TraitCase) : TraitCase := { t with inductives := t.inductives ++ [holdM] }
  at_ flip (c "Pair") "a struct" ++
  at_ (.tuple [flip, .bool]) (tup [c "Pair", boolTy]) "a tuple with a struct" ++
  at_ (.tuple [.tuple [.bool, flip], .bool]) (tup [tup [boolTy, c "Pair"], boolTy])
    "a tuple in a tuple with a struct" ++
  at_ (.tuple [flip, .bool]) (tup [.shapeTy bools, boolTy]) (swapped := true)
    "a tuple whose model type is its snapshot type, with a struct" ++
  at_ (.array flip (.lit 2)) (listTy 1 (c "Pair")) "an array of structs" ++
  (at_ (.named "Hold" [] [] []) (c "HoldM") "a struct that holds one" (structs := [hold])).map withHold ++
  (at_ (.named "Some1" [] [] []) (c "HoldM") "an enum with a struct" (enums := [some_])).map withHold

/-- `struct Note { seen: Big }`, where `Big` holds a type, one level above
ordinary types. So is all that holds a `Note`. -/
def noteDecl : StructDecl :=
  { name := "Note", plain := true, model := some (c "NoteM"), fields := [("seen", .logical (.ty (c "Big")) .plain)] }
def bigInductives : List ProofKernel.Inductive :=
  [{ name := "Big", params := 0, type := .sort 2
     ctors := [{ name := "Big.mk", type := .pi (.sort 1) (.constant "Big" []) }] },
   { modelInductive "NoteM" [.constant "Big" []] with type := .sort 2 }]

/-- The model of `enum Mixed { Swap(Flip), Seen(Note) }`, a case analysis on
its snapshot as `Flip` has its own model, is at the level of its type, that
of `Note` (`types.logical.model.structural`): a call to `seen` states a fact
about it. The other way round, `value` is not the model of `Swap`'s payload
with its fields in order. -/
def modelAtItsLevelCases : List TraitCase :=
  let base := flipCase [] [] "ok" "" (own := true)
  let mixed : EnumDecl :=
    { name := "Mixed", plain := true, model := some (c "MixedM")
      variants := [("Swap", [.named "Flip" [] [] []]), ("Seen", [.named "Note" [] [] []])] }
  let mixedM : ProofKernel.Inductive :=
    { name := "MixedM", params := 0, type := .sort 2
      ctors := [{ name := "MixedM.Swap", type := .pi (.constant "Pair" []) (.constant "MixedM" []) },
                { name := "MixedM.Seen", type := .pi (.constant "NoteM" []) (.constant "MixedM" []) }] }
  let at2 (A t : KTm) : KTm := apps (.const "Eq" [2]) [A, t, t]
  let shape := Shape.named "Mixed" .nil
  let flip := Shape.named "Flip" .nil
  let note := Shape.named "Note" .nil
  -- the model of `p`, by cases into a type said to be of `Sort u`
  let model (u : ProofKernel.Univ) (x y : String) : KTm :=
    .cases shape (v "p") (.lam (.shapeTy shape) (c "MixedM")) u (.ofList
      [.lam (.shapeTy flip) (.app (c "MixedM.Swap") (apps (c "Pair.mk") [.field (.bound 0) x, .field (.bound 0) y])),
       .lam (.shapeTy note) (.app (c "MixedM.Seen") (.app (c "NoteM.mk") (.field (.bound 0) "seen")))])
  let case (value : KTm) (expect name : String) : TraitCase :=
    let m := KTm.app (.var (modelFnName "T")) (v "x")
    let M := KTm.var (modelName "T")
    let level := ProofKernel.Univ.param 1
    { base with
        name, expect, structs := base.structs ++ [noteDecl], enums := [mixed]
        inductives := base.inductives ++ bigInductives ++ [mixedM]
        fns := [("pair_get", pairGetSig),
          ("seen", { typeParams := [{ name := "T", anyLevel := true }], params := [("x", .shr, .param "T")], ret := .owned .bool
                     gives := [("pf", .ty (apps (.const "Eq" [level]) [M, m, m]))] })]
        bodies := [("pair_get", pairGetBody),
          ("seen", .ret (.const (.bool true)) [.term (apps (.const "Eq.refl" [level]) [M, m])])]
        sig := { params := [("p", .shr, .named "Mixed" [] [] [])], ret := .owned .bool
                 gives := [("pf", .ty (at2 (c "MixedM") value))] }
        body := .var "r" .bool
          (.assign (loc "r") (.call { callee := .fn "seen", types := [.named "Mixed" [] [] []] } [.shr (loc "p")] [] ["h"] [])
            (.ret (.copy (loc "r")) [.term (v "h")])) }
  [case (model 2 "b" "a") "ok" "the model of an enum that holds a record and a struct with its own model",
   case (model 2 "a" "b") "core.check.join"
     "the model of an enum that holds a record and a struct with its own model, not its fields in order",
   case (model 1 "b" "a") "core.check.join"
     "the model of an enum that holds a record, at the level of ordinary types"]

/-- `fn main(e: &mut Entry) -> (bool; pf: @(final e === final e))`, for
`enum Entry { Empty, Full(Note, u8) }`: writes `byte` to the byte of a `Full`.
What `e` holds then is a case analysis on what it held, `Full(h.0, h.1)`, at
the level of the enum's snapshot type, that of `Note` (`core.check.call.part`),
and the proof names it so. An arm's equation is at that level too
(`core.check.case`). -/
def payloadAtItsLevelCases : List TraitCase :=
  let entry : EnumDecl :=
    { name := "Entry", plain := true, variants := [("Empty", []), ("Full", [.named "Note" [] [] [], u8])] }
  let place : Place KTm KTy := .field (.payload (loc "e") "Full") "1"
  let shape := Shape.named "Entry" .nil
  let A := KTm.shapeTy shape
  let N := KTm.shapeTy (.named "Note" .nil)
  let case (u : ProofKernel.Univ) (byte : Nat) (expect name : String) : TraitCase :=
    let same (t : KTm) := KTm.app (.app (.const "Eq.refl" [2]) A) t
    let written : KTm := .cases shape (.variant shape "Full" (.ofList [v "h.0", v "h.1"])) (.lam A (.shapeTy shape)) u
      (.ofList [.variant shape "Empty" .nil,
        .lam N (.lam (intTy 8 false) (.variant shape "Full" (.ofList [.bound 1, intConst 9 8 false])))])
    { name, expect, structs := [{ noteDecl with model := none }], enums := [entry], inductives := bigInductives.take 1
      sig := { params := [("e", .mut, .named "Entry" [] [] [])], ret := .owned .bool
               gives := [("pf", .ty (apps (.const "Eq" [2]) [A, v (finalName "e"), v (finalName "e")]))] }
      body := .casePlace true (loc "e") "h"
        [("Empty", .ret (.const (.bool false)) [.term (same (v "e"))]),
         ("Full", .var "o" u8 (.assign (loc "o") (.replace place (.const (.int byte 8 false false)))
           (.ret (.const (.bool true)) [.term (same written)])))] }
  [case 2 9 "ok" "a fact about an enum with a record, after a write to its payload",
   case 2 8 "core.check.join" "a fact about an enum with a record, after a write of another value to its payload",
   case 1 9 "core.check.join" "a fact about an enum with a record, after a write said to be at the level of ordinary types"]

def tupleModel (a : KTm) : KTm :=
  .record (positional "()" [.scalar (c "Nat"), .scalar boolTy]) (.ofList [a, c "Bool.true"])

def tupleSnapshot (a : KTm) : KTm :=
  .record (positional "()" [.scalar (intTy 8 false), .scalar boolTy]) (.ofList [a, c "Bool.true"])

/-- An implementation's head may name an associated type nowhere, also not in
a trait value type or in what a type of the logic says of itself. And two heads
are compared as types are, not as they are written. `Named` gives
each type a number, and `W<T; i>` holds a proof that `i` is `T`'s. With two
implementations that both turn out to be for `Any<|S: Flag| -> (Ptr<S>, bool)>`,
a `W` made by one is read by the other. -/
def projectedHeadCases : List TraitCase :=
  let nat := c "Nat"
  let named : TraitDecl := { name := "Named", interface := .lam (.sort 1) nat }
  let tr : TraitDecl := { name := "Tr", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Out"] }
  let trI : Impl := { name := "tr_u8", ty := u8, trait := "Tr", witness := star, assocTys := [("Out", .bool)] }
  let tag : StructDecl :=
    { name := "Says", typeParams := [{ name := "L", anyLevel := true, phantom := true }], fields := [("b", .bool)], plain := true }
  let q : TyParam := { name := "T", bounds := ["Named"] }
  let id := v "T::Named"
  let is (i : KTm) : KTy := .ty (apps (c "Eq" [1]) [nat, id, i])
  let w : StructDecl :=
    { name := "W", typeParams := [q], indices := [("i", .ty nat)]
      fields := [("b", .bool), ("h", .logical (is (v "i")) .plain)], proofs := ["h"], plain := true }
  let W (T : Ty) (e : Ev) (i : KTm) : Ty := .named "W" [T] [i] [e]
  let own : Ty := W (.param "T") (.bound (.param "T") 0 []) id
  let make : Sig := { typeParams := [q], ret := .owned own }
  let makeBody : S := .var "r" own <|
    .assign (loc "r") (.struct own [("b", .const (.bool true))] [("h", apps (c "Eq.refl" [1]) [nat, id])]) <|
    .ret (.move (loc "r")) []
  let read : Sig :=
    { typeParams := [q], generic := [("i", .ty nat)]
      params := [("p", .shr, W (.param "T") (.bound (.param "T") 0 []) (v "i"))]
      ret := .owned .bool, gives := [("pf", is (v "i"))] }
  let readBody : S := .ret (.const (.bool true)) [.term (.field (v "p") "h")]
  let out : Ty := .assoc "Tr" "Out" [u8] [] [.impl "tr_u8" [] [] []]
  let hides (T : Ty) : Ty := .any [([("Flag", [], [])], false)] [] (.tuple [.ptr (.param (anyBinder 0 0)), T])
  let asks (T : Ty) : Ty := .any [([("Into", [T], [])], false)] [] (.ptr (.param (anyBinder 0 0)))
  let of (L : Ty) : Ty := .named "Says" [L] [] []
  let snap (A : KTm) (T : Ty) : Ty := of (.logical (.ty A) (.snap T))
  let says (T : Ty) : Ty := snap boolTy T
  let impl (name : String) (ty : Ty) (n : Nat) : Impl := { name, ty, trait := "Named", witness := .nat n }
  let one (name : String) (head X : Ty) (more : List Impl) (made : String) (n : Nat) (expect : String)
      (types : List Ty := []) (traits : List TraitDecl := []) : TraitCase :=
    { name, expect, traits := [named, tr] ++ traits, impls := [flagImpl, trI, impl "first" head 1] ++ more, structs := [w, tag]
      fns := [("pair_get", pairGetSig), ("make", make), ("read", read)]
      bodies := [("pair_get", pairGetBody), ("make", makeBody), ("read", readBody)]
      sig := { ret := .owned .bool, gives := [("h", .ty (apps (c "Eq" [1]) [nat, .nat 1, .nat n]))] }
      body := .var "r" (W X (.impl made types [] []) (.nat n)) <|
        .assign (loc "r") (.call { callee := .fn "make", types := [X], evidence := [.impl made types [] []] } [] [] [] []) <|
        .var "s" .bool <|
        .assign (loc "s") (.call { callee := .fn "read", types := [X], evidence := [.impl "first" [] [] []], indices := [.nat n] }
          [.shr (loc "r")] [] ["pf"] []) <|
        .ret (.copy (loc "s")) [.term (v "pf")] }
  let S : Ty := .param (anyBinder 0 0)
  let ofHidden : Ty := .any [([("Tr", [], [])], false)] [] <| .tuple [.ptr S,
    .named "Says" [.logical (.ty (v (assocName (anyBinder 0 0) "Tr" "Out"))) (.snap (.assoc "Tr" "Out" [S] [] [.bound S 0 []]))] [] []]
  let refused := "core.check.impl.founded"
  let u64 : Ty := .int 64 false false
  let u32 : Ty := .int 32 false false
  let n64 := intTy 64 false
  let two (name : String) (head X : Ty) (second : Impl) (types : List Ty := []) : TraitCase :=
    one name head X [second] "second" 2 "core.check.trait" (types := types)
  let logical (t : KTm) : Ty := of (.logical (.ty t) .plain)
  let src : TraitDecl :=
    { name := "Src", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Item"], assocBounds := [("Item", { trait := "Src" })] }
  let every : Impl := { name := "tr_every", typeParams := [{ name := "X" }], ty := .param "X", trait := "Tr", witness := star, assocTys := [("Out", .bool)] }
  let item (T : Ty) : Ty := .assoc "Src" "Item" [T] [] [.bound T 0 []]
  let deep : Ty := .any [([("Src", [], [])], false)] [] <|
    .tuple [.ptr S, .assoc "Tr" "Out" [item (item S)] [] [.impl "tr_every" [item (item S)] [] []]]
  [ one "an implementation for a trait value type" (hides .bool) (hides .bool) [] "first" 1 "ok",
    one "two implementations that are for one trait value type" (hides out) (hides .bool) [impl "second" (hides .bool) 2] "second" 2 refused,
    one "an implementation for a trait value type whose bound names an associated type" (asks out) (asks out) [] "first" 1 refused,
    one "two implementations that are for one snapshot type" (says out) (says .bool) [impl "second" (says .bool) 2] "second" 2 refused,
    one "an implementation for a trait value type that names a hidden type's associated type"
      ofHidden ofHidden [] "first" 1 "ok",
    { one "an implementation for a trait value type that names an associated type of a hidden type's associated types"
        deep deep [] "first" 1 refused (traits := [src]) with
      impls := [flagImpl, every, impl "first" deep 1] },
    -- `usize` is the integer type of the target's width to proofs
    two "two implementations for the snapshot types of usize and u64" (snap n64 u64) (snap n64 u64)
      (impl "second" (snap n64 (.int 64 false true)) 2),
    two "two implementations for the snapshot types of a static and of what it leads to" (snap n64 u64) (snap n64 u64)
      (impl "second" (snap n64 (.static u64)) 2),
    two "two implementations for bool in the logic and its snapshot type" (says .bool) (says .bool)
      (impl "second" (logical boolTy) 2),
    two "two implementations for a type of the logic written in two ways" (logical boolTy) (logical boolTy)
      (impl "second" (logical (.app (.lam (.sort 1) (.bound 0)) boolTy)) 2),
    two "two implementations for a model type and the type that it is" (logical (c "Nat")) (logical (c "Nat"))
      (impl "second" (of (.logical (.ty (c "Nat")) (.model u8))) 2),
    two "two implementations for a snapshot type and every snapshot type" (snap n64 u64) (snap n64 u64)
      { impl "second" (snap (v "T") (.param "T")) 2 with typeParams := [{ name := "T" }] } (types := [u64]),
    one "two implementations for the snapshot types of u32 and u64" (snap n64 u64) (snap n64 u64)
      [impl "second" (snap (intTy 32 false) u32) 2] "first" 1 "ok",
    one "two implementations for two types of the logic" (logical boolTy) (logical boolTy)
      [impl "second" (logical (c "Nat")) 2] "first" 1 "ok" ]

/-- RFC 0244. These programs go through Program.check, including the
dictionary witness and the caller's own abstract type parameters. -/
def blanketCases : List TraitCase :=
  let t : Ty := .param "T"
  let u : Ty := .param "U"
  let decl (name : String) : TraitDecl := { name, interface := .lam (.sort 1) boolTy }
  let impl (name tr : String) (bs : List Bound) : Impl :=
    { name, trait := tr, ty := t, typeParams := [{name := "T", bounds := bs}], witness := star }
  let a := decl "A"
  let b := decl "B"
  let via := impl "via" "B" ["A"]
  let test (name : String) (traits : List TraitDecl) (impls : List Impl) (expect := "ok") : TraitCase :=
    { name := "blanket 0244 " ++ name, traits, impls, fns := [], bodies := [],
      sig := callerSig, body := retBool true, expect }
  let call (name : String) (ty : Ty) (ps : List TyParam) (ev : Ev) (expect := "ok") : TraitCase :=
    { test name [a, b] [via] expect with
      fns := [("need", {callerSig with typeParams := [{name := "X", bounds := ["B"]}]})]
      bodies := [("need", retBool true)]
      sig := {callerSig with typeParams := ps}
      body := .var "x" .bool (.assign (loc "x")
        (.call {callee := .fn "need", types := [ty], evidence := [ev]} [] [] [] []) (retBool true)) }
  let ps : List TyParam := [{name := "U", bounds := ["A"]}]
  let proof := fun (ty : Ty) => Ev.impl "via" [ty] [] [.bound ty 0 []]
  let source := {decl "Source" with interface := flagTrait.interface, assocs := ["Item"]}
  let item : Ty := .assoc "Source" "Item" [u] [] [.bound u 0 []]
  let fromSource : List TyParam := [{name := "U", bounds := ["Source"]}]
  let stream := {source with name := "Stream"}
  let forward := {impl "forward" "Stream" ["Source"] with
    assocTys := [("Item", .assoc "Source" "Item" [t] [] [.bound t 0 []])]}
  let back := {impl "back" "Source" [] with
    assocTys := [("Item", .assoc "Stream" "Item" [t] [] [.impl "forward" [t] [] [.impl "back" [t] [] []]])]}
  let over := {a with params := ["X"], interface := flagTrait.interface}
  let grow := impl "grow" "B" [{trait := "A", args := [.ptr t]}]
  let fromT := {impl "diagonal" "A" [] with args := [t]}
  let fromBool : Impl := {name := "other", ty := .char, trait := "A", args := [.bool], witness := star}
  let law := {b with interface := .lam (.sort 1) (eq boolTy star star)}
  let sub := {a with supers := ["B"]}
  let ground : Impl :=
    {name := "ground", trait := "A", ty := .bool, witness := star,
     supers := [.impl "via" [.bool] [] [.impl "ground" [] [] []]]}
  let bad := "core.check.impl.founded"
  let missing := "core.check.evidence"
  let concrete := {impl "all" "Source" [] with assocTys := [("Item", .bool)]}
  let projected : Ty := .assoc "Source" "Item" [u] [] [.impl "all" [u] [] []]
  let pack : Ty := .any [([("A", [], [])], false)] [] (.ptr (.param (anyBinder 0 0)))
  let projection (name : String) (scope : List TyParam) (rs : List Ev) (want := "core.check.return") : TraitCase :=
    {test name [a, source] [{concrete with typeParams := [{name := "T", bounds := ["A"]}]}] want with
     sig := {callerSig with typeParams := scope, ret := .owned (.assoc "Source" "Item" [u] [] [.impl "all" [u] [] rs])}}
  let n : TyParam := {name := "N", const := true}
  let tag := {over with params := ["N"], paramDecls := [n]}
  let tagged := {fromT with args := [.const (.param "N")], typeParams := [{name := "T"}, n]}
  [test "const argument" [tag] [tagged],
   test "type in const position" [tag] [{tagged with args := [t]}] "core.check.const",
   projection "projection with premise" ps [.bound u 0 []] "ok",
   projection "projection missing" ps [],
   projection "projection invented" [{name := "U"}] [.bound u 0 []],
   projection "projection misplaced" (ps ++ [{name := "V", bounds := ["A"]}]) [.bound (.param "V") 0 []],
   {call "wrong binding" u ps (proof u) missing with
     traits := [a, {source with name := "B"}], impls := [{via with assocTys := [("Item", .bool)]}],
     fns := [("need", {callerSig with typeParams := [{name := "X", bounds := [
       {trait := "B", bindings := [("Item", .char)]}]}]})]},
   call "bound on U" u ps (proof u),
   {call "packed value" pack [] (.impl "via" [pack] [] []) with impls := [impl "via" "B" []]},
   call "hidden bound" pack [] (proof pack) missing,
   call "missing premise" u ps (.impl "via" [u] [] []) missing,
   call "invented premise" u [{name := "U"}] (proof u) missing,
   call "wrong receiver" u ps (proof .bool) missing,
   call "linear receiver" u [{name := "U", bounds := ["A"], maybeLinear := true}] (proof u) missing,
   {call "abstract item" item fromSource (proof item) with
     traits := [a, b, {source with assocBounds := [("Item", "A")]}]},
   {call "abstract item without bound" item fromSource (proof item) missing with traits := [a, b, source]},
   test "shrinking argument closes growth" [over, {over with name := "B"}]
     [{via with args := [u], typeParams := [{name := "T", bounds := [{trait := "A", args := [.ptr u]}]}, {name := "U"}]},
      {name := "shrink", trait := "A", ty := t, witness := star, args := [.ptr u],
       typeParams := [{name := "T", bounds := [{trait := "B", args := [u]}]}, {name := "U"}]}] bad,
   {test "strict receiver return" [a,b]
     [via, {impl "smaller" "A" ["B"] with ty := wrapOf t}] with structs := [wrapDecl]},
   test "two-hop supertrait cycle" [sub, {b with supers := ["C"]}, decl "C"]
     [impl "last" "C" ["A"]] bad,
   test "argument growth" [over, b] [grow],
   test "forward" [source, stream] [forward],
   {test "named projection" [source] [concrete] with
     sig := {callerSig with typeParams := [{name := "U"}], ret := .owned projected}},
   test "nested" [source, stream] [{forward with
     assocTys := [("Item", .assoc "Source" "Item" [.assoc "Source" "Item" [t] [] []] [] [])]}]
     "core.check.impl.founded.assoc",
   test "definition and bound cycle" [source, stream]
     [{forward with assocTys := [("Item", t)]}, back] bad,
   test "diagonal" [over] [fromT, fromBool],
   test "diagonal overlap" [over] [fromT, {fromBool with ty := .bool}] "core.check.trait",
   test "independent law" [sub, law]
     [{impl "via" "B" [] with witness := refl boolTy star},
      {ground with supers := [.impl "via" [.bool] [] []]}],
   test "law from itself" [sub, {law with interface := .lam (.sort 1) (eq boolTy star no)}]
     [{via with witness := v "T::B"}, ground] bad,
   test "mutual" [a, b] [via, impl "other" "A" ["B"]] bad,
   test "swap" [over, {over with name := "B"}]
     [{via with args := [u], typeParams := [{name := "T"},
        {name := "U", bounds := [{trait := "A", args := [t]}]}]}] bad]

def traitCases : List TraitCase := blanketCases ++ openedBoundCases ++ projectedHeadCases ++ noStandInCases ++ idleParameterCases ++ proofFieldModelCases ++ nestedProofModelCases ++ keptModelCases ++ heldOwnCases ++ flipCases ++ ownModelCases ++ modelAtItsLevelCases ++ payloadAtItsLevelCases ++ [
  nestedTupleModelField,
  tupleModelField (c "Nat") "ok" "a field of a tuple's model is its component's model",
  tupleModelField (intTy 8 false) "core.check.join"
    "a field of a tuple's model is not its component's snapshot",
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
  ownModelGiven,
  genericWitnessInField,
  boundedOwnModel [dictName "T" "Size"] "ok" "a struct's own model that reads a bound of its type parameter",
  boundedOwnModel [] "core.check.trait"
    "a struct's own model whose definition takes a bound the struct does not give",
  pickTuple (tupleModel (.nat 0)) "ok"
    "an implementation's witness at a tuple argument is a tuple of its components' models",
  pickTuple (tupleSnapshot (intConst 0 8 false)) "core.check.trait"
    "an implementation's witness at a tuple argument is not its snapshot",
  { name := "a member called at a concrete receiver", sig := concreteSig, body := getOf pair "p", expect := "ok" },
  -- Evidence (`core.check.evidence`): every check is a substitution and an
  -- equality, and the receiver of implementation evidence is not abstract.
  { name := "evidence naming no implementation", sig := concreteSig,
    body := getOf pair "p" (.impl "flag_none" [] [] []), expect := "core.check.evidence" },
  { name := "evidence naming an implementation of another trait", traits := [strictTrait],
    impls := [flagImpl, strictImpl], sig := concreteSig,
    body := getOf pair "p" (.impl "strict_pair" [] [] []), expect := "core.check.evidence" },
  { name := "implementation evidence at a type parameter whose bound holds", impls := [flagImpl],
    sig := boundSig ["Flag"], body := getOf (.param "T") "x" (.impl "flag_pair" [] [] []),
    expect := "core.check.evidence" },
  { name := "a bound's evidence past its bounds", sig := boundSig ["Flag"],
    body := getOf (.param "T") "x" (.bound (.param "T") 1 []), expect := "core.check.evidence" },
  { name := "a bound's evidence along a path with no supertrait", sig := boundSig ["Flag"],
    body := getOf (.param "T") "x" (.bound (.param "T") 0 [0]), expect := "core.check.evidence" },
  { name := "a bound's evidence for another type parameter",
    sig := { boundSig ["Flag"] with typeParams := [{ name := "T", bounds := ["Flag"] }, { name := "U", bounds := ["Flag"] }] },
    body := getOf (.param "T") "x" (.bound (.param "U") 0 []), expect := "core.check.evidence" },
  { name := "a member call with no evidence", sig := concreteSig,
    body := .var "r" .bool (.assign (loc "r") (.call { callee := .member "Flag" [pair] "get" } [.shr (loc "p")] [] [] [])
      (.ret (.copy (loc "r")) [])), expect := "core.check.evidence" },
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
    (.param "T") (.int 16 false false) "x" "core.check.evidence",
  pickCase "a member at a concrete receiver and an implemented argument" [] pair (.int 16 false false) "p" "ok"
    (sig := concreteSig),
  pickCase "a member at a concrete receiver and an argument with no implementation" [] pair (.int 32 false false)
    "p" "core.check.evidence" (sig := concreteSig),
  { name := "a member called at a receiver with no implementation", impls := [], sig := concreteSig,
    body := getOf pair "p", expect := "core.check.evidence" },
  { name := "a member called through a bound", sig := boundSig ["Flag"], body := getOf (.param "T") "x",
    expect := "ok" },
  { name := "a member called at a type parameter without the bound", sig := boundSig [],
    body := getOf (.param "T") "x", expect := "core.check.evidence" },
  { name := "an associated type is the implementation's", sig := outSig, body := retBool true, expect := "ok" },
  { name := "an associated type given as another type", impls := [flagImpl (.int 8 false false)], sig := outSig,
    body := retBool true, expect := "core.check.return" },
  { name := "an associated type whose evidence names an implementation of another trait",
    traits := [flagTrait, strictTrait], impls := [flagImpl, strictImpl], sig := outSig (.impl "strict_pair" [] [] []),
    body := retBool true, expect := "core.check.return" },
  { name := "an associated type whose evidence is a bound at a concrete type", sig := outSig (.bound pair 0 []),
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
      "core.check.evidence" (sig := concreteSig) with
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
    expect := "fn.erase" }] ++ binderCases ++ askCases ++ genericImplCases ++ standInCases ++ heldCases ++ siblingEvidenceCases ++ arrayEvidenceCases ++ shapeLiftCases ++ superCases ++ superDictCases ++ superAssocCases ++ superProjectionCases ++ bindingCases ++ snapBindingCases ++ assocSnapCases ++ paramVarCases ++ dictBindingCases ++ defaultCases ++ indexCases ++ recursiveCases ++ selfFactCases ++ groupFactCases

/-- A trait case as a program: `withDecls`, the trait `Flag`, the case's
implementations and functions, and its `main`. -/
def traitProgram (P : Program) (t : TraitCase) : Program :=
  { P with
    traits := P.traits ++ [flagTrait] ++ t.traits, impls := P.impls ++ t.impls
    fns := P.fns ++ t.fns ++ [("main", t.sig)], bodies := t.bodies ++ [("main", t.body)]
    statics := P.statics ++ t.statics
    definitions := P.definitions ++ t.definitions
    inductives := P.inductives ++ t.inductives, bound := t.bound
    scopeTrait := t.scopeTrait <|> P.scopeTrait
    scopeTraitMut := t.scopeTraitMut <|> P.scopeTraitMut
    duringTrait? := t.duringTrait? <|> P.duringTrait?
    duringTraitMut? := t.duringTraitMut? <|> P.duringTraitMut?
    oneThread := t.oneThread <|> P.oneThread
    enums := P.enums.filter (fun e => !t.enums.any (·.name == e.name)) ++ t.enums
    structs := P.structs.filter (fun d => !t.structs.any (·.name == d.name)) ++ t.structs }

/-- `static LIMIT: u8 = 5`. -/
def limit (init : Const := .int 5 8 false false) : StaticDecl :=
  { name := "LIMIT", ty := u8, init := .const init }

/-- A string literal's static: `str`, initialized with its text. -/
def hello : StaticDecl := { name := "%str0", ty := .str, init := .const (.str "hello") }

/-! ## Joins (`core.check.join`, `values.open.join`) -/

def opt : Ty := .named "Opt" [] [] []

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

/-- `fn keep(c: bool, b: bool) -> (bool; pf: @(result = b))`. -/
def keepSig : Sig :=
  { params := [("c", .val, .bool), ("b", .val, .bool)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") (v "b")))] }

/-- `var r: bool; join j[r -> rv (:= <value>)] = return (copy r) [refl b]
in case c { true => r := copy b; jump j | false => r := <other>; jump j }`:
the return's proof is about `b`, so it checks only where `rv` is defined
as `b` (`core.check.join`). -/
def keepBody (value : Option KTm) (other : Operand KTm KTy) : S :=
  let arm (o : Operand KTm KTy) : S := .assign (loc "r") (.use o) (.jump "j" [])
  .var "r" .bool (.join "j" [{ place := "r", var := "rv", value }] []
    (.ret (.copy (loc "r")) [.term (refl boolTy (v "b"))])
    (.case (.copy (loc "c")) "h" [("true", none, arm (.copy (loc "b"))), ("false", none, arm other)]))

/-- A join point or loop that lists fields of a local, `p.0 -> v`
(`core.check.join`, `core.check.loop`): the other fields keep what they hold
at the statement, so every arrival must leave them that.
`fn keep(c: bool, b: bool) -> (bool; pf: @(result = b))` starts with
`var p: (bool, bool) := (true, b)`. -/
def partCases : List TraitCase :=
  let two : Ty := .tuple [.bool, .bool]
  let p := loc "p"
  let at_ (f : String) : Place KTm KTy := .field p f
  let no : Operand KTm KTy := .const (.bool false)
  let start (T : Ty) (r : RVal KTm KTy) (rest : S) : S := .var "p" T (.assign p r rest)
  let pairOf : S → S := start two (.tuple [.const (.bool true), .copy (loc "b")])
  let claim (q : Place KTm KTy) (t : KTm := v "b") : S := .ret (.copy q) [.term (refl boolTy t)]
  -- `q := false`, the locals of `opened` open for it
  let write (opened : List (Place KTm KTy)) (q : Place KTm KTy) (rest : S) : S :=
    opened.foldr .unpack (.clear q (.assign q (.use no) (opened.foldl (fun s o => .pack o [] s) rest)))
  let swap (q : Place KTm KTy) (rest : S) : S :=
    .var "o" .bool (.assign (loc "o") (.replace q no) (.endE "o" rest))
  let jump : S := .jump "j" []
  let branch (listed : List (Listed KTm)) (body yes no : S) : S :=
    .join "j" listed [] body (.case (.copy (loc "c")) "h" [("true", none, yes), ("false", none, no)])
  let first : List (Listed KTm) := [{ place := "p", fields := ["0"], var := "pv" }]
  let case (name : String) (body : S) (expect : String) : TraitCase := { name, sig := keepSig, body, expect }
  -- `loop l[head] exit[exit] { case c { true => round; continue | false => break } } <claim>`
  let rounds (head exit : List (Listed KTm)) (round : S → S) (after : S) : S :=
    pairOf (.loop "l" head [] [] exit []
      (.case (.copy (loc "c")) "h" [("true", none, round (.continue "l" [])), ("false", none, .break "l" [])]) after)
  let left : List (Listed KTm) := [{ place := "p", fields := ["0"], var := "pe" }]
  -- `var p: ((bool, bool), bool) := ((true, b), true)`
  let inner (rest : S) : S := .var "i" two (.assign (loc "i") (.tuple [.const (.bool true), .copy (loc "b")])
    (start (.tuple [two, .bool]) (.tuple [.copy (loc "i"), .const (.bool true)]) rest))
  let inside : List (Listed KTm) := [{ place := "p", fields := ["0", "0"], var := "pv" }]
  let holder : StructDecl := { name := "Holder", fields := [("x", .bool), ("y", .bool),
    ("check", .logical (.ty (eq boolTy (v "x") (v "x"))) .plain)], plain := true, proofs := ["check"] }
  let held (f : String) (expect : String) : TraitCase :=
    { name := s!"the field {f} of a struct whose proof mentions x listed", structs := [holder]
      sig := { params := [("c", .val, .bool), ("p", .mut, .named "Holder" [] [] [])], ret := .owned .bool }
      body := .join "j" [{ place := "p", fields := [f], var := "pv" }] [] (.ret no [])
        (.case (.copy (loc "c")) "h" [("true", none, jump), ("false", none, jump)]), expect }
  [ case "a field listed, the other keeps its value"
      (pairOf (branch first (claim (at_ "1")) (write [p] (at_ "0") jump) jump)) "ok",
    case "a field listed and written without opening its local"
      (pairOf (branch first (claim (at_ "1")) (swap (at_ "0") jump) jump)) "ok",
    case "a field listed, another written"
      (pairOf (branch first (claim (at_ "1")) (write [p] (at_ "1") jump) jump)) "core.check.join",
    case "a field listed, another written without opening the local"
      (pairOf (branch first (claim (at_ "1")) (swap (at_ "1") jump) jump)) "core.check.join",
    case "a field listed, all of its local written"
      (pairOf (branch first (claim (at_ "1"))
        (.clear p (.assign p (.tuple [no, no]) jump)) jump)) "core.check.join",
    case "a listed field's value is not known"
      (pairOf (branch first (claim (at_ "0") (c "Bool.true")) (write [p] (at_ "0") jump) jump)) "core.check.join",
    case "a listed field defined as the value every path leaves"
      (pairOf (branch [{ place := "p", fields := ["0"], var := "pv", value := some (v "b") }] (claim (at_ "0"))
        (.unpack p (.clear (at_ "0") (.assign (at_ "0") (.use (.copy (loc "b"))) (.pack p [] jump))))
        (.unpack p (.clear (at_ "0") (.assign (at_ "0") (.use (.copy (loc "b"))) (.pack p [] jump)))))) "ok",
    case "a listed field defined as a value one path does not leave"
      (pairOf (branch [{ place := "p", fields := ["0"], var := "pv", value := some (v "b") }] (claim (at_ "0"))
        (.unpack p (.clear (at_ "0") (.assign (at_ "0") (.use (.copy (loc "b"))) (.pack p [] jump))))
        jump)) "core.check.join",
    case "a listed field defined as a value of another type"
      (pairOf (branch [{ place := "p", fields := ["0"], var := "pv", value := some (c "Nat.zero") }] (claim (at_ "1"))
        jump jump)) "core.check.join",
    case "both fields listed, each its own variable"
      (pairOf (branch (first ++ [{ place := "p", fields := ["1"], var := "pw", value := some (v "b") }])
        (claim (at_ "1")) (write [p] (at_ "0") jump) jump)) "ok",
    case "a local left open where a field of it is listed"
      (pairOf (branch first (claim (at_ "1"))
        (.unpack p (.clear (at_ "0") (.assign (at_ "0") (.use no) jump))) jump)) "core.check.join",
    case "a listed field that is moved-out"
      (pairOf (branch first (claim (at_ "1")) (.unpack p (.clear (at_ "0") jump)) jump)) "core.check.join",
    case "a field listed that the local does not have"
      (pairOf (branch [{ place := "p", fields := ["2"], var := "pv" }] (claim (at_ "1")) jump jump)) "core.syntax.places",
    case "a field of a field listed, the rest keeps its value"
      (inner (branch inside (claim (.field (at_ "0") "1")) (write [p, at_ "0"] (.field (at_ "0") "0") jump) jump)) "ok",
    case "a field of a field listed, the one beside it written"
      (inner (branch inside (claim (.field (at_ "0") "1")) (write [p, at_ "0"] (.field (at_ "0") "1") jump) jump))
      "core.check.join",
    held "y" "ok", held "x" "core.check.call.part",
    case "a loop lists a field, the other keeps its value"
      (rounds first left (write [p] (at_ "0")) (claim (at_ "1"))) "ok",
    case "a loop lists a field, its round writes another"
      (rounds first left (write [p] (at_ "1")) (claim (at_ "1"))) "core.check.join",
    -- a plain local its head does not list is unavailable in the next round
    case "a loop lists a field at its exit and not at its head"
      (rounds [] left (write [p] (at_ "0")) (claim (at_ "1"))) "core.check.pack",
    case "a listed local declared again at another type"
      (.var "p" .bool (branch [{ place := "p", var := "pv" }] (.ret (.copy p) [.term (refl boolTy (v "b"))])
        (.endE "p" (.var "p" u8 (.assign p (.use (.const (.int 1 8 false false))) jump)))
        (.assign p (.use (.copy (loc "b"))) jump))) "core.check.join" ]

/-- A name that only the way to a join point binds, in a type the join point
is checked with (`core.check.join`). The body may bind the same name to
something else. But for the one with a later parameter, each refused program
would prove a falsehood. -/
def pathNameCases : List TraitCase :=
  let T : KTm := c "Bool.true"
  let F : KTm := c "Bool.false"
  let nat : KTm := c "Nat"
  let isTrue (x : String) : KTy := .ty (eq boolTy (v x) T)
  let o := loc "o"
  let t := loc "t"
  let r := loc "r"
  let set (q : Place KTm KTy) (x : Operand KTm KTy) (k : S) : S := .assign q (.use x) k
  let sink (k : S) : S :=
    .var "s" .bool (.assign (loc "s") (.call { callee := .fn "sink" } [.val (.move (.field o "0"))] [] [] []) (.endE "s" k))
  let claim : Sig := { spendSig (.tuple [opt, .bool]) with gives := [("pf", isTrue "result")] }
  let done : S := .ret (.copy (.field o "1")) [.term (v "y")]
  -- the way binds `o.1`, which is what the join point calls that field
  let way (leave : S) : S := .letE "o.1" (.ty boolTy) T (sink leave)
  let shaped (name : String) (body : S) : TraitCase :=
    { name := s!"a parameter's type names a variable of the path, {name}", sig := claim, fns := [("pair_get", pairGetSig), ("sink", sinkSig)],
      body := .unpack o body, expect := "core.check.join" }
  -- `False` from `y : x = true` and `h : x = false`
  let absurdity (x y h : KTm) : KTm :=
    let isT (b : KTm) : KTm := apps (c "Bool.rec" [1]) [.lam boolTy (.sort 0), c "False", c "True", b]
    let px := apps (c "Eq.rec" [0, 1]) [boolTy, x, .lam boolTy (.lam (eq boolTy x (.bound 0)) (.pi (isT (.bound 1)) (isT x))),
      .lam (isT x) (.bound 0), T, y, c "True.intro"]
    apps (c "Eq.rec" [0, 1]) [boolTy, x, .lam boolTy (.lam (eq boolTy x (.bound 0)) (isT (.bound 1))), px, F, h]
  let tag (i : KTm) : Ty := .named "Tag" [] [i] []
  let zero (k : S) : S := .assign r (.call { callee := .fn "zero" } [] [] [] []) k
  let seen (q : String) : S := .var "s" .bool (.assign (loc "s")
    (.call { callee := .fn "seen", indices := [v q] } [.shr r] [] ["z"] []) (.ret (.copy (loc "s")) [.term (v "z")]))
  -- `zero() -> Tag<; 0>` and `seen<; n>(x: &Tag<; n>) -> (bool; pf: n = 0)`
  let typed (name : String) (body : S) : TraitCase :=
    { name := s!"a local's type names a variable of the path, {name}", expect := "core.check.join"
      sig := { ret := .owned .bool, gives := [("pf", .ty (eq nat (.nat 1) (.nat 0)))] }
      fns := [("pair_get", pairGetSig), ("zero", { params := [], ret := .owned (tag (.nat 0)) }),
        ("seen", { generic := [("n", .ty nat)], params := [("x", .shr, tag (v "n"))], ret := .owned .bool
                   gives := [("pf", .ty (eq nat (v "n") (.nat 0)))] })]
      body := .var "r" (tag (v "q")) body }
  [ shaped "a field's name after a join" (.join "j" [] [("y", isTrue "o.1")] done (way (.jump "j" [.term (refl boolTy T)]))),
    shaped "a field's name after a loop" (.loop "l" [] [] [] [] [("y", isTrue "o.1")] (way (.break "l" [.term (refl boolTy T)])) done),
    { name := "a parameter's type names a variable of the path, an absurd statement reached", expect := "core.check.join"
      sig := { ret := .owned .bool }
      body := .var "t" (.tuple [.bool, .bool]) (.unpack t (set (.field t "0") (.const (.bool true)) (set (.field t "1") (.const (.bool false))
        (.join "j" [] [("y", isTrue "t.1")]
          (.case (.copy (.field t "1")) "k" [("true", none, .ret (.const (.bool true)) []), ("false", none, .absurd (absurdity (v "t.1") (v "y") (v "k")))])
          (.letE "t.1" (.ty boolTy) T (.clear (.field t "0") (.jump "j" [.term (refl boolTy T)]))))))) },
    { name := "a parameter's type names a later parameter and a variable of the path", sig := keepSig, expect := "core.check.join"
      body := .join "j" [] [("y", .ty (eq boolTy (v "h") (v "b"))), ("h", .ty boolTy)] (.ret (.copy (loc "b")) [.term (refl boolTy (v "b"))])
        (.letE "h" (.ty boolTy) (v "b") (.jump "j" [.term (refl boolTy (v "b")), .term T])) },
    { name := "a parameter's type names a listed variable, and the path binds its name", sig := keepSig, expect := "ok"
      body := .var "p" .bool (.join "j" [("p", "pv")] [("y", .ty (eq boolTy (v "pv") (v "b")))] (.ret (.copy (loc "p")) [.term (v "y")])
        (.letE "pv" (.ty boolTy) T (set (loc "p") (.copy (loc "b")) (.jump "j" [.term (refl boolTy (v "b"))])))) },
    typed "a join" (.join "j" [("r", "rv")] [] (.letE "q" (.ty nat) (.nat 1) (seen "q"))
      (.letE "q" (.ty nat) (.nat 0) (zero (.jump "j" [])))),
    typed "a loop" (.loop "l" [] [] [] [("r", "rv")] [] (.letE "q" (.ty nat) (.nat 0) (zero (.break "l" [])))
      (.letE "q" (.ty nat) (.nat 1) (seen "q"))) ]

/-- A join's variable defined as the value every arrival leaves its place
(`core.check.join`). -/
def keepCases : List TraitCase := [
  { name := "a variable defined as the value every path leaves", sig := keepSig,
    body := keepBody (some (v "b")) (.copy (loc "b")), expect := "ok" },
  { name := "a variable defined as a value one path does not leave", sig := keepSig,
    body := keepBody (some (v "b")) (.const (.bool true)), expect := "core.check.join" },
  { name := "a variable not defined knows nothing of the value", sig := keepSig,
    body := keepBody none (.copy (loc "b")), expect := "core.check.join" },
  { name := "a variable defined as a value of another type", sig := keepSig,
    body := keepBody (some (c "Nat.zero")) (.copy (loc "b")), expect := "core.check.join" }] ++ partCases ++ pathNameCases

/-- Breaks may leave a common partial shape. The checker must infer it
from the actual breaks and keep the missing field unavailable. -/
def partialBreakCases : List TraitCase :=
  let o := loc "o"
  let first := Place.field o "0"
  let stop : S := .break "l" []
  let spend := fun (k : S) => Stmt.assign (loc "r")
    (.call { callee := .fn "sink" } [.val (.move first)] [] [] []) k
  let split := fun (other : S) => Stmt.case (.copy (loc "c")) "h"
    [("true", none, spend stop), ("false", none, other)]
  let sibling : S := .ret (.copy (.field o "1")) []
  let test := fun (name : String) (body rest : S) (expect : String)
      (listed : List (Listed KTm)) => ({
    name := "partial break " ++ name
    fns := [("pair_get", pairGetSig), ("sink", sinkSig)]
    bodies := [("pair_get", pairGetBody)]
    sig := spendSig (.tuple [opt, .bool])
    body := .var "r" .bool (.loop "l" [] [] [] listed [] (.unpack o body) rest)
    expect } : TraitCase)
  [test "keeps a sibling" (spend stop) sibling "ok" [],
   -- Source labels are still proposed (RFC 0097). Exercise an outer
   -- break directly in Core, both from the inner loop and after it.
   test "targets the outer loop"
     (.loop "inner" [] [] [] [] []
       (.case (.copy (loc "c")) "h"
         [("true", none, spend stop), ("false", none, .break "inner" [])])
       (spend stop)) sibling "ok" [],
   test "has the same shape on both paths" (split (spend stop)) sibling "ok" [],
   test "lists a missing field" (spend stop) sibling "core.check.join"
     [{place := "o", fields := ["0"], var := "claimed"}],
   test "disagrees without a drop" (split (.assign (loc "r") (.use (.const (.bool true))) stop))
     sibling "core.check.join" [],
   { name := "partial break leaves a linear field on one path"
     structs := [{name := "Ticket", fields := [("id", u8)], linear := true}]
     fns := [("pair_get", pairGetSig), ("sink", sinkSig (.named "Ticket" [] [] []))]
     bodies := [("pair_get", pairGetBody)]
     sig := spendSig (.tuple [.named "Ticket" [] [] [], .bool])
     body := .var "r" .bool (.loop "l" [] [] [] [] []
       (.unpack o (split (.assign (loc "r") (.use (.const (.bool true))) stop))) sibling)
     expect := "core.check.join" },
   test "uses a missing field after exit" (spend stop)
     (.var "z" .bool (.assign (loc "z")
       (.call {callee := .fn "sink"} [.val (.move first)] [] [] []) sibling)) "core.check.move" []]

/-- Each merge loses a different component of o. The survivor o.2
is overwritten and gets a new snapshot even if the previous label has gone out of scope. -/
def repeatedShapeCases : List TraitCase :=
  let o := loc "o"
  let last := Place.field o "2"
  let ret : S := .ret (.copy last) []
  let spend (field label : String) : S :=
    .var "r" .bool (.assign (loc "r")
      (.call {callee := .fn "sink"} [.val (.move (.field o field))] [] [] [])
      (.endE "r" (.clear last (.assign last (.use (.const (.bool true))) (.jump label [])))))
  let second (k : S) : S := .join "again" [] [] k (spend "1" "again")
  let first (k : S) : S := .join "first" [] [] k (spend "0" "first")
  let claim (name : String) : S :=
    .var "v" .bool (.join "claim" [{place := "v", var := "snapshot", value := some (v name)}] []
      (.ret (.copy (loc "v")) []) (.assign (loc "v") (.use (.copy last)) (.jump "claim" [])))
  let test (name : String) (body : S) (expect := "ok") : TraitCase :=
    { name := "repeated shape " ++ name
      fns := [("pair_get", pairGetSig), ("sink", sinkSig)]
      bodies := [("pair_get", pairGetBody)]
      sig := spendSig (.tuple [opt, opt, .bool])
      body := .unpack o body
      expect }
  [test "in sequence" (first (second ret)),
   test "in a nested join" (first (.join "outer" [] [] ret (second (.jump "outer" [])))),
   test "in a loop body" (.loop "l" [] [] [] [] [] (first (second ret)) (first (second ret))),
   test "uses the new snapshot" (first (second (claim "o.2'"))),
   test "uses the previous snapshot" (first (second (claim "o.2"))) "core.check.join"]

/-- A listed field can change while its sibling stays moved. Exercise
both ways of arriving at the same state (`core.check.join`). -/
def openFieldCases : List TraitCase :=
  let p := loc "p"
  let b := loc "b"
  let no : Operand KTm KTy := .const (.bool false)
  let set (q : Place KTm KTy) (k : S) : S := .assign q (.use (.copy b)) k
  let change (q : Place KTm KTy) (k : S) : S := .clear q (.assign q (.use no) k)
  let claim (q : Place KTm KTy) : S := .ret (.copy q) [.term (refl boolTy (v "b"))]
  let branch (yes no : S) : S := .case (.copy (loc "c")) "h" [("true", none, yes), ("false", none, no)]
  [false, true].flatMap fun loopHead =>
    let prefixName := if loopHead then "open field loop " else "open field join "
    let arrive (fields : List String) (step : S → S) (after : S) : S :=
      let listed : List (Listed KTm) := [{place := "p", fields, var := "pv"}]
      if loopHead then
        .loop "l" listed [] [] [] [] (branch (step (.continue "l" [])) after) (claim b)
      else .join "j" listed [] after (branch (step (.jump "j" [])) (.jump "j" []))
    let x := Place.field p "0"
    let y := Place.field p "1"
    let z := Place.field p "2"
    let test (name : String) (step : S → S) (after : S) (expect := "ok") : TraitCase :=
      { name := prefixName ++ name, sig := keepSig, expect
        body := .var "p" (.tuple [.bool, .bool, .bool]) (.unpack p
          (set y (set z (arrive ["1"] step after)))) }
    let inner := Place.field x "1"
    let ticket : Ty := .named "Ticket" [] [] []
    let idField := Place.field p "id"
    let reopen (k : S) : S := .pack p [] (.destruct p k)
    [test "refill" (change y) (claim b),
     { name := prefixName ++ "nested refill", sig := keepSig, expect := "ok"
       body := .var "p" (.tuple [.tuple [.bool, .bool], .bool]) (.unpack p
         (.unpack x (set inner (set y (arrive ["0", "1"] (change inner) (claim y)))))) },
     test "sibling fact" (change y) (claim z),
     test "changed sibling" (change z) (claim b) "core.check.join",
     test "listed leaf gone" (.clear y ·) (claim b) "core.check.join",
     test "different missing fields" (fun k => set x (.clear z k)) (claim b) "core.check.join",
     test "old fact" (change y) (claim y) "core.check.join",
     { name := prefixName ++ "listed leaf initially missing", sig := keepSig, expect := "core.check.join"
       body := .var "p" (.tuple [.bool, .bool]) (.unpack p (set x
         (arrive ["1"] (set y) (claim b)))) },
     { name := prefixName ++ "different obligation", sig := keepSig, expect := "core.check.join"
       structs := [{name := "Ticket", fields := [("id", .bool)], linear := true}]
       body := .var "p" ticket (.unpack p (set idField (.pack p [] (.unpack p
         (arrive ["id"] reopen (reopen (.clear idField (claim b)))))))) }]

/-- Both arms consume the permission. Refill it at the resulting
sibling and pack, so a bare declaration with a free n cannot work. -/
def refillPermission : TraitCase :=
  let key (n : KTm) : Ty := .named "Permit" [] [n] []
  let record : Ty := .named "Record" [] [] []
  let p := Place.field (loc "r") "p"
  let arm : S := .clear p (.jump "j" [])
  let body : S := .assign p (.struct (key (.field (v "r") "n")) [("_seal", .const .unit)] [])
    (.pack (loc "r") [] (.ret (.move (loc "r")) []))
  { name := "partial type refill permission", expect := "ok"
    structs := [{name := "Permit", indices := [("k", .ty boolTy)], plain := true,
                 phantom := true, sealed := some "perm", fields := [("_seal", .tuple [])]},
                {name := "Record", plain := true, fields := [("n", .bool), ("p", key (v "n"))]}]
    sig := {params := [("c", .val, .bool), ("r", .val, record)], module := some "perm", ret := .owned record}
    body := .unpack (loc "r") (.join "j" [] [] body
      (.case (.copy (loc "c")) "h" [("true", none, arm), ("false", none, arm)])) }

/-- On the true arm, h proves m = true. On the false arm the field
holds true and its proof is reflexivity. Neither the field nor its
proof may be identified with the true arm's at the join. -/
def partialTypeCases (rev : Bool) : List TraitCase :=
  let fixed := c (if rev then "Bool.false" else "Bool.true")
  let T : Ty := .named "Record" [] [] []
  let field (x : String) := Place.field (loc "r") x
  let prop (t : KTm) := eq boolTy t fixed
  let family (data : Bool) (t : KTm) := if data then KTm.pi (prop t) boolTy else prop t
  let done : S := .ret (.const (.bool true)) []
  let useAt (t : KTm) : S :=
    .join "sink" [] [("arg", .ty (prop t))] done (.jump "sink" [.term (v "r.p")])
  let test (name : String) (index : String) (data : Bool) (body : S) (expect : String) : TraitCase :=
    { name := "partial type " ++ name, expect
      structs := [{name := "Record", plain := true, proofs := if data then [] else ["p"]
                   fields := [("a", .bool), ("n", .bool),
                     ("p", .logical (.ty (family data (v index))) .plain)]}]
      sig := {params := [("m", .val, .bool)], ret := .owned .bool}
      body := .var "r" T (.unpack (loc "r") body) }
  let branch (rev : Bool) (yes no : S) : S :=
    .case (.copy (loc "m")) "h"
      [("true", none, if rev then no else yes), ("false", none, if rev then yes else no)]
  let jump : S := .jump "j" []
  let init (index : String) (data useM : Bool) (rest : S) : S :=
    let t := if useM then v "m" else fixed
    let value (x : String) : Operand KTm KTy :=
      if useM && index == x then .copy (loc "m") else .const (.bool (!rev))
    let p := if data then KTm.lam (prop t) fixed
             else if useM then v "h" else refl boolTy t
    .assign (field "a") (.use (value "a")) <|
    .assign (field "n") (.use (value "n")) <|
    .assign (field "p") (.term p) <| .clear (field "a") rest
  let split (index : String) (data rev : Bool) (body : S) :=
    .join "j" [] [] body (branch rev (init index data true jump) (init index data false jump))
  let stale := .clear (field "n") (.assign (field "n") (.use (.const (.bool false))) jump)
  let readP : S := .bind "value" (field "p") done
  let stop : S := .break "l" []
  let loopClaim (body : S) : S := .loop "l" [] [] [] [] [] body (useAt (v "m"))
  let two := loopClaim (branch rev (init "n" false true stop) (init "n" false false stop))
  let single := loopClaim (branch false (init "n" false true stop) done)
  -- The listed variable d.n computes to the fixed Boolean. Reuse
  -- exactly d.p on both paths, once at d.n and once at the literal.
  -- The type at the fresh r.n forces a fresh proof binder r.p.
  let proof := refl boolTy fixed
  let setP (k : S) : S := .assign (field "p") (.term (v "d.p")) k
  let leave : S := .clear (field "a") jump
  let rewriteN : S := .clear (field "p") (.clear (field "n")
    (.assign (field "n") (.use (.const (.bool (!rev)))) (setP leave)))
  let dependent : S := .var "base" .bool
    (.join "baseJoin" [{place := "base", var := "d.n", value := some fixed}] []
      (.letE "d.p" (.ty (prop (v "d.n"))) proof
        (.assign (field "a") (.use (.const (.bool true)))
          (.assign (field "n") (.use (.copy (loc "base")))
            (setP (.join "j" [] [] (useAt (v "r.n")) (branch rev leave rewriteN))))))
      (.assign (loc "base") (.use (.const (.bool (!rev)))) (.jump "baseJoin" [])))
  if rev then [test "retained proof reversed" "n" false dependent "ok",
               test "break claim reversed" "n" false two "core.check.join",
               test "claim branch fact reversed" "n" false (split "n" false true (useAt (v "m"))) "core.check.join"] else
  [test "retained proof" "n" false dependent "ok",
   test "break claim" "n" false two "core.check.join",
   test "break single" "n" false single "core.check.join",
   test "claim branch fact" "n" false (split "n" false false (useAt (v "m"))) "core.check.join",
   test "fresh sibling" "n" false (split "n" false false (useAt (v "r.n"))) "ok",
   test "stale proof w" "n" false (init "n" false false
     (.join "j" [] [] (.bind "r.p" (field "p") (useAt fixed)) (branch false stale jump))) "ok",
   test "same moved sibling x" "a" false (init "a" false false
     (.join "j" [] [] readP (branch false stale jump))) "ok",
   test "different moved siblings y" "a" false (split "a" false false done) "ok",
   test "ignore logical data" "a" true (split "a" true false done) "ok",
   test "read logical data" "a" true (split "a" true false readP) "core.check.bind"]

/-- RFC 0240. Compare against the original, including a second join
whose base is already open. A branch-local name cannot become a fact. -/
def retainedCases : List TraitCase :=
  let p := loc "p"
  let a := Place.field p "0"
  let b := Place.field p "1"
  let n := Place.field p "2"
  let init (k : S) : S := .var "p" (.tuple [.bool,.bool,.bool]) (.unpack p
    (.assign a (.use (.const (.bool true))) (.assign b (.use (.const (.bool true)))
      (.assign n (.use (.copy (loc "b"))) k))))
  let claim : S := .ret (.copy n) [.term (refl boolTy (v "b"))]
  let branch (x y : S) : S := .case (.copy (loc "c")) "h" [("true",none,x),("false",none,y)]
  let jump : S := .clear a (.jump "j" [])
  let change (k : S) : S := .clear n (.assign n (.use (.const (.bool false))) k)
  let test (name : String) (body : S) (expect := "ok") : TraitCase :=
    { name := "retained " ++ name, sig := keepSig, body := init body, expect }
  let split (x y : S) := Stmt.join "j" [] [] claim (branch x y)
  let stop : S := .clear a (.break "l" [])
  let loopAt (k : S) : S := .loop "l" [] [] [] [] [] k claim
  let shadow : S := .letE "p.2" (.ty boolTy) star
    (.join "j" [] [] (.ret (.copy n) [.term (refl boolTy (v "p.2"))]) (change jump))
  [test "both arms" (split jump jump),
   test "write first" (split (change jump) jump) "core.check.join",
   test "write last" (split jump (change jump)) "core.check.join",
   test "same new term" (split (change jump) (change jump)) "core.check.join",
   test "single break" (loopAt stop),
   test "two breaks" (loopAt (branch stop stop)),
   test "written break" (loopAt (branch stop (change stop))) "core.check.join",
   test "second join" (.join "j" [] [] (.join "j" [] [] claim (.clear b (.jump "j" []))) jump),
   -- The inner continuation jumps to the outer j. Only the last jump
   -- below is in scope of the inner j.
   test "outer jump" (.join "j" [] [] claim
     (.clear a (.join "j" [] [] (.clear b (.jump "j" [])) (.jump "j" [])))),
   test "shadow untouched" (.letE "p.2" (.ty boolTy) star (split jump jump)),
   test "shadow" shadow "core.check.join"]

/-- A place that is not plain may differ at a join only by being moved-out
on every path, or partly moved in one shape on every path
(`values.open.join`, `core.check.join`). -/
def joinCases : List TraitCase := retainedCases ++ openFieldCases ++ partialBreakCases ++ repeatedShapeCases ++
  [refillPermission] ++ partialTypeCases false ++ partialTypeCases true ++ [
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
  { name := "a string literal's static held shared", statics := [hello], sig := callerSig,
    body := .hold "h" false (.stat "%str0") [] (.release "h" [] (retBool true)), expect := "ok" },
  { name := "a string literal's static held by &mut", statics := [hello], sig := callerSig,
    body := .hold "h" true (.stat "%str0") [] (.release "h" [] (retBool true)), expect := "core.check.static" },
  { name := "a wrapper around text passed by value",
    structs := [{ name := "Path", fields := [("text", .str)] }]
    sig := { callerSig with params := [("p", .val, .named "Path" [] [] [])] }
    body := retBool true, expect := "core.ctx.unsized" },
  { name := "a wrapper around a slice as a local",
    structs := [{ name := "Bytes", fields := [("xs", .slice (.int 8 false false))] }]
    sig := callerSig, body := .var "xs" (.named "Bytes" [] [] []) (retBool true)
    expect := "core.ctx.unsized" },
  { name := "a wrapper around text passed by borrow",
    structs := [{ name := "Path", fields := [("text", .str)] }]
    sig := { callerSig with params := [("p", .shr, .named "Path" [] [] [])] }
    body := retBool true, expect := "ok" },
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
  let scalar (n : Nat) (expect : String) : TraitCase :=
    let u32 : Ty := .int 32 false false
    let fromSig := primSig .charFrom [u32] .char (proofOf (scalarProp (intModel 32 false "a0")))
    let isSig : Sig :=
      { params := [("a0", .val, u32)], ret := .owned u32,
        needs := [{ name := "pf", ty := .ty (eq (c "Nat") (intModel 32 false "a0") (.nat n)) }] }
    { name := s!"unicode scalar round trip {n}",
      fns := [("pair_get", pairGetSig), ("from", fromSig), ("code", primSig .charCode [.char] u32), ("is", isSig)],
      bodies := [("pair_get", pairGetBody)],
      sig := { params := [], ret := .owned u32 },
      body := .var "v" .char (.assign (loc "v")
        (.call { callee := .fn "from" } [.val (.const (.int n 32 false false))] [.term (scalarProof n)] [] [])
        (.var "r" u32 (.assign (loc "r")
          (.call { callee := .fn "code" } [.val (.copy (loc "v"))] [] [] [])
          (.var "s" u32 (.assign (loc "s")
            (.call { callee := .fn "is" } [.val (.copy (loc "r"))] [.term (refl (c "Nat") (.nat n))] [] [])
            (.ret (.copy (loc "s")) [])))))),
      expect }
  -- a `char` comparison on constants compares their scalar values
  -- (`core.check.prim`).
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
    scalar 0xD7FF "ok", scalar 0xD800 "core.check.call", scalar 0xDFFF "core.check.call",
    scalar 0xE000 "ok", scalar 0x10FFFF "ok", scalar 0x110000 "core.check.call",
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
  let family (linear : Bool) : TraitDecl :=
    { name := "Family", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Out"]
      maybeLinearAssocs := if linear then ["Out"] else [] }
  let out : Ty := .assoc "Family" "Out" [.param "T"] [] []
  let projection (name : String) (linear : Bool) (expect : String) : TraitCase :=
    let sig := { ignoreSig false out with typeParams := [{ name := "T", bounds := ["Family"] }] }
    { drop name sig (ignoreBody out) expect with traits := [family linear] }
  let implementation (name : String) (linear : Bool) (expect : String) : TraitCase :=
    { name, traits := [family linear], sig := concreteSig, body := getOf pair "p", expect
      structs := [{ name := "Ticket", fields := [("id", u8)], linear := true }]
      impls := [flagImpl, { ty := pair, trait := "Family", witness := star, assocTys := [("Out", .named "Ticket" [] [] [])] }] }
  let bounded := { family false with assocBounds := [("Out", "Flag")] }
  let supply (name : String) (value : Ty) (expect : String)
      (evs : List (String × List Ev) := [("Out", [flagEv value])]) : TraitCase :=
    { name, traits := [bounded], sig := concreteSig, body := getOf pair "p", expect
      fns := [("pair_get", pairGetSig)], bodies := [("pair_get", pairGetBody)]
      impls := [flagImpl, { ty := .bool, trait := "Family", witness := star, assocTys := [("Out", value)]
                            assocEvidence := evs }] }
  -- `trait Holder { type Part; fn pass(&self, x: <Self::Part as Flag>::Out)
  -- -> <Self::Part as Flag>::Out where Self::Part: Flag { x } }`, whose
  -- member takes each projection as a hidden type parameter, and
  -- `impl Holder for bool { type Part = Pair; fn pass(&self, x: bool) .. }`:
  -- what the override's types are is told by the evidence for `Pair: Flag`.
  let nested (name : String) (evs : List (String × List (String × Ev))) (expect : String)
      (result : Ty := .bool) : TraitCase :=
    let passSig (ps : List TyParam) (self out : Ty) : Sig :=
      { typeParams := ps, params := [("self", .shr, self), ("x", .val, out)], ret := .owned out }
    let hidden : List TyParam := [{ name := "$where0" }, { name := "$where1" }]
    let asked : List TyParam :=
      [{ name := "$where0", bounds := [{ trait := "Flag", bindings := [("Out", .param "$where1")] }] },
       { name := "$where1" }]
    let self : TyParam :=
      { name := "Self", maybeLinear := true
        bounds := [{ trait := "Holder", bindings := [("Part", .param "$where0")] }] }
    { name, sig := concreteSig, body := getOf pair "p", expect
      traits := [{ name := "Holder", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Part"]
                   members := [("pass", passSig asked (.param "Self") (.param "$where1"))]
                   defaults := [("pass", "dflt_pass")] }]
      fns := [("pair_get", pairGetSig), ("dflt_pass", passSig (self :: asked) (.param "Self") (.param "$where1")),
        ("bool_pass", passSig hidden .bool result)]
      bodies := [("pair_get", pairGetBody), ("dflt_pass", .ret (.move (loc "x")) []),
        ("bool_pass", .ret (.copy (loc "x")) [])]
      impls := [flagImpl, { name := "holder_bool", ty := .bool, trait := "Holder", witness := star
                            assocTys := [("Part", pair)], members := [("pass", "bool_pass")]
                            memberEvidence := evs }] }
  let useOut (name : String) (familyDecl : TraitDecl) (expect : String) : TraitCase :=
    { name, traits := [familyDecl], impls := [], expect
      sig := { boundSig ["Family"] with params := [("x", .val, .bool)] }
      fns := [("fixed", { boundSig ["Flag"] with params := [("x", .val, .bool)] })]
      bodies := [("fixed", retBool true)], body := fixedCall out (.bound out 0 []) }
  -- `fn main<T: Family>(x: &T::Out) -> bool { Flag::get<T::Out>(&x) }`:
  -- an abstract receiver that is an associated type dispatches by the
  -- bound its trait declares on it.
  let callOut (name : String) (familyDecl : TraitDecl) (expect : String) : TraitCase :=
    { name, traits := [familyDecl], expect
      sig := { boundSig ["Family"] with params := [("x", .shr, out)] }, body := getOf out "x" (.bound out 0 []) }
  -- `fn main<T: Family>(x: &T::Out) -> T::Out { copy x }` (`gen.assoc.copy`)
  let copyOut (name : String) (familyDecl : TraitDecl) (expect : String) : TraitCase :=
    { name, traits := [familyDecl], expect
      sig := { typeParams := [{ name := "T", bounds := ["Family"] }], params := [("x", .shr, out)], ret := .owned out }
      body := .ret (.copy (loc "x")) [] }
  let copying := { family false with copyAssocs := ["Out"] }
  let supplyCopy (name : String) (value : Ty) (expect : String) : TraitCase :=
    { name, traits := [copying], sig := concreteSig, body := getOf pair "p", expect
      structs := [{ name := "Ticket", fields := [("id", u8)] }]
      impls := [flagImpl, { ty := .bool, trait := "Family", witness := star, assocTys := [("Out", value)] }] }
  [ copyOut "a projected type declared Copy is copied" copying "ok",
    copyOut "a projected type not declared Copy is not copied" (family false) "core.check.copy",
    supplyCopy "an associated value declared Copy that is Copy" .bool "ok",
    supplyCopy "an associated value declared Copy that is not" (.named "Ticket" [] [] []) "core.check.trait",
    callOut "a member called at a projected type carrying its bound" bounded "ok",
    callOut "a member called at a projected type with no declared bound" (family false) "core.check.evidence",
    supply "an associated value meeting its bound" pair "ok",
    supply "an associated value missing its bound" u8 "core.check.evidence",
    supply "an associated value with no evidence for its bound" pair "core.check.evidence" [],
    supply "an associated value whose evidence proves another trait" pair "core.check.evidence"
      [("Out", [.impl "strict_pair" [] [] []])],
    nested "an override at the types its evidence gives" [("pass", [("$where1", flagEv pair)])] "ok",
    nested "an override with no evidence for a projection it names" [] "core.check.trait",
    nested "an override whose evidence is for another trait" [("pass", [("$where1", .impl "holder_bool" [] [] [])])] "core.check.evidence",
    nested "an override at a type its evidence does not give" [("pass", [("$where1", flagEv pair)])] "core.check.trait"
      (result := u8),
    useOut "a projected type carrying its bound" bounded "ok",
    useOut "a projected type with no declared bound" (family false) "core.check.evidence",
    projection "a default Discard projection dropped" false "ok",
    -- `fn main<T: Family>(x: T::Out) {}`: a Copy projection is plain,
    -- so it ends with no drop (`gen.assoc.copy`, `core.ctx`)
    { drop "a projected value declared Copy left at the return"
        { ignoreSig false out with typeParams := [{ name := "T", bounds := ["Family"] }] }
        (ignoreBody out (drops := false)) "ok" with
      traits := [{ family false with copyAssocs := ["Out"] }] },
    { drop "a projected value not declared Copy left at the return"
        { ignoreSig false out with typeParams := [{ name := "T", bounds := ["Family"] }] }
        (ignoreBody out (drops := false)) "core.check.return" with
      traits := [family false] },
    projection "a potentially linear projection dropped" true "core.ctx.drop",
    implementation "a linear associated value without permission" false "core.check.trait",
    implementation "a linear associated value with explicit opt out" true "ok",
    drop "a value of a type parameter dropped" (ignoreSig false) (ignoreBody) "ok",
    drop "a value of a type parameter left whole at the return" (ignoreSig false)
      (ignoreBody (drops := false)) "core.check.return",
    drop "a value of a ?Discard type parameter dropped" (ignoreSig true) (ignoreBody) "core.ctx.drop",
    drop "a value of a plain type dropped" (ignoreSig false u8) (ignoreBody u8) "core.ctx.drop",
    drop "a drop with a bound on its parameter" (ignoreSig false) (ignoreBody) "core.check.prim"
      (prim := { dropPrimSig with typeParams := [{ name := "T", bounds := ["Flag"] }] }),
    wrapper "a type with a Drop implementation holding a !Discard field dropped" true "ok",
    wrapper "a drop that leaves a !Discard field" true "core.check.drop-def" (takes := false),
    wrapper "a type with no Drop implementation holding a !Discard field dropped" false "core.ctx.drop" ] ++
  openedDrops
where
  /-- `#[derive(!Discard)] struct Ticket { id: u8 }` inside `struct Auto { t:
  Ticket }`, with or without `impl Drop for Auto`: a type whose `drop` asks for
  nothing and gives nothing is `Discard` (`values.drop.discard`), so
  `drop<Auto>` exists. That `drop` deals with the ticket itself
  (`values.drop.fields`). -/
  wrapper (name : String) (hasDrop : Bool) (expect : String) (takes := true) : TraitCase :=
    let auto : Ty := .named "Auto" [] [] []
    let ticket : StructDecl := { name := "Ticket", fields := [("id", u8)], linear := true }
    let autoDecl : StructDecl :=
      { name := "Auto", fields := [("t", .named "Ticket" [] [] [])], drop := if hasDrop then some "auto_drop" else none }
    let autoDrop : Sig := { params := [("self", .mut, auto)], ret := .owned (.tuple []), dropDef := true }
    let done : S := .ret (.const .unit) []
    let autoBody : S := if takes then .unpack (loc "self") (.destruct (.field (loc "self") "t") done) else done
    { name, structs := [ticket, autoDecl]
      fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)] ++ (if hasDrop then [("auto_drop", autoDrop)] else [])
      bodies := [("pair_get", pairGetBody)] ++ (if hasDrop then [("auto_drop", autoBody)] else [])
      sig := { params := [("x", .val, auto)], ret := .owned (.tuple []) }, body := ignoreBody auto, expect }

  /-- `struct Key { id: u8 }`, which is not plain, inside `struct Guard {
  key: Key, on: bool }`, with or without `impl Drop for Guard`, and `struct
  Box { guard: Guard }`. A `Guard` whose `key` is moved out does not end if
  it has a `drop`, which would be skipped (`values.open.owned`), except as
  the `self` of that `drop` (`core.check.drop-def`). -/
  openedDrops : List TraitCase :=
    let key : Ty := .named "Key" [] [] []
    let guard : Ty := .named "Guard" [] [] []
    let box : Ty := .named "Box" [] [] []
    let x := loc "x"
    let keyOf (p : Place KTm KTy) : Place KTm KTy := .field p "key"
    let dropAt (T : Ty) (p : Place KTm KTy) (rest : S) : S :=
      .var "u" (.tuple []) (.assign (loc "u")
        (.call { callee := .fn "drop", types := [T] } [.val (.move p)] [] [] []) (.endE "u" rest))
    let guardDrop : Sig := { params := [("self", .mut, guard)], ret := .owned (.tuple []), dropDef := true }
    let case_ (name : String) (T R : Ty) (body : S) (expect : String) (hasDrop := true)
        (dropBody : S := .unpack (loc "self") (dropAt key (keyOf (loc "self")) (.ret (.const .unit) []))) : TraitCase :=
      { name
        structs := [{ name := "Key", fields := [("id", u8)] },
          { name := "Guard", fields := [("key", key), ("on", .bool)], drop := if hasDrop then some "guard_drop" else none },
          { name := "Box", fields := [("guard", guard)] }]
        fns := [("pair_get", pairGetSig), ("drop", dropPrimSig)] ++ (if hasDrop then [("guard_drop", guardDrop)] else [])
        bodies := [("pair_get", pairGetBody)] ++ (if hasDrop then [("guard_drop", dropBody)] else [])
        sig := { params := [("x", .val, T)], ret := .owned R }, body, expect }
    let takeKey : S := .unpack x (.ret (.move (keyOf x)) [])
    let thenKey (rest : S) : S :=
      .unpack x (.var "k" key (.assign (loc "k") (.use (.move (keyOf x))) rest))
    let retKey : S := .ret (.move (loc "k")) []
    [ case_ "a field moved out of a type with no Drop implementation" guard key takeKey "ok" (hasDrop := false),
      case_ "a field moved out of a type with a Drop implementation" guard key takeKey "core.check.return",
      case_ "a type with a Drop implementation taken apart" guard key
        (.destruct x (.ret (.move (keyOf x)) [])) "core.check.return",
      case_ "a type with a Drop implementation ended without a field" guard key
        (thenKey (.endE "x" retKey)) "core.check.end",
      case_ "a type with a Drop implementation cleared without a field" guard key
        (thenKey (.clear x retKey)) "core.check.clear",
      case_ "a field moved out of a value inside another" box key
        (.unpack x (.unpack (.field x "guard") (.ret (.move (keyOf (.field x "guard"))) []))) "core.check.return",
      case_ "a field moved out and put back before the drop" guard (.tuple [])
        (thenKey (.assign (keyOf x) (.use (.move (loc "k")))
          (.pack x [] (dropAt guard x (.ret (.const .unit) []))))) "ok",
      case_ "a drop that leaves every field in place" guard (.tuple []) (dropAt guard x (.ret (.const .unit) [])) "ok"
        (dropBody := .ret (.const .unit) []) ]

/-- Consuming arms (RFC 0034, `core.check.case`): `enum GOpt<T> { None,
Some(T) }` dropped by a `case` whose every arm has a binder list, and
and the linear `enum Ticket { Seat(bool) }`. -/
def consumeCases : List TraitCase :=
  let gopt : Ty := .named "GOpt" [.param "T"] [] []
  let goptDecl : EnumDecl :=
    { name := "GOpt", typeParams := [{ name := "T" }], variants := [("None", []), ("Some", [.param "T"])] }
  let ticket : EnumDecl := { name := "Ticket", linear := true, variants := [("Seat", [.bool])] }
  let ticketSig : Sig := { params := [("o", .val, .named "Ticket" [] [] [])], ret := .owned (.tuple []) }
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
  [ case_ "empty case eliminates never" (sinkSig .never)
      (.case (.move (loc "o")) "h" []) "ok" [],
    case_ "empty case borrows never" { params := [("o", .shr, .never)], ret := .owned .bool }
      (.casePlace false (loc "o") "h" []) "ok" [],
    case_ "empty case cannot eliminate bool" (sinkSig .bool)
      (.case (.copy (loc "o")) "h" []) "core.check.case" [],
    case_ "empty case cannot borrow an inhabited enum" genericSig
      (.casePlace false (loc "o") "h" []) "core.check.case" [goptDecl],
    case_ "a generic enum dropped by consuming arms" genericSig (dropO (some []) (some ["x"])) "ok" [goptDecl],
    case_ "a generic enum left whole in an arm that binds nothing" genericSig (dropO none (some ["x"]))
      "core.check.join" [goptDecl],
    case_ "a binder list longer than the payload" genericSig (dropO (some ["y"]) (some ["x"]))
      "core.check.case" [goptDecl],
    case_ "discarding a linear enum with ordinary payload" ticketSig unit "core.check.return" [ticket],
    case_ "borrowing a linear enum leaves it live" ticketSig
      (.casePlace false (loc "o") "h" [("Seat", unit)]) "core.check.return" [ticket],
    case_ "consuming a linear enum with ordinary payload" ticketSig
      (.case (.move (loc "o")) "h" [("Seat", some ["x"], .endE "x" unit)]) "ok" [ticket],
    case_ "a linear enum cannot claim plain cleanup" ticketSig unit
      "core.check.drop-def" [{ ticket with plain := true }] ]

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
  let twoOf (u : Ty) : Ty := .named "Two" [u] [] []
  [ case_ "a type parameter bounded Copy" T [{ name := "T", copy := true }] "ok",
    case_ "a type parameter not bounded Copy" T [{ name := "T" }] "core.check.copy",
    case_ "a tuple of Copy types" (.tuple [.bool, u8]) [] "ok",
    case_ "a struct declared Copy at a Copy argument" (twoOf u8) [] "ok" [two true],
    case_ "a struct declared Copy at a Copy type parameter" (twoOf T) [{ name := "T", copy := true }] "ok"
      [two true],
    case_ "a struct declared Copy at a type parameter not bounded Copy" (twoOf T) [{ name := "T" }]
      "core.check.copy" [two true],
    case_ "a struct not declared Copy" (twoOf u8) [] "core.check.copy" [two false],
    case_ "a struct declared Copy with a logical field" (.named "Noted" [] [] []) [] "ok"
      [{ name := "Noted", fields := [("a", u8), ("n", .logical (.ty (c "Nat")) .plain)], plain := true, copy := true }],
    case_ "a struct declared Copy and with cleanup" (twoOf u8) [] "core.check.copy" [two true (plain := false)],
    case_ "a struct declared Copy and !Discard" (twoOf u8) [] "core.check.copy" [two true (linear := true)],
    case_ "a type parameter bounded Copy and ?Discard" T [{ name := "T", copy := true, maybeLinear := true }]
      "core.check.copy" ]

/-- What a type argument has to be (`core.check.instance`), and which types
have `Send` (`types.class.send`): `struct OneThread {}` has none, nor has a
type that reaches it. `Stay` is a struct that holds one. -/
def classCases : List TraitCase :=
  let T : Ty := .param "T"
  let one : Ty := .named "OneThread" [] [] []
  let stay : Ty := .named "Stay" [] [] []
  let s1 (n : String) (T : Ty) : Ty := .named n [T] [] []
  let tok : Ty := .named "Tok" [] [] []
  let linTok : Ty := .named "LinTok" [] [] []
  let ps : List TyParam := [{ name := "T" }]
  let structs : List StructDecl :=
    [ { name := "OneThread", fields := [], plain := true, copy := true },
      { name := "Stay", fields := [("v", .bool), ("_one", one)], plain := true },
      { name := "Hold", typeParams := ps, fields := [("v", T)], plain := true },
      { name := "Behind", typeParams := ps, fields := [("p", .ptr T)], plain := true },
      -- a permission is over its type arguments
      { name := "Claim", typeParams := ps, fields := [], plain := true, phantom := true },
      -- `struct List<T> { v: T, next: Ptr<List<T>> }`, and one that names
      -- itself at ever larger arguments
      { name := "List", typeParams := ps, fields := [("v", T), ("next", .ptr (s1 "List" T))], plain := true },
      { name := "Grow", typeParams := ps, fields := [("v", T), ("next", .ptr (s1 "Grow" (.tuple [T, T])))], plain := true },
      -- `struct OutOf<T: Give> { v: T::Out }`
      { name := "OutOf", typeParams := [{ name := "T", bounds := ["Give"] }], fields := [("v", .assoc "Give" "Out" [T] [] [.bound T 0 []])], plain := true } ]
  -- `trait Give: ?Send { type Out: ?Send; fn get(x: &Self) -> bool; }`
  let give : TraitDecl :=
    { name := "Give", maybeLocal := true, interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Out"]
      maybeLocalAssocs := ["Out"]
      members := [("get", { params := [("x", .shr, .param "Self")], ret := .owned .bool })] }
  let gives (J : Ty) : Impl :=
    { name := "give_pair", ty := pair, trait := "Give", witness := star, assocTys := [("Out", J)], members := [("get", "pair_get")] }
  let outOfPair : Ty := .named "OutOf" [pair] [] [.impl "give_pair" [] [] []]
  -- `impl<T> Give for Hold<T> { type Out = Ptr<OutOf<Hold<(T, T)>>>; }`,
  -- whose look-up goes on without end
  let holds (A : Ty) : Ty := .named "OutOf" [s1 "Hold" A] [] [.impl "give_grow" [A] [] []]
  let grows : Impl :=
    { name := "give_grow", typeParams := ps, ty := s1 "Hold" T, trait := "Give", witness := star
      assocTys := [("Out", .ptr (holds (.tuple [T, T])))], members := [("get", "hold_get")] }
  let enums : List EnumDecl :=
    [{ name := "Maybe", typeParams := ps, variants := [("No", []), ("Yes", [T])], plain := true }]
  -- `x`, copied where its type is `Copy`
  let take (A : Ty) : Operand KTm KTy := match A with
    | .bool | .ptr _ | .fnPtr .. | .any .. => .copy (loc "x")
    | _ => .move (loc "x")
  let keepSig (q : TyParam) : Sig :=
    { typeParams := [q], params := [("x", .val, T)], ret := .owned T }
  -- `fn keep<T: ..>(x: T) -> T { x }  fn main<..>(x: A) -> A { keep(x) }`
  let at_ (name : String) (q : TyParam) (A : Ty) (expect : String) (scope : List TyParam := [])
      (oneThread : Option String := some "OneThread") (ev : List Ev := [])
      (impls : List Impl := [flagImpl]) (marked := ["Out"]) : TraitCase :=
    { name, structs, enums, oneThread, impls, traits := [{ give with maybeLocalAssocs := marked }]
      fns := [("pair_get", pairGetSig), ("keep", keepSig q),
        ("hold_get", { typeParams := ps, params := [("x", .shr, s1 "Hold" T)], ret := .owned .bool })]
      bodies := [("pair_get", pairGetBody), ("hold_get", retBool true), ("keep", .ret (if q.copy then .copy (loc "x") else .move (loc "x")) [])]
      sig := { typeParams := scope, params := [("x", .val, A)], ret := .owned A }
      body := .var "r" A (.assign (loc "r")
        (.call { callee := .fn "keep", types := [A], evidence := ev } [.val (take A)] [] [] [])
        (.ret (match take A with | .copy _ => .copy (loc "r") | _ => .move (loc "r")) [])), expect }
  let send : TyParam := { name := "T" }
  let lent : TyParam := { name := "T", maybeLocal := true }
  -- `T::Out` of a `T: ?Send + Give`
  let giver : TyParam := { lent with bounds := ["Give"] }
  let outOfT : Ty := .assoc "Give" "Out" [T] [] [.bound T 0 []]
  let no := "core.check.instance"
  -- `trait Work<P> { type Job; }  impl Work<A> for S { type Job = J; }`
  let work (name : String) (mark : TraitDecl → TraitDecl) (S A J : Ty) (expect : String)
      (scope : List TyParam := []) : TraitCase :=
    { name, structs, enums, oneThread := some "OneThread"
      traits := [mark { name := "Work", params := ["P"], assocs := ["Job"], interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)) }]
      impls := [flagImpl, { name := "work", typeParams := scope, ty := S, trait := "Work", args := [A], witness := star, assocTys := [("Job", J)] }]
      sig := callerSig, body := retBool true, expect }
  -- `Any<|S| Ptr<S>>` made of a pointer to a `C`
  let any_ (marks : BinderMarks) : Ty := .any [([], marks)] [] (.ptr (.param (anyBinder 0 0)))
  let make (name : String) (marks : BinderMarks) (C : Ty) (expect : String) : TraitCase :=
    { name, structs, enums, oneThread := some "OneThread"
      sig := { params := [("x", .val, .ptr C)], ret := .owned (any_ marks) }
      body := .var "a" (any_ marks) (.assign (loc "a") (.anyMk (any_ marks) [C] [] [] (.copy (loc "x")))
        (.ret (.copy (loc "a")) [])), expect }
  -- `impl<T> Give for Hold<T>`, called at `Hold<A>`
  let through (name : String) (A : Ty) (expect : String) (mark : TyParam := { name := "T" }) : TraitCase :=
    -- the struct takes any type, so that only the evidence can be wrong
    let structs := structs.map fun d =>
      if d.name == "Hold" then { d with typeParams := [{ name := "T", maybeLinear := true, maybeLocal := true }] } else d
    { name, structs, enums, oneThread := some "OneThread", traits := [give]
      impls := [flagImpl, { name := "give_hold", typeParams := [mark], ty := s1 "Hold" T, trait := "Give", witness := star
                            assocTys := [("Out", .bool)], members := [("get", "hold_get")] }]
      fns := [("pair_get", pairGetSig),
        ("hold_get", { typeParams := [mark], params := [("x", .shr, s1 "Hold" T)], ret := .owned .bool })]
      bodies := [("pair_get", pairGetBody), ("hold_get", retBool true)]
      sig := { params := [("p", .shr, s1 "Hold" A)], ret := .owned .bool }
      body := .var "r" .bool (.assign (loc "r")
        (.call { callee := .member "Give" [s1 "Hold" A] "get", evidence := [.impl "give_hold" [A] [] []] } [.shr (loc "p")] [] [] [])
        (.ret (.copy (loc "r")) [])), expect }
  -- `trait Last { fn last(self) -> Self { self } }`, whose default may ask
  -- more of `Self` (`where Self: ..`), called at `A`
  let ends (name : String) (mark : TyParam) (A : Ty) (expect : String) (local_ := true) : TraitCase :=
    let own : Bound := "Last"
    let self : TyParam := { mark with name := "Self", bounds := [own] }
    let sig (ps : List TyParam) : Sig := { typeParams := ps, params := [("x", .val, .param "Self")], ret := .owned (.param "Self") }
    { name, structs, oneThread := some "OneThread"
      traits := [{ name := "Last", maybeLocal := local_, interface := .lam (.sort 1) boolTy
                   members := [("last", sig [])], defaults := [("last", "dflt_last")] }]
      impls := [flagImpl, { name := "last_it", ty := A, trait := "Last", witness := star }]
      fns := [("pair_get", pairGetSig), ("dflt_last", sig [self])]
      bodies := [("pair_get", pairGetBody), ("dflt_last", .ret (if mark.copy then .copy (loc "x") else .move (loc "x")) [])]
      sig := { params := [("x", .val, A)], ret := .owned A }
      body := .var "r" A (.assign (loc "r")
        (.call { callee := .member "Last" [A] "last", evidence := [.impl "last_it" [] [] []] } [.val (take A)] [] [] [])
        (.ret (match take A with | .copy _ => .copy (loc "r") | _ => .move (loc "r")) [])), expect }
  let any : TyParam := { name := "T", maybeLinear := true, maybeLocal := true }
  let copied : TyParam := { name := "T", copy := true }
  -- `impl<T> Give for Loose<T> { type Out = bool; }`, for no `T` that is linear
  let loosely : Impl :=
    { name := "give_loose", typeParams := ps, ty := s1 "Loose" T, trait := "Give", witness := star
      assocTys := [("Out", .bool)], members := [("get", "loose_get")] }
  let outOfLoose (A : Ty) : Ty := .named "OutOf" [s1 "Loose" A] [] [.impl "give_loose" [A] [] []]
  -- `struct Twice<T: Copy> { v: T }` and `struct Loose<T: ?Discard> { v: T }`
  let bounded : List StructDecl :=
    [ { name := "Twice", typeParams := [copied], fields := [("v", T)], plain := true },
      { name := "Loose", typeParams := [{ name := "T", maybeLinear := true }], fields := [("v", T)], plain := true } ]
  let within (name : String) (A : Ty) (expect : String) (scope : List TyParam := []) : TraitCase :=
    let t := at_ name any A expect scope
    { t with structs := t.structs ++ bounded }
  let met (name : String) (A : Ty) (expect : String) : TraitCase :=
    let t := at_ name any (outOfLoose A) expect (impls := [flagImpl, loosely])
    { t with structs := t.structs ++ bounded
             fns := t.fns ++ [("loose_get", { typeParams := ps, params := [("x", .shr, s1 "Loose" T)], ret := .owned .bool })]
             bodies := t.bodies ++ [("loose_get", retBool true)] }
  -- `fn main() -> bool { let x: A; true }`
  let local_ (name : String) (A : Ty) (expect : String) : TraitCase :=
    { name, structs := structs ++ bounded, enums, oneThread := some "OneThread"
      sig := callerSig, body := .var "x" A (retBool true), expect }
  -- `trait Keep { fn keep(x: &Hold<Self>) -> bool where Self: Discard { true } }`,
  -- where the default says what the member asks of `Self`
  let keeps (name : String) (default : Option Bool) (expect : String) : TraitCase :=
    let S : Ty := .param "Self"
    let params : List (String × Mode × Ty) := [("x", .shr, s1 "Hold" S)]
    let self (maybeLinear : Bool) : TyParam := { name := "Self", bounds := ["Keep"], maybeLinear }
    { name, structs, enums, oneThread := some "OneThread", impls := [], sig := callerSig, body := retBool true, expect
      traits := [{ name := "Keep", interface := .lam (.sort 1) boolTy, members := [("keep", { params, ret := .owned .bool })]
                   defaults := if default.isSome then [("keep", "dflt_keep")] else [] }]
      fns := default.toList.map fun l => ("dflt_keep", { typeParams := [self l], params, ret := .owned .bool })
      bodies := default.toList.map fun _ => ("dflt_keep", retBool true) }
  -- `Any<|S| Ptr<D<S>>>`
  let anyOf (D : String) (marks : BinderMarks) : Ty := .any [([], marks)] [] (.ptr (s1 D (.param (anyBinder 0 0))))
  [ within "a struct's Copy parameter at a Copy type" (s1 "Twice" .bool) "ok",
    within "a struct's Copy parameter at a type that isn't Copy" (s1 "Twice" tok) no,
    within "a struct's Copy parameter at a linear type" (s1 "Twice" linTok) no,
    within "a struct's Copy parameter at a type parameter that isn't Copy" (s1 "Twice" T) no [send],
    within "a struct's Copy parameter at a Copy type parameter" (s1 "Twice" T) "ok" [copied],
    within "a struct's parameter at a linear type" (s1 "Hold" linTok) no,
    within "a struct's parameter marked ?Discard at a linear type" (s1 "Loose" linTok) "ok",
    within "a struct's parameter at a type without Send" (s1 "Hold" stay) no,
    within "an enum's parameter at a linear type" (s1 "Maybe" linTok) no,
    within "a pointer to a struct whose argument isn't Copy" (.ptr (s1 "Twice" tok)) no,
    within "a tuple with a struct whose argument isn't Copy" (.tuple [.bool, s1 "Twice" tok]) no,
    within "a struct's argument whose own argument isn't Copy" (s1 "Loose" (s1 "Twice" tok)) no,
    met "a struct's bound met by an implementation for types with Discard" .bool "ok",
    met "a struct's bound met by an implementation at a linear type" linTok no,
    within "a hidden type that isn't Copy as a struct's argument" (anyOf "Twice" {}) no,
    local_ "a hidden type as a struct's argument" (anyOf "Behind" {}) "ok",
    within "a hidden type that may be linear as a struct's argument" (anyOf "Hold" { maybeLinear := true }) no,
    local_ "a variable of a struct whose argument is Copy" (s1 "Twice" .bool) "ok",
    local_ "a variable of a struct whose argument isn't Copy" (s1 "Twice" tok) no,
    { local_ "a second variable, of a struct whose argument isn't Copy" (s1 "Twice" tok) no with
      body := .var "y" .bool (.var "x" (s1 "Twice" tok) (retBool true)) },
    keeps "a member's struct at Self, whose default asks Self for Discard" (some false) "ok",
    keeps "a member's struct at Self, whose default asks nothing of Self" (some true) no,
    keeps "a member's struct at Self, with no default" none no,
    at_ "a type parameter at a type with Send" send .bool "ok",
    at_ "a type parameter at OneThread" send one no,
    at_ "a type parameter at a struct that holds a OneThread" send stay no,
    at_ "a type parameter marked ?Send at a struct that holds a OneThread" lent stay "ok",
    at_ "no struct is the language item" send stay "ok" (oneThread := none),
    at_ "a struct's type argument without Send" send (s1 "Hold" stay) no,
    at_ "a struct's type argument with Send" send (s1 "Hold" .bool) "ok",
    at_ "a pointer to a type without Send" send (.ptr stay) no,
    at_ "a pointer in a field, to a type without Send" send (s1 "Behind" stay) no,
    at_ "a tuple with a component without Send" send (.tuple [.bool, stay]) no,
    at_ "an array of a type without Send" send (.array stay (.lit 2)) no,
    at_ "an enum's payload without Send" send (s1 "Maybe" stay) no,
    at_ "an enum's payload with Send" send (s1 "Maybe" .bool) "ok",
    at_ "a function pointer names a type without Send" send (.fnPtr [.val] [stay] stay) "ok",
    at_ "a permission over a type without Send" send (s1 "Claim" stay) no,
    at_ "a permission over a type with Send" send (s1 "Claim" .bool) "ok",
    at_ "a recursive type at a type with Send" send (s1 "List" .bool) "ok",
    at_ "a recursive type at a type without Send" send (s1 "List" stay) no,
    at_ "a type that names itself at ever larger types, with Send" send (s1 "Grow" .bool) "ok",
    at_ "a type that names itself at ever larger types, without Send" send (s1 "Grow" stay) no,
    at_ "a field of an associated type with Send" send outOfPair "ok" (impls := [flagImpl, gives .bool]),
    at_ "a field of an associated type without Send" send outOfPair no (impls := [flagImpl, gives stay]),
    at_ "an associated type whose look-up goes on without end" send (holds .bool) no (impls := [flagImpl, grows]),
    at_ "an associated type whose look-up goes on without end, for a parameter marked ?Send" lent (holds .bool) "ok" (impls := [flagImpl, grows]),
    at_ "an associated type of a type parameter" send outOfT "ok" [giver] (marked := []),
    at_ "an associated type of a type parameter, marked ?Send" send outOfT no [giver],
    at_ "an associated type of a type parameter marked ?Send, for one that is too" lent outOfT "ok" [giver],
    at_ "a type parameter in scope, unmarked" send T "ok" [send],
    at_ "a type parameter in scope, marked ?Send" send T no [lent],
    at_ "a type parameter in scope marked ?Send, for one that is too" lent T "ok" [lent],
    at_ "a Copy-bounded parameter at a type that isn't Copy" { name := "T", copy := true } tok no,
    at_ "a Copy-bounded parameter at a Copy type" { name := "T", copy := true } .bool "ok",
    at_ "a Copy-bounded parameter at OneThread" { name := "T", copy := true } one no,
    at_ "a Copy-bounded parameter at a parameter that isn't" { name := "T", copy := true } T no [send],
    at_ "a type parameter at a linear type" send linTok no,
    at_ "a type parameter marked ?Discard at a linear type" { name := "T", maybeLinear := true } linTok "ok",
    at_ "a type parameter at a parameter marked ?Discard" send T no [{ name := "T", maybeLinear := true }],
    through "implementation evidence at a type with Send" .bool "ok",
    through "implementation evidence at a type without Send" stay "core.check.evidence",
    through "implementation evidence at a type without Send, for a parameter marked ?Send" stay "ok" lent,
    through "implementation evidence at a linear type" linTok "core.check.evidence",
    work "a trait for types with Send" id .bool .bool .bool "ok",
    work "a trait implemented for a type without Send" id stay .bool .bool "core.check.trait",
    work "a trait marked ?Send, for a type without it" ({ · with maybeLocal := true }) stay .bool .bool "ok",
    work "a trait argument without Send" id .bool stay .bool "core.check.trait",
    work "a trait argument without Send, for a parameter marked ?Send" ({ · with maybeLocalParams := ["P"] }) .bool stay .bool "ok",
    work "a linear trait argument" id .bool linTok .bool "core.check.trait",
    work "a linear trait argument, for a parameter marked ?Discard" ({ · with maybeLinearParams := ["P"] }) .bool linTok .bool "ok",
    work "an associated type without Send" id .bool .bool stay "core.check.trait",
    work "an associated type without Send, marked ?Send" ({ · with maybeLocalAssocs := ["Job"] }) .bool .bool stay "ok",
    work "a mark for an associated type the trait lacks" ({ · with maybeLocalAssocs := ["Jab"] }) .bool .bool .bool "core.check.trait",
    work "a mark for a type parameter the trait lacks" ({ · with maybeLocalParams := ["Q"] }) .bool .bool .bool "core.check.trait",
    ends "a default at a linear type" any linTok "ok",
    ends "a default that asks for Discard, at a type with it" { any with maybeLinear := false } tok "ok",
    ends "a default that asks for Discard, at a linear type" { any with maybeLinear := false } linTok "core.check.evidence",
    ends "a default that asks for Send, at a type with it" { any with maybeLocal := false } .bool "ok",
    ends "a default that asks for Send, at a type without it" { any with maybeLocal := false } stay "core.check.evidence",
    ends "a default that asks for Copy, at a Copy type" { any with maybeLinear := false, copy := true } .bool "ok",
    ends "a default that asks for Copy, at a type that isn't" { any with maybeLinear := false, copy := true } tok "core.check.evidence",
    ends "a default that asks for less than its trait" any .bool "core.check.trait" (local_ := false),
    make "a trait value's witness with Send" {} .bool "ok",
    make "a trait value's witness without Send" {} stay "core.any.construct",
    make "a trait value's witness without Send, for a binder marked ?Send" { maybeLocal := true } stay "ok",
    make "a linear trait value's witness" {} linTok "core.any.construct",
    at_ "a trait value that hides a type with Send" send (any_ {}) "ok",
    at_ "a trait value that may hide a type without Send" send (any_ { maybeLocal := true }) no ]

/-- A value is built only of a type whose arguments have the classes that its
declaration asks for (`core.check.instance`) also in a union, in a struct
built in parts and in a static's datum: `struct Keep<T: ..> { v: T }`, and an
enum and a union with one. -/
def appliedCases : List TraitCase :=
  let T : Ty := .param "T"
  let at_ (n : String) (A : Ty) : Ty := .named n [A] [] []
  let one : Ty := .named "OneThread" [] [] []
  let once : Ty := .named "Once" [] [] []
  let linTok : Ty := .named "LinTok" [] [] []
  let plain : TyParam := { name := "T" }
  let copy : TyParam := { name := "T", copy := true }
  let any : TyParam := { name := "T", maybeLinear := true, maybeLocal := true }
  let phantom : TyParam := { name := "T", phantom := true }
  let no := "core.check.instance"
  -- `fn main<..>(x: A) -> N<A>`, which builds the value in one of these ways
  let literal (T : Ty) (x : Operand KTm KTy) : S := .assign (loc "r") (.struct T [("v", x)] []) (.ret (.move (loc "r")) [])
  let parts (_ : Ty) (x : Operand KTm KTy) : S :=
    .unpack (loc "r") (.assign (.field (loc "r") "v") (.use x) (.pack (loc "r") [] (.ret (.move (loc "r")) [])))
  let variant (T : Ty) (x : Operand KTm KTy) : S := .assign (loc "r") (.variant T "Yes" [x] []) (.ret (.move (loc "r")) [])
  let decls (q : TyParam) : List StructDecl × List EnumDecl :=
    ([ { name := "OneThread", fields := [], plain := true, copy := true },
       { name := "Once", fields := [("v", .bool)], plain := true },
       { name := "Keep", typeParams := [q], fields := [("v", T)], plain := true } ],
     [ { name := "May", typeParams := [q], variants := [("No", []), ("Yes", [T])], plain := true },
       { name := "Either", typeParams := [q], variants := [("No", [.bool]), ("Yes", [T])], plain := true, union := true } ])
  let build (name : String) (q : TyParam) (n : String) (way : Ty → Operand KTm KTy → S) (A : Ty) (expect : String)
      (scope : List TyParam := []) : TraitCase :=
    let x := if A matches .bool | .named "OneThread" .. || scope.any (·.copy) then .copy (loc "x") else .move (loc "x")
    { name, structs := (decls q).1, enums := (decls q).2, oneThread := some "OneThread"
      sig := { typeParams := scope, params := [("x", .val, A)], ret := .owned (at_ n A) }
      body := .var "r" (at_ n A) (way (at_ n A) x), expect }
  -- `static S: Keep<Once> = Keep { v: Once { v: true } }`
  let static_ (name : String) (q : TyParam) (n : String) (init : Datum) (expect : String) : TraitCase :=
    { name, structs := (decls q).1, enums := (decls q).2, sig := callerSig, body := retBool true
      statics := [{ name := "KEPT", ty := at_ n once, init }], expect }
  let onceIs : Datum := .fields [.const (.bool true)]
  [ build "a struct marked ?Send at an argument without Send" any "Keep" literal one "ok",
    build "a struct at an argument without Send" plain "Keep" literal one no,
    -- known gap: a parameter bounded `Phantom` is given a type that is not
    build "a struct that asks for Phantom" phantom "Keep" literal .bool "ok",
    build "a struct in parts whose argument isn't Copy" copy "Keep" parts once no,
    build "a struct in parts whose argument is Copy" copy "Keep" parts .bool "ok",
    build "a union whose argument isn't Copy" copy "Either" variant once no,
    build "a union whose argument is Copy" copy "Either" variant .bool "ok",
    static_ "a static struct whose argument isn't Copy" copy "Keep" (.fields [onceIs]) no,
    static_ "a static struct at an argument it takes" plain "Keep" (.fields [onceIs]) "ok",
    static_ "a static enum whose argument isn't Copy" copy "May" (.variant "Yes" [onceIs]) no,
    static_ "a static enum at an argument it takes" plain "May" (.variant "Yes" [onceIs]) "ok" ]

/-- A parameter that an implementation or a type bounds `Closed` is given
what is closed, wherever evidence names the implementation and wherever a
value of the type is built (`core.any.witness`, `gen.any.closed`). -/
def closedCases : List TraitCase :=
  let A : Ty := .param "A"
  let ps : List TyParam := [{ name := "T", bounds := ["Flag"] }]
  let open_ : List TyParam := [{ name := "A", bounds := ["Flag"] }]
  let no := "core.any.witness"
  let shut : Impl := { wrapImpl with closed := ["T"] }
  -- `fn main<A: Flag>(p: Wrap<X>) -> bool { Flag::get<Wrap<X>>(&p) }`
  let call (name : String) (X : Ty) (ev : Ev) (expect : String) (closed : List String := []) : TraitCase :=
    { name, impls := [flagImpl, shut], structs := [wrapDecl],
      fns := [("pair_get", pairGetSig), ("wrap_get", { wrapGetSig with closed := ["T"] })],
      bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)],
      sig := { typeParams := open_, params := [("p", .shr, wrapOf X)], ret := .owned .bool, closed },
      body := getOf (wrapOf X) "p" ev, expect }
  let atA : Ev := .impl "flag_wrap" [A] [] [.bound A 0 []]
  let shutStruct : StructDecl :=
    { name := "Shut", typeParams := [{ name := "T" }], closed := ["T"], fields := [("v", .param "T")], plain := true }
  let shutOf (T : Ty) : Ty := .named "Shut" [T] [] []
  -- `fn main<A>(x: A) -> Shut<A> { Shut { v: x } }`
  let build (name : String) (expect : String) (closed : List String := []) : TraitCase :=
    { name, structs := [shutStruct],
      sig := { typeParams := [{ name := "A" }], params := [("x", .val, A)], ret := .owned (shutOf A), closed },
      body := .var "r" (shutOf A)
        (.assign (loc "r") (.struct (shutOf A) [("v", .move (loc "x"))] []) (.ret (.move (loc "r")) [])),
      expect }
  let sub : TraitDecl := { name := "Sub", interface := .lam (.sort 1) boolTy, supers := [{ trait := "Flag" }] }
  -- `impl<T: Flag> Sub for Wrap<T>`, over the implementation of `Flag`
  let subImpl (closed : List String) : Impl :=
    { name := "sub_wrap", typeParams := ps, ty := wrapOf (.param "T"), trait := "Sub", witness := star, closed,
      supers := [.impl "flag_wrap" [.param "T"] [] [.bound (.param "T") 0 []]] }
  let declared (name : String) (closed : List String) (expect : String) : TraitCase :=
    { call name A atA expect ["A"] with traits := [sub], impls := [flagImpl, shut, subImpl closed] }
  -- `struct Hold<T: Flag> { v: T }` and its destructor
  let holdDrop (bounded : List String) : Sig :=
    { typeParams := ps, params := [("self", .mut, .named "Hold" [.param "T"] [] [])], ret := .owned (.tuple []),
      dropDef := true, closed := bounded }
  let dropping (name : String) (onType onDrop : List String) (expect : String) : TraitCase :=
    { name,
      structs := [{ name := "Hold", typeParams := ps, fields := [("v", .param "T")], drop := some "hold_drop", closed := onType }],
      fns := [("pair_get", pairGetSig), ("hold_drop", holdDrop onDrop)],
      bodies := [("pair_get", pairGetBody), ("hold_drop", .ret (.const .unit) [])],
      sig := { params := [], ret := .owned .bool }, body := .ret (.const (.bool true)) [], expect }
  -- `struct Kept<S: Flag> { v: S }` at `Wrap<A>`, whose bound the
  -- implementation that asks for `Closed` meets
  let keptOf : Ty := .named "Kept" [wrapOf A] [] [atA]
  let bounded (name : String) (expect : String) (closed : List String := []) : TraitCase :=
    { name, impls := [flagImpl, shut]
      structs := [wrapDecl, { name := "Kept", typeParams := [{ name := "S", bounds := ["Flag"] }]
                              fields := [("v", .param "S")], plain := true }]
      fns := [("pair_get", pairGetSig), ("wrap_get", { wrapGetSig with closed := ["T"] })]
      bodies := [("pair_get", pairGetBody), ("wrap_get", retBool true)]
      sig := { typeParams := open_, params := [("x", .val, wrapOf A)], ret := .owned keptOf, closed }
      body := .var "r" keptOf
        (.assign (loc "r") (.struct keptOf [("v", .move (loc "x"))] []) (.ret (.move (loc "r")) []))
      expect }
  -- the method's function asks for `Closed` and its implementation does not
  let method : TraitCase :=
    { call "a method that adds Closed to its implementation's parameter" A atA no with
        impls := [flagImpl, wrapImpl] }
  -- `trait Ask { fn keep<U>(x: U) -> U { x } }`, whose default asks that
  -- `Self` be `Closed`
  let default_ (name : String) (member : List String) (expect : String) : TraitCase :=
    let u : TyParam := { name := "U" }
    let self : TyParam := { name := "Self", bounds := ["Ask"], maybeLinear := true }
    let keep : Sig := { typeParams := [u], params := [("x", .val, .param "U")], ret := .owned (.param "U") }
    { name
      traits := [{ name := "Ask", interface := .lam (.sort 1) boolTy
                   members := [("keep", { keep with closed := member })], defaults := [("keep", "dflt_keep")] }]
      fns := [("pair_get", pairGetSig), ("dflt_keep", { keep with typeParams := [self, u], closed := ["Self"] })]
      bodies := [("pair_get", pairGetBody), ("dflt_keep", .ret (.move (loc "x")) [])]
      sig := { ret := .owned .bool }, body := retBool true, expect }
  [ call "an implementation's Closed parameter at an open type" A atA no,
    call "an implementation's Closed parameter at a Closed parameter" A atA "ok" ["A"],
    call "an implementation's Closed parameter at a closed type" pair
      (.impl "flag_wrap" [pair] [] [flagEv pair]) "ok",
    call "an implementation's Closed parameter at an open type, under another" (wrapOf A)
      (.impl "flag_wrap" [wrapOf A] [] [atA]) no,
    build "a type's Closed parameter at an open type" no,
    build "a type's Closed parameter at a Closed parameter" "ok" ["A"],
    declared "a supertrait met by an implementation that asks for Closed" [] no,
    declared "a supertrait met by an implementation that asks for Closed, which this one does too" ["T"] "ok",
    dropping "a drop that adds Closed" [] ["T"] "core.check.drop-def",
    dropping "a drop at the type's Closed parameter" ["T"] ["T"] "ok",
    bounded "a type's bound met at an open type by an implementation that asks for Closed" no,
    bounded "a type's bound met at a Closed parameter by an implementation that asks for Closed" "ok" ["A"],
    method,
    default_ "a default that asks for Closed where the trait does not" [] no,
    default_ "a default that asks for Closed where the trait does too" ["Self"] "ok" ]

/-- Phantom types and sealed structs (RFC 0080: `types.class.phantom`,
`perm.struct`). `struct Tok { _seal: () }`, declared `Phantom` and
sealed to the module `perm`. -/
def permStructCases : List TraitCase :=
  let tokTy : Ty := .named "Tok" [] [] []
  let tok (phantom := true) (fields : List (String × Ty) := [("_seal", .tuple [])]) : StructDecl :=
    { name := "Tok", fields, plain := true, phantom, sealed := some "perm" }
  -- `fn main() -> Tok { Tok { _seal: () } }`
  let build (m : Option String) : Sig := { ret := .owned tokTy, module := m }
  let buildBody : S :=
    .var "r" tokTy (.assign (loc "r") (.struct tokTy [("_seal", .const .unit)] []) (.ret (.move (loc "r")) []))
  -- `fn main(t: Tok) { destruct t; }` and the same with `unpack`
  let take (m : Option String) : Sig := { params := [("t", .val, tokTy)], module := m }
  let destructBody : S := .destruct (loc "t") (.ret (.const .unit) [])
  let unpackBody : S := .unpack (loc "t") (.ret (.const .unit) [])
  -- `fn keep<T: Phantom>(x: T) -> T { x }`, called at `T`
  let keepSig : Sig :=
    { typeParams := [{ name := "T", phantom := true }], params := [("x", .val, .param "T")], ret := .owned (.param "T") }
  let keepAt (T : Ty) (arg : Const) : S :=
    .var "r" T (.assign (loc "r") (.call { callee := .fn "keep", types := [T] } [.val (.const arg)] [] [] [])
      (.ret (.copy (loc "r")) []))
  let keepCase (name : String) (T : Ty) (arg : Const) (expect : String) : TraitCase :=
    { name, fns := [("pair_get", pairGetSig), ("keep", keepSig)],
      bodies := [("pair_get", pairGetBody), ("keep", .ret (.move (loc "x")) [])],
      sig := { ret := .owned T }, body := keepAt T arg, expect }
  let one (variants : List (String × List Ty)) (union := false) : EnumDecl :=
    { name := "One", variants, plain := true, phantom := true, union }
  let unitBody : S := .ret (.const .unit) []
  let wrap (bounded : Bool) : StructDecl :=
    { name := "Wrap", typeParams := [{ name := "T", phantom := bounded }], fields := [("v", .param "T")],
      plain := true, phantom := true }
  [ { name := "a struct built in its own module", sig := build (some "perm"), body := buildBody,
      expect := "ok", structs := [tok] },
    { name := "a struct built in a descendant of its module", sig := build (some "perm::inner"),
      body := buildBody, expect := "ok", structs := [tok] },
    { name := "a sealed struct built in another module", sig := build (some "main"), body := buildBody,
      expect := "perm.struct", structs := [tok] },
    { name := "a sealed struct built in a module whose name extends its own", sig := build (some "permx"),
      body := buildBody, expect := "perm.struct", structs := [tok] },
    { name := "a sealed struct built outside every module", sig := build none, body := buildBody,
      expect := "perm.struct", structs := [tok] },
    { name := "a struct not sealed built anywhere", sig := build (some "main"), body := buildBody,
      expect := "ok", structs := [{ tok true with sealed := none }] },
    { name := "a sealed struct destructured in its own module", sig := take (some "perm"),
      body := destructBody, expect := "ok", structs := [tok] },
    { name := "a sealed struct destructured in another module", sig := take (some "main"),
      body := destructBody, expect := "perm.struct", structs := [tok] },
    { name := "a sealed struct opened in another module", sig := take (some "main"),
      body := unpackBody, expect := "perm.struct", structs := [tok] },
    { name := "a sealed struct passed along in another module", sig := { take (some "main") with ret := .owned tokTy },
      body := .ret (.move (loc "t")) [], expect := "ok", structs := [tok] },
    { name := "a struct declared Phantom with unit, logical and proof fields", sig := {}, body := unitBody,
      expect := "ok",
      structs := [tok (fields := [("_seal", .tuple []), ("n", .logical (.ty (c "Nat")) .plain), ("e", .tuple [.never])])] },
    { name := "a struct declared Phantom with a runtime field", sig := {}, body := unitBody,
      expect := "types.class.phantom", structs := [tok (fields := [("_seal", .tuple []), ("b", u8)])] },
    { name := "a struct declared Phantom with a Phantom struct field", sig := {}, body := unitBody,
      expect := "ok",
      structs := [tok, { name := "Two", fields := [("a", tokTy), ("b", .array tokTy (.lit 2))], plain := true, phantom := true }] },
    { name := "a struct declared Phantom with a field of a struct not declared Phantom", sig := {}, body := unitBody,
      expect := "types.class.phantom",
      structs := [tok (phantom := false), { name := "Two", fields := [("a", tokTy)], plain := true, phantom := true }] },
    { name := "a struct declared Phantom over a type parameter bounded Phantom", sig := {}, body := unitBody,
      expect := "ok", structs := [wrap true] },
    { name := "a struct declared Phantom over a type parameter not bounded Phantom", sig := {}, body := unitBody,
      expect := "types.class.phantom", structs := [wrap false] },
    { name := "an enum declared Phantom with one variant", sig := {}, body := unitBody, expect := "ok",
      enums := [one [("Only", [.tuple []])]] },
    { name := "an enum declared Phantom with two variants", sig := {}, body := unitBody,
      expect := "types.class.phantom", enums := [one [("A", []), ("B", [])]] },
    { name := "a union declared Phantom", sig := {}, body := unitBody,
      expect := "types.class.phantom", enums := [one [("Only", [])] (union := true)] },
    { name := "an enum declared Phantom with a runtime payload", sig := {}, body := unitBody,
      expect := "types.class.phantom", enums := [one [("Only", [u8])]] },
    keepCase "a parameter bounded Phantom at ()" (.tuple []) .unit "ok",
    keepCase "a parameter bounded Phantom at a runtime type" u8 (.int 1 8 false false) "types.class.phantom" ]

/-- Transport by proved equality (`logic.transport`): `struct Tag<; i> { b:
bool }`, `struct Dep<; i> { b: bool, f: i = i -> Nat }`, whose snapshot's
type depends on its index, and `fn main<; a: Nat, b: Nat>(x: S<; from>;
h: ha = hb) -> S<; to> { r := move x by (proofs) as S<; to>; return move r }`. -/
def transportCases : List TraitCase :=
  let nat := c "Nat"
  let tag : StructDecl := { name := "Tag", indices := [("i", .ty (c "Nat"))], fields := [("b", .bool)], plain := true }
  let dep : StructDecl :=
    { name := "Dep", indices := [("i", .ty (c "Nat"))], plain := true,
      fields := [("b", .bool), ("f", .logical (.ty (.pi (eq nat (.var "i") (.var "i")) nat)) .plain)] }
  let at_ (s x : String) : Ty := .named s [] [.var x] []
  let case_ (s : String) (fromTo hab : String × String) (proofs : List KTm) (expect : String) : TraitCase :=
    { name := s!"{s}: {fromTo.1} to {fromTo.2} with {hab.1} = {hab.2} and {proofs.length} proofs"
      structs := [tag, dep], expect
      sig := { generic := [("a", .ty nat), ("b", .ty nat)], params := [("x", .val, at_ s fromTo.1)],
               needs := [{ name := "h", ty := .ty (eq nat (.var hab.1) (.var hab.2)) }],
               ret := .owned (at_ s fromTo.2) }
      body := .var "r" (at_ s fromTo.2)
        (.assign (loc "r") (.transport (.move (loc "x")) (at_ s fromTo.2) proofs) (.ret (.move (loc "r")) [])) }
  ["Tag", "Dep"].flatMap fun s =>
    [ case_ s ("a", "b") ("a", "b") [.var "h"] "ok",
      -- no proof for the index that changes
      case_ s ("a", "b") ("a", "b") [] "logic.transport",
      -- a proof of another equation
      case_ s ("a", "b") ("b", "a") [.var "h"] "logic.transport",
      -- a proof where nothing changes
      case_ s ("a", "a") ("a", "b") [.var "h"] "logic.transport" ]

/-- An erased function takes only Phantom values (`fn.erase.signature`,
`types.class.phantom`): `#[attr(Erase)] fn ghost(x: U) -> U { x }` at a
Phantom struct, a Phantom-bounded parameter, a struct with a runtime field
and an unbounded parameter. -/
def erasedPhantomCases : List TraitCase :=
  let sTy : Ty := .named "S" [] [] []
  let s (phantom : Bool) (fields : List (String × Ty)) : StructDecl :=
    { name := "S", fields, plain := true, phantom }
  let case_ (name : String) (U : Ty) (ps : List TyParam) (decl : StructDecl) (expect : String) : TraitCase :=
    { name, structs := [decl], expect, sig := {}, body := .ret (.const .unit) []
      fns := [("pair_get", pairGetSig),
              ("ghost", { typeParams := ps, params := [("x", .val, U)], ret := .owned U, erased := true })]
      bodies := [("pair_get", pairGetBody), ("ghost", .ret (.move (loc "x")) [])] }
  [ case_ "a declared Phantom struct" sTy [] (s true [("_seal", .tuple [])]) "ok",
    case_ "a Phantom-bounded parameter" (.param "T") [{ name := "T", phantom := true }]
      (s false [("_seal", .tuple [])]) "ok",
    case_ "a struct with a runtime field" sTy [] (s false [("n", u8)]) "fn.erase.signature",
    case_ "an unbounded parameter" (.param "T") [{ name := "T" }] (s false [("_seal", .tuple [])])
      "fn.erase.signature" ]

/-- `bind x := p` names a place's logical value (`core.check.bind`):
`struct L { n: Nat, b: bool }` and `fn main(x: L) { ..; bind m := x.f;
let e: m = m := Eq.refl m; return () }`. -/
def bindCases : List TraitCase :=
  let nat := c "Nat"
  let lTy : Ty := .named "L" [] [] []
  let decl : StructDecl :=
    { name := "L", plain := true, fields := [("n", .logical (.ty nat) .plain), ("b", .bool)] }
  let after (f : String) : S :=
    .bind "m" (.field (loc "x") f)
      (.letE "e" (.ty (eq nat (.var "m") (.var "m"))) (apps (c "Eq.refl" [1]) [nat, .var "m"])
        (.ret (.const .unit) []))
  let case_ (name : String) (body : S) (expect : String) : TraitCase :=
    { name, structs := [decl], expect, sig := { params := [("x", .val, lTy)] }, body }
  [ case_ "a logical field of a whole struct" (after "n") "ok",
    case_ "a logical field after an unpack" (.unpack (loc "x") (after "n")) "ok",
    case_ "a runtime field holds no logical value" (after "b") "core.check.bind",
    case_ "a moved-out struct has no field to read" (.clear (loc "x") (after "n")) "core.check.unpack" ]

/-- A body returns its logical results first (`core.check.logical-results`):
`struct Tag<; i> { b: bool }` and `fn main<; a: Nat, c: Nat>() -> Tag<; k>
gives (k: Nat) { r := Tag<; a> { b: true }; return move r gives (given) }`. -/
def returnedResultCases : List TraitCase :=
  let nat := c "Nat"
  let tag (i : String) : Ty := .named "Tag" [] [.var i] []
  let decl : StructDecl := { name := "Tag", indices := [("i", .ty (c "Nat"))], fields := [("b", .bool)], plain := true }
  let case_ (given : String) (expect : String) : TraitCase :=
    { name := s!"the result names the logical result, given {given}", structs := [decl], expect
      sig := { generic := [("a", .ty nat), ("c", .ty nat)], ret := .owned (tag "k"),
               gives := [("k", .ty nat)], results := 1 }
      body := .var "r" (tag "a") (.assign (loc "r") (.struct (tag "a") [("b", .const (.bool true))] [])
        (.ret (.move (loc "r")) [.term (.var given)])) }
  [ case_ "a" "ok",
    -- the result's type names another value than the one given
    case_ "c" "core.check.return" ]

/-- Dependent tuples (`types.tuple.dependent`, RFC 0081): `struct Tag<; i>
{ b: bool }` and the tuple type `(k: Nat, Tag<; k>)`, with `@(k = k)`
appended when `proof`: inside element `i`, `bound j` is element `i-1-j`.
`fn main<; a: Nat, c: Nat>(x: Tag<; a>) -> ty { r := (move x; given) as
ty; return move r }` builds one; `fn main<; a: Nat>(p: ty) { destruct p;
bind k := p.0; t := move p.1 by (refl k) as Moved<; k>; clear t; return
() }` opens one. -/
def depTupleCasesAt (positions : List Nat) : List TraitCase :=
  let nat := c "Nat"
  let tag : StructDecl := { name := "Tag", indices := [("i", .ty (c "Nat"))], fields := [("b", .bool)], plain := true }
  let other : StructDecl := { tag with name := "Other" }
  let tup (proof : Bool) : Ty :=
    .tuple ([.logical (.ty nat) .plain, .named "Tag" [] [.bound 0] []] ++
      (if proof then [.logical (.ty (eq nat (.bound 1) (.bound 1))) .plain] else []))
      (if proof then positions else [])
  let refl (x : String) : KTm := apps (c "Eq.refl" [1]) [nat, .var x]
  let generic := [("a", KTy.ty nat), ("c", .ty nat)]
  let make (name : String) (proof : Bool) (given : String) (typed : Bool) (expect : String) : TraitCase :=
    { name, structs := [tag, other], expect
      sig := { generic, params := [("x", .val, .named "Tag" [] [.var "a"] [])], ret := .owned (tup proof) }
      body := .var "r" (tup proof) (.assign (loc "r")
        (.tuple [.move (loc "x")] (if typed then some (tup proof) else none)
          ([.var given] ++ (if proof then [refl given] else [])))
        (.ret (.move (loc "r")) [])) }
  let take (name : String) (proof : Bool) (moved : String) (expect : String) : TraitCase :=
    let to : Ty := .named moved [] [.var "k"] []
    { name, structs := [tag, other], expect
      sig := { generic := [("a", .ty nat)], params := [("p", .val, tup proof)] }
      body := .destruct (loc "p") (.bind "k" (.field (loc "p") "0") (.var "t" to
        (.assign (loc "t") (.transport (.move (.field (loc "p") "1")) to [refl "k"])
          (.clear (loc "t") (.ret (.const .unit) []))))) }
  [ make "a dependent tuple built at its type" false "a" true "ok",
    make "a dependent tuple with a proof built at its type" true "a" true "ok",
    -- the tag's index is not the logical component given
    make "a component's operand is not at the type the components before it give" false "c" true
      "types.tuple.dependent",
    make "logical components without the literal's type" false "a" false "types.tuple.dependent",
    take "a dependent tuple opened, its second component at the first" false "Tag" "ok",
    take "a dependent tuple with a proof opened" true "Tag" "ok",
    -- an opened component keeps its type
    take "an opened component moved to another type" false "Other" "logic.transport" ]

/-- A field of a dependent component read in logic (`types.tuple.dependent`):
`struct Pf<; i> { b: bool, h: @(i = i) }` and `p: (k: Nat, Pf<; k>)`, whose
second component's snapshot names the first. `fn main(p) { let v: A :=
p.1.f; return () }` reads field `f` of it, at the first component of `p`. -/
def depFieldCases : List TraitCase :=
  let nat := c "Nat"
  let pf : StructDecl :=
    { name := "Pf", indices := [("i", .ty (c "Nat"))], proofs := ["h"], plain := true
      fields := [("b", .bool), ("h", .logical (.ty (eq nat (.var "i") (.var "i"))) .plain)] }
  let tup : Ty := .tuple [.logical (.ty nat) .plain, .named "Pf" [] [.bound 0] []] []
  let p1 := KTm.field (.var "p") "1"
  let read (name f : String) (A : KTm) (expect : String) : TraitCase :=
    { name, structs := [pf], expect
      sig := { params := [("p", .val, tup)] }
      body := .letE "v" (.ty A) (.field p1 f) (.ret (.const .unit) []) }
  let first := KTm.field (.var "p") "0"
  [ read "a field of a component whose snapshot names the one before it" "b" boolTy "ok",
    read "its proof field, at the component before it" "h" (eq nat first first) "ok",
    -- the proof is about the first component, not any number
    read "its proof field, at another number" "h" (eq nat (.nat 0) (.nat 0)) "core.syntax.terms" ]

def depTupleCases : List TraitCase :=
  depTupleCasesAt [2] ++ depFieldCases ++ tupleFieldModelCases ++ genericModelCases

/-- A `Drop` implementation's `drop` (`core.check.drop-def`):
`struct Hold<T: Flag> { v: T }` with `impl<T: Flag> Drop for Hold<T>`,
whose `drop` must take the type's own parameters with the bounds the
type declares. `fn main() -> bool { true }`. -/
def dropDefCases : List TraitCase :=
  let flag : TyParam := { name := "T", bounds := ["Flag"] }
  let hold (ps : List TyParam) (plain := false) : StructDecl :=
    { name := "Hold", typeParams := ps, fields := [("v", .param "T")], plain, drop := some "hold_drop" }
  let holdDrop (ps : List TyParam) (dropDef := true) : Sig :=
    { typeParams := ps, params := [("self", .mut, .named "Hold" [.param "T"] [] [])], ret := .owned (.tuple [])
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

/-- The contract of `Drop` (`core.check.drop-def`, `core.ctx.drop`,
`values.drop.contract`):
```
trait Drop {
  type Needs; type NeedsMut; type Gives;
  fn drop(&mut self, r: &Self::Needs, w: &mut Self::NeedsMut) -> Self::Gives;
}
struct Key { id: u8 }                            // no drop of its own
struct Handle { id: u8 }                         // its drop borrows a `&mut u8` and gives a u8
struct Quiet { id: u8 }                          // its drop asks for nothing and gives nothing
enum Slot { Empty, Full(Handle) }                // its drop ends the payload
struct Hold<T: ?Discard> { v: T }                // its drop lets `v` go, `T: Drop`
struct Tagged<k: Nat> { id: u8 }                 // its drop is for every `k` (where a case has it)
```
A drop is a call of that `drop` with the value moved in. -/
def dropContractCases : List TraitCase :=
  let named (n : String) (ts : List Ty := []) : Ty := .named n ts [] []
  let handle := named "Handle"
  let quiet := named "Quiet"
  let unitT : Ty := .tuple []
  let plainless := named "Key"
  let T : Ty := .param "T"
  let out (N : String) (U : Ty) : Ty := .assoc "Drop" N [U] [] []
  let dropSig (ps : List TyParam) (self r w g : Ty) : Sig :=
    { typeParams := ps, params := [("self", .mut, self), ("r", .shr, r), ("w", .mut, w)], ret := .owned g
      dropDef := true }
  let self : Ty := .param "Self"
  let dropTrait : TraitDecl :=
    { name := "Drop", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)))
      assocs := ["Needs", "NeedsMut", "Gives"]
      members := [("drop", dropSig [] self (out "Needs" self) (out "NeedsMut" self) (out "Gives" self))] }
  let impl (name : String) (ps : List TyParam) (ty r w g : Ty) (f : String) : Impl :=
    { name, typeParams := ps, ty, trait := "Drop", witness := star
      assocTys := [("Needs", r), ("NeedsMut", w), ("Gives", g)], members := [("drop", f)] }
  let dropBound : TyParam := { name := "T", maybeLinear := true, bounds := ["Drop"] }
  let inner : Ty := .assoc "Drop" "Needs" [T] [] []
  let innerMut : Ty := .assoc "Drop" "NeedsMut" [T] [] []
  let holdOf (U : Ty) : Ty := named "Hold" [U]
  let evT : Ev := .bound T 0 []
  let ev (U : Ty) : Ev := match U with
    | .param _ => evT
    | .named "Handle" .. => .impl "drop_handle" [] [] []
    | .named "Quiet" .. => .impl "drop_quiet" [] [] []
    | _ => .impl discardImplName [U] [] []
  let dropT (U : Ty) (p : Place KTm KTy) (r w : Arg KTm KTy) (R : Ty) (k : S) : S :=
    .var "g" R (.assign (loc "g")
      (.call { callee := .member "Drop" [U] "drop", evidence := [ev U] } [.val (.move p), r, w] [] [] []) k)
  let handleBody : S := .ret (.copy (.field (loc "self") "id")) []
  let holdBody : S :=
    .unpack (loc "self") (dropT T (.field (loc "self") "v") (.shr (loc "r")) (.mut (loc "w")) unitT (retUnit []))
  let slotFull : S := dropT handle (loc "x") (.shr (loc "r")) (.mut (loc "w")) u8 (retUnit [])
  let case_ (name : String) (sig : Sig) (body : S) (expect : String) (handleSig := dropSig [] handle unitT u8 u8)
      (holdDrop := dropSig [{ dropBound with bounds := [{ trait := "Drop", bindings := [("Gives", unitT)] }] }]
        (holdOf T) inner innerMut unitT)
      (holdBody := holdBody) (derived := false) (slotFull := slotFull) (tagDrop : Option Sig := none) : TraitCase :=
    { name, sig, body, expect, traits := [dropTrait]
      enums := [{ name := "Slot", variants := [("Empty", []), ("Full", [handle])], drop := some "slot_drop" }]
      structs := [{ name := "Handle", fields := [("id", u8)], drop := some "handle_drop"
                    plain := derived, derivedDrop := derived },
        { name := "Key", fields := [("id", u8)] },
        { name := "Quiet", fields := [("id", u8)], drop := some "quiet_drop" },
        { name := "Hold", typeParams := [{ name := "T", maybeLinear := true }], fields := [("v", T)]
          drop := some "hold_drop" }] ++ (tagDrop.toList.map fun _ =>
        { name := "Tagged", indices := [("k", .ty (c "Nat"))], fields := [("id", u8)], drop := some "tag_drop" })
      impls := [flagImpl, impl "drop_handle" [] handle unitT u8 u8 "handle_drop",
        impl "drop_quiet" [] quiet unitT unitT unitT "quiet_drop"]
      fns := [("pair_get", pairGetSig), ("drop", dropPrimSig), ("handle_drop", handleSig),
        ("quiet_drop", dropSig [] quiet unitT unitT unitT), ("hold_drop", holdDrop),
        ("slot_drop", dropSig [] (named "Slot") unitT u8 unitT)] ++ tagDrop.toList.map (("tag_drop", ·))
      bodies := [("pair_get", pairGetBody), ("handle_drop", handleBody), ("quiet_drop", retUnit []),
        ("hold_drop", holdBody),
        ("slot_drop", .case (.move (loc "self")) "h" [("Empty", some [], retUnit []), ("Full", some ["x"], slotFull)])] ++
        tagDrop.toList.map fun _ => ("tag_drop", retUnit []) }
  let tagged (at_ : KTm) : Ty := .named "Tagged" [] [at_] []
  let tagSig (at_ : KTm) : Sig := { dropSig [] (tagged at_) unitT unitT unitT with generic := [("k", .ty (c "Nat"))] }
  let main (ps : List TyParam) (U w R : Ty) : Sig :=
    { typeParams := ps, params := [("x", .val, U), ("n", .shr, unitT), ("m", .mut, w)], ret := .owned R }
  let give : S := .ret (.move (loc "g")) []
  let giveCopy : S := .ret (.copy (loc "g")) []
  let prim (U : Ty) : S := ignoreBody U
  let generic : Sig :=
    { typeParams := [dropBound], params := [("x", .val, T), ("n", .shr, inner), ("m", .mut, innerMut)]
      ret := .owned (out "Gives" T) }
  let n : Arg KTm KTy := .shr (loc "n")
  let m : Arg KTm KTy := .mut (loc "m")
  let call (f : String) (ts : List Ty) (es : List Ev) (x : Arg KTm KTy) (args : List (Arg KTm KTy)) (R : Ty) (give := giveCopy) : S :=
    .var "g" R (.assign (loc "g") (.call { callee := .fn f, types := ts, evidence := es } (x :: args) [] [] []) give)
  let x : Arg KTm KTy := .val (.move (loc "x"))
  [ case_ "a value ends by its drop, which borrows a permission and gives a value" (main [] handle u8 u8)
      (call "handle_drop" [] [] x [n, m] u8) "ok",
    case_ "the same through the trait" (main [] handle u8 u8) (dropT handle (loc "x") n m u8 giveCopy) "ok",
    case_ "a drop that lends the value and does not take it" (main [] handle u8 u8)
      (call "handle_drop" [] [] (.mut (loc "x")) [n, m] u8) "core.check.call",
    case_ "a value whose drop asks for a permission left at the return" (main [] handle u8 unitT)
      (retUnit []) "core.check.return",
    case_ "a value whose drop asks for a permission dropped without it" (main [] handle u8 unitT)
      (prim handle) "core.ctx.drop",
    case_ "a value whose drop asks for nothing and gives nothing dropped as any other" (main [] quiet u8 unitT)
      (prim quiet) "ok",
    case_ "a parameter that is `?Discard + Drop` ends by its drop" generic
      (dropT T (loc "x") n m (out "Gives" T) give) "ok",
    case_ "a parameter that is `?Discard + Drop` left at the return" { generic with ret := .owned unitT }
      (retUnit []) "core.check.return",
    case_ "a type with no drop of its own meets Drop when it is Discard" (main [] plainless unitT unitT)
      (dropT plainless (loc "x") n m unitT giveCopy) "ok",
    case_ "a type parameter that is Discard meets Drop" (main [{ name := "T" }] T unitT unitT)
      (.var "g" unitT (.assign (loc "g")
        (.call { callee := .member "Drop" [T] "drop", evidence := [.impl discardImplName [T] [] []] } [x, n, m] [] [] [])
        giveCopy)) "ok",
    case_ "a type with a drop that asks for a permission is not Drop as a Discard type is"
      (main [] handle unitT unitT)
      (.var "g" unitT (.assign (loc "g")
        (.call { callee := .member "Drop" [handle] "drop", evidence := [.impl discardImplName [handle] [] []] }
          [x, n, m] [] [] []) giveCopy)) "core.check.evidence",
    case_ "a holder of a Discard type is Discard" (main [] (holdOf .bool) unitT unitT) (prim (holdOf .bool)) "ok",
    case_ "a holder of a type whose drop asks for a permission is not" (main [] (holdOf handle) u8 unitT)
      (prim (holdOf handle)) "core.ctx.drop",
    case_ "a holder's drop at a type it does not hold for" (main [] (holdOf handle) u8 unitT)
      (call "hold_drop" [handle] [ev handle] x [n, m] unitT) "core.check.evidence",
    case_ "a holder's drop that leaves its field" (main [] .bool unitT .bool) (.ret (.copy (loc "x")) []) "core.check.drop-def"
      (holdBody := retUnit []),
    case_ "a field with a drop of its own left by a type's drop" (main [] .bool unitT .bool)
      (.ret (.copy (loc "x")) []) "core.check.drop-def"
      (holdDrop := { dropSig [{ dropBound with bounds := ["Flag"] }] (holdOf T) unitT unitT unitT with dropDef := true }),
    case_ "a type whose drop is derived taken apart" (main [] handle u8 unitT) (.unpack (loc "x") (retUnit [])) "ok"
      (derived := true),
    case_ "a type whose drop is written taken apart" (main [] handle u8 unitT) (.unpack (loc "x") (retUnit []))
      "core.check.return",
    case_ "a type whose drop does not hold for its argument taken apart"
      { main [{ name := "T", maybeLinear := true }] (holdOf T) u8 unitT with ret := .owned T }
      (.unpack (loc "x") (.ret (.move (.field (loc "x") "v")) [])) "ok",
    case_ "a type whose drop holds for its argument taken apart"
      { main [{ dropBound with bounds := [{ trait := "Drop", bindings := [("Gives", unitT)] }] }] (holdOf T) u8 unitT
        with ret := .owned T }
      (.unpack (loc "x") (.ret (.move (.field (loc "x") "v")) [])) "core.check.return",
    case_ "a drop of a type with a logical parameter" (main [] .bool unitT .bool) (.ret (.copy (loc "x")) []) "ok"
      (tagDrop := some (tagSig (v "k"))),
    case_ "a drop of a type at one logical argument" (main [] .bool unitT .bool) (.ret (.copy (loc "x")) [])
      "core.check.drop-def" (tagDrop := some (tagSig (.nat 0))),
    case_ "an enum whose drop is written taken apart" (main [] (.named "Slot" [] [] []) u8 unitT)
      (.case (.move (loc "x")) "h" [("Empty", some [], retUnit []), ("Full", some ["y"], retUnit [])]) "core.check.case",
    case_ "an enum's drop that leaves a payload" (main [] .bool unitT .bool) (.ret (.copy (loc "x")) [])
      "core.check.return" (slotFull := retUnit []),
    case_ "a drop that takes a permission by value" (main [] .bool unitT .bool) (.ret (.copy (loc "x")) [])
      "core.check.drop-def"
      (handleSig := { dropSig [] handle unitT u8 u8 with
        params := [("self", .mut, handle), ("r", .shr, unitT), ("w", .val, u8)] }) ]

/-- A pure logical field is initialized only at its declared type. -/
def logicalInit (name : String) (T : Ty) (t : KTm) (expect : String) : TraitCase :=
  let holder : Ty := .named "Holder" [] [] []
  let p := loc "h"
  let finish : S := .pack p [] (.ret (.const (.bool true)) [])
  { name, structs := [{name := "Holder", fields := [("x", T)], plain := true}],
    sig := { ret := .owned .bool },
    body := .var "h" holder (.unpack p (.assign (.field p "x") (.term t) finish)), expect }

/-- The proof is checked at initialization and again at pack. The ambient
parameter has the sibling's spelling, but cannot supply a missing field. -/
def dependentInit (name : String) (first correct change : Bool) (expect : String) : TraitCase :=
  let p := loc "h"
  let x := Place.field p "x"
  let finish : S := .pack p [] (.ret (.const (.bool true)) [])
  let finish := if change then
    .clear x (.assign x (.use (.const (.bool false))) finish) else finish
  let proof := if first then refl boolTy (c (if correct then "Bool.true" else "Bool.false"))
               else refl boolTy (v "x")
  let init : S := .assign (.field p "check") (.term proof) finish
  let body := if first then .assign x (.use (.const (.bool true))) init else init
  { name, structs := [{name := "Holder", fields := [("x", .bool),
      ("check", .logical (.ty (eq boolTy (v "x") (v "x"))) .plain)], plain := true, proofs := ["check"]}],
    sig := { params := [("x", .val, .bool)], ret := .owned .bool },
    body := .var "h" (.named "Holder" [] [] []) (.unpack p body), expect }

/-- `fn flip(r: &mut bool)` (trusted), called on a field of a whole
`Holder { x: bool, y: bool, check: x === x }`. A call may write a field only
when no sibling's type mentions it (`core.check.call.part`), else the proof
would go stale without the struct being opened. -/
def dependentWrite (name f : String) (expect : String) : TraitCase :=
  let holder : Ty := .named "Holder" [] [] []
  { name, structs := [{name := "Holder", fields := [("x", .bool), ("y", .bool),
      ("check", .logical (.ty (eq boolTy (v "x") (v "x"))) .plain)], plain := true, proofs := ["check"]}],
    fns := [("pair_get", pairGetSig), ("negate", { params := [("r", .mut, .bool)], ret := .owned (.tuple []) })],
    sig := { params := [("h", .mut, holder)], ret := .owned .bool },
    body := .var "u" (.tuple []) (.assign (loc "u")
      (.call { callee := .fn "negate" } [.mut (.field (loc "h") f)] [] [] [])
      (.ret (.const (.bool true)) [])), expect }

/-- `struct Holder { x: bool, check: <prop of x> }` with `check` a proof
field, so its snapshot is a dependent product: `fn read(h: Holder) -> (bool;
pf: <claim>) { return true [h.check] }` reads the proof through the snapshot. -/
def proofFieldRead (name : String) (prop claim : KTm) (expect : String) : TraitCase :=
  let holder : Ty := .named "Holder" [] [] []
  { name, structs := [{name := "Holder", fields := [("x", .bool),
      ("check", .logical (.ty prop) .plain)], plain := true, proofs := ["check"]}],
    sig := { params := [("h", .val, holder)], ret := .owned .bool, gives := [("pf", .ty claim)] },
    body := .ret (.const (.bool true)) [.term (.field (v "h") "check")], expect }

/-- An argument spelled as a field of the struct it is given to
(`core.syntax.decls`): `struct Fixed<; n> { a: Nat, p: @(a = n), v: bool }`
at `n := a`, where the function's own `a` is not the field's. The same for
the tuple type `(k: Nat, @(k = 0))` whose `0` is a parameter spelled as the
first component. -/
def fieldNameCases : List TraitCase :=
  let nat := c "Nat"
  let refl (t : KTm) : KTm := apps (c "Eq.refl" [1]) [nat, t]
  let fixed : StructDecl :=
    { name := "Fixed", indices := [("n", .ty (c "Nat"))], plain := true, proofs := ["p"]
      fields := [("a", .logical (.ty nat) .plain), ("p", .logical (.ty (eq nat (v "a") (v "n"))) .plain), ("v", .bool)] }
  let at_ (x : String) : Ty := .named "Fixed" [] [.var x] []
  let build (name x : String) (t : KTm) (expect : String) : TraitCase :=
    { name, structs := [fixed], expect
      sig := { generic := [(x, .ty nat)], ret := .owned .bool }
      body := .var "r" (at_ x) (.assign (loc "r")
        (.struct (at_ x) [("v", .const (.bool true))] [("a", t), ("p", refl t)])
        (.ret (.const (.bool true)) [])) }
  let tup (x : String) : Ty := .tuple [.logical (.ty nat) .plain, .logical (.ty (eq nat (.bound 0) (.var x))) .plain] [1]
  let pair (name x : String) (t : KTm) (expect : String) : TraitCase :=
    { name, expect
      sig := { generic := [(x, .ty nat)], ret := .owned .bool }
      body := .var "r" (tup x) (.assign (loc "r") (.tuple [] (some (tup x)) [t, refl t])
        (.ret (.const (.bool true)) [])) }
  [ build "an argument spelled as a field, the field given another value" "a" (.nat 5) "core.check.construct",
    build "an argument spelled as a field, the field given its value" "a" (v "a") "ok",
    build "an argument spelled as no field, the field given another value" "b" (.nat 5) "core.check.construct",
    { name := "a struct opened at an argument spelled as a field", structs := [fixed], expect := "ok"
      sig := { generic := [("a", .ty nat)], params := [("r", .val, at_ "a")], ret := .owned .bool
               gives := [("same", .ty (eq nat (.field (v "r") "a") (v "a")))] }
      body := .destruct (loc "r") (.bind "h" (.field (loc "r") "p")
        (.ret (.const (.bool true)) [.term (v "h")])) },
    pair "an argument spelled as a component, the component given another value" "0" (.nat 5)
      "types.tuple.dependent",
    pair "an argument spelled as a component, the component given its value" "0" (v "0") "ok",
    build "a parameter named as a field is outside its struct" (fieldName "a") (v (fieldName "a"))
      "core.syntax.functions" ]

/-- `fn hold_pick(t: &Pair, i: bool) -> &bool`, trusted: an accessor that also
takes a value. -/
def pickSig : Sig :=
  { params := [("t", .shr, .named "Pair" [] [] []), ("i", .val, .bool)], ret := .places [(false, .bool)] }

/-- `fn main(p: Pair, y: bool) -> bool { var x = y; hold h = hold_pick(&p, copy x);
<change>; r := copy h; release h; return copy r }`: the hold keeps `p`
borrowed; `x` was copied at the call and is not held (`core.check.accessor`). -/
def pickMainSig : Sig :=
  { params := [("p", .val, .named "Pair" [] [] []), ("y", .val, .bool)], ret := .owned .bool }
def pickMainBody (changed : Place KTm KTy) : S :=
  .var "x" .bool <| .assign (loc "x") (.use (.copy (loc "y"))) <|
  .holdCall "h" { callee := .fn "hold_pick" } [.shr (loc "p"), .val (.copy (loc "x"))] [] [] [] <|
  .clear changed <| .assign changed (.use (.const (.bool true))) <|
  .var "r" .bool <| .assign (loc "r") (.use (.copy (loc "h"))) <|
  .release "h" [] <| .ret (.copy (loc "r")) []

/-- `fn first_mut(t: &mut bool) -> &mut bool`, trusted, and
`fn both(p: &mut Pair) -> (&mut bool, &mut bool) { hold y = first_mut(&mut p.a);
return places (y, p.<f>) }`: what an accessor call holds is yielded only
through the place the call yields (`core.check.hold`). -/
def yieldBesideCall (name f expect : String) : TraitCase :=
  { name, expect
    fns := [("pair_get", pairGetSig), ("first_mut",
      { params := [("t", .mut, .bool)], ret := .places [(true, .bool)] })]
    sig := { params := [("p", .mut, pair)], ret := .places [(true, .bool), (true, .bool)] }
    body := .holdCall "y" { callee := .fn "first_mut" } [.mut (.field (loc "p") "a")] [] [] []
      (.retPlaces [loc "y", .field (loc "p") f] []) }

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
  [ dependentInit "proof of the initialized sibling" true true false "ok",
    dependentInit "proof of another sibling value" true false false "core.check.construct",
    dependentInit "proof before its sibling is initialized" false true false "core.check.construct",
    dependentInit "sibling changed after its proof" true true true "core.check.pack",
    proofFieldRead "a proof field read through the snapshot"
      (eq boolTy (v "x") (v "x")) (eq boolTy (.field (v "h") "x") (.field (v "h") "x")) "ok",
    proofFieldRead "a proof field naming an earlier field"
      (eq boolTy (v "x") (c "Bool.true")) (eq boolTy (.field (v "h") "x") (c "Bool.true")) "ok",
    proofFieldRead "a proof field claimed at another proposition"
      (eq boolTy (v "x") (c "Bool.true")) (eq boolTy (.field (v "h") "x") (c "Bool.false")) "core.check.join",
    dependentWrite "a call writes a field no sibling mentions" "y" "ok",
    dependentWrite "a call writes a field a sibling's type mentions" "x" "core.check.call.part",
    logicalInit "construct a logical field" (.logical (.ty boolTy) .plain) (c "Bool.true") "ok",
    logicalInit "construct a logical field with the wrong type" (.logical (.ty boolTy) .plain) (.nat 3) "core.check.construct",
    logicalInit "construct a runtime field with a term" .bool (c "Bool.true") "core.check.assign",
    case_ "a plain local overwritten" (boolSig [])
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
      (.clear (loc "x") (retBool true)) "core.check.clear",
    { name := "a value copied into an accessor call is not held by it"
      fns := [("pair_get", pairGetSig), ("hold_pick", pickSig)]
      sig := pickMainSig, body := pickMainBody (loc "x"), expect := "ok" },
    { name := "a place lent by & to an accessor call is held by it"
      fns := [("pair_get", pairGetSig), ("hold_pick", pickSig)]
      sig := pickMainSig, body := pickMainBody (.field (loc "p") "a"), expect := "core.check.hold" },
    yieldBesideCall "an accessor yields a place another accessor yields and its argument" "a" "core.check.hold",
    yieldBesideCall "an accessor yields a place another accessor yields and a place its argument is apart from"
      "b" "ok" ]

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

/-- `fn order_inner(t: &mut (bool, (bool, bool))) ->
(bool; pf: @((final t).1.0 = t.0))`, trusted. -/
def orderInnerSig : Sig :=
  { params := [("t", .mut, .tuple [.bool, boolPair])], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (.field (.field (v (finalName "t")) "1") "0")
      (.field (v "t") "0")))] }

/-- `fn order_same(t: &mut Same) -> bool` at `sameTuple`, trusted: its last
component is a proof about the other two. -/
def orderSameSig : Sig :=
  { params := [("t", .mut, .tuple [.bool, .bool, .logical (.ty (eq boolTy (.bound 1) (.bound 0))) .plain] [2])],
    ret := .owned .bool }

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
      ("same", .logical (.ty (eq boolTy (v "a") (v "b"))) .plain)], proofs := ["same"] }

/-- `fn part(t: &mut Same) -> &mut bool` (or `&bool`), yielding `t.<f>`. -/
def fieldPartSig (ex : Bool) : Sig :=
  { params := [("t", .mut, .named "Same" [] [] [])], ret := .places [(ex, .bool)] }
def fieldPartBody (f : String) : S := .retPlaces [.field (loc "t") f] []

/-- `fn held_split(t: &mut (bool, bool)) -> (& or &mut bool, & or &mut bool)`,
its two results of the modes given. -/
def heldSplitSig (ex1 ex2 : Bool) : Sig :=
  { params := [("t", .mut, boolPair)], ret := .places [(ex1, .bool), (ex2, .bool)] }
/-- `hold x = &<ex> t.0; return places ps`. -/
def heldSplitBody (ex : Bool) (ps : List (Place KTm KTy)) : S :=
  .hold "x" ex (.field (loc "t") "0") [] (.retPlaces ps [])

/-- `fn nested(t: &mut ((bool, bool), bool)) -> (&mut bool, &mut bool)`. -/
def heldNestedSig : Sig :=
  { params := [("t", .mut, .tuple [boolPair, .bool])], ret := .places [(true, .bool), (true, .bool)] }

/-- Yielding a place is a use of it, so an alias in force must allow it
(`core.check.hold`): a place an alias holds is yielded only through the
alias, however the place is reached. -/
def heldYieldCases : List Case :=
  let t0 := Place.field (loc "t") "0"
  let t1 := Place.field (loc "t") "1"
  [ ⟨"an accessor yields an exclusive alias and the place it holds",
      heldSplitSig true true, heldSplitBody true [loc "x", t0], "core.check.hold"⟩,
    ⟨"an accessor yields a held place and then its exclusive alias",
      heldSplitSig true true, heldSplitBody true [t0, loc "x"], "core.check.hold"⟩,
    ⟨"an accessor yields an exclusive alias and a place apart from it",
      heldSplitSig true true, heldSplitBody true [loc "x", t1], "ok"⟩,
    ⟨"an accessor yields a shared alias and the place it holds by &mut",
      heldSplitSig false true, heldSplitBody false [loc "x", t0], "core.check.hold"⟩,
    ⟨"an accessor yields by & an exclusive alias and the place it holds",
      heldSplitSig false false, heldSplitBody true [loc "x", t0], "core.check.hold"⟩,
    ⟨"an accessor yields a shared alias and the place it holds by &",
      heldSplitSig false false, heldSplitBody false [loc "x", t0], "ok"⟩,
    ⟨"an accessor yields an alias and an alias of it", heldSplitSig true true,
      .hold "x" true t0 [] (.hold "y" true (loc "x") [] (.retPlaces [loc "y", loc "x"] [])),
      "core.check.hold"⟩,
    ⟨"an accessor yields a part of an alias and another part of the place it holds",
      heldNestedSig, heldSplitBody true [.field (loc "x") "0", .field t0 "1"], "core.check.hold"⟩,
    ⟨"an accessor yields two parts of an alias",
      heldNestedSig, heldSplitBody true [.field (loc "x") "0", .field (loc "x") "1"], "ok"⟩ ]

/-! ## `Merged` (`core.check.merged`, RFC 0049) -/

def mergedDecl : StructDecl :=
  { name := "Merged", merged := true
    typeParams := [{ name := "A", maybeLinear := true }, { name := "B", maybeLinear := true }]
    fields := [(leftSide, .param "A"), (rightSide, .param "B")] }

def mergedTy (A B : Ty) : Ty := .named "Merged" [A, B] [] []

/-- `fn either(m: &mut Merged<bool, bool>) ->
(bool; pf: @((final m).left = m.right))`, trusted. -/
def eitherSig : Sig :=
  { params := [("m", .mut, mergedTy .bool .bool)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (.field (v (finalName "m")) leftSide) (.field (v "m") rightSide)))] }

/-- `fn either_and(m: &mut Merged<bool, bool>, n: &mut bool) -> bool`,
trusted. -/
def eitherAndSig : Sig :=
  { params := [("m", .mut, mergedTy .bool .bool), ("n", .mut, .bool)], ret := .owned .bool }

/-- `fn either_pairs(m: &mut (Merged<bool, bool>, Merged<bool, bool>)) ->
bool`, trusted: its two parts are used at once, the sides of each are not. -/
def eitherPairsSig : Sig :=
  { params := [("m", .mut, .tuple [mergedTy .bool .bool, mergedTy .bool .bool])], ret := .owned .bool }

/-- `fn both_of(m: &Merged<bool, bool>) -> (bool; pf: @(result = m.right))`,
trusted. -/
def bothOfSig : Sig :=
  { params := [("m", .shr, mergedTy .bool .bool)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") (.field (v "m") rightSide)))] }

/-- `fn flip(b: &mut bool) -> (bool; pf: @((final b) = b))`, trusted. -/
def flipSig : Sig :=
  { params := [("b", .mut, .bool)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v (finalName "b")) (v "b")))] }

def mergedMut (p q : String) : Arg KTm KTy := .muts [loc p, loc q] [.place, .place, .merged]

/-- `fn inside(m: &mut Merged<bool, bool>) -> (bool; pf: @(result = <want>))`:
a body that holds one. -/
def insideSig (want : KTm) (T : Ty := mergedTy .bool .bool) : Sig :=
  { params := [("m", .mut, T)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") want))] }

/-- `var r: bool; r := <f>(<args>) -> (<hs>); return (copy <out>) [<h>]`. -/
def insideBody (f : String) (args : List (Arg KTm KTy)) (hs : List String) (out : Place KTm KTy) (h : KTm) : S :=
  .var "r" .bool (.assign (loc "r") (.call { callee := .fn f } args [] hs [])
    (.ret (.copy out) [.term h]))

def mergedCases : List Case :=
  let l := Place.field (loc "m") leftSide
  let r := Place.field (loc "m") rightSide
  let was (f : String) : KTm := .field (v "m") f
  let same (t : KTm) : KTm := apps (c "Eq.refl" [1]) [boolTy, t]
  [ ⟨"two places lent as the sides of a Merged",
      tupleMainSig (v "y"), tupleMainBody "either" (mergedMut "a" "b") "a", "ok"⟩,
    ⟨"one place lent as both sides of a Merged",
      tupleMainSig (c "Bool.true"), tupleMainBody "either" (mergedMut "a" "a") "a", "core.check.join"⟩,
    ⟨"what a Merged held in one side is not what the other holds after",
      tupleMainSig (v "y"), tupleMainBody "either" (mergedMut "a" "b") "b", "core.check.join"⟩,
    ⟨"a tuple of places for a Merged",
      tupleMainSig (v "y"), tupleMainBody "either" (.muts [loc "a", loc "b"]) "a", "core.check.call"⟩,
    ⟨"a Merged of places for a tuple",
      tupleMainSig (v "y"), tupleMainBody "order" (mergedMut "a" "b") "a", "core.check.call"⟩,
    ⟨"a place serves both sides of a Merged and no other argument",
      { ret := .owned .bool, params := [("a", .mut, .bool), ("b", .mut, .bool)] },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "either_and" } [mergedMut "a" "a", .mut (loc "b")] [] [] [])
        (.ret (.copy (loc "r")) [])), "ok"⟩,
    ⟨"a place serves a side of a Merged and another argument",
      { ret := .owned .bool, params := [("a", .mut, .bool), ("b", .mut, .bool)] },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "either_and" } [mergedMut "a" "b", .mut (loc "b")] [] [] [])
        (.ret (.copy (loc "r")) [])), "core.check.apart"⟩,
    ⟨"a place serves the left of one Merged and the right of another",
      { ret := .owned .bool, params := [("a", .mut, .bool), ("b", .mut, .bool)] },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "either_pairs" }
          [.muts [loc "a", loc "a", loc "b", loc "a"] [.place, .place, .merged, .place, .place, .merged, .tuple 2]] [] [] [])
        (.ret (.copy (loc "r")) [])), "core.check.apart"⟩,
    ⟨"two Mergeds in a tuple, each of one place",
      { ret := .owned .bool, params := [("a", .mut, .bool), ("b", .mut, .bool)] },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "either_pairs" }
          [.muts [loc "a", loc "a", loc "b", loc "b"] [.place, .place, .merged, .place, .place, .merged, .tuple 2]] [] [] [])
        (.ret (.copy (loc "r")) [])), "ok"⟩,
    ⟨"both sides of a Merged lent by &",
      tupleMainSig (v "y"), tupleMainBody "both_of" (.group [loc "a", loc "b"] [0, 0, 2] []) "r", "ok"⟩,
    ⟨"one side of a Merged is still known after a read",
      insideSig (was leftSide), .ret (.copy l) [.term (same (was leftSide))], "ok"⟩,
    ⟨"a side lent by &mut holds what the callee gives",
      insideSig (was leftSide), insideBody "flip" [.mut l] ["h"] l (v "h"), "ok"⟩,
    ⟨"nothing is known of a side after the other was lent by &mut",
      insideSig (was leftSide), insideBody "flip" [.mut r] ["h"] l (same (was leftSide)), "core.check.join"⟩,
    ⟨"nothing is known of a side after the other was assigned",
      insideSig (was leftSide),
      .var "old" .bool (.assign (loc "old") (.replace r (.const (.bool true)))
        (.ret (.copy l) [.term (same (was leftSide))])), "core.check.join"⟩,
    ⟨"both sides of a Merged lent to one call",
      insideSig (was leftSide), insideBody "order" [.muts [l, r]] ["h"] l (same (was leftSide)), "core.check.apart"⟩,
    ⟨"the sides of a Merged lent as another's, the other way round",
      { params := [("m", .mut, mergedTy .bool .bool)], ret := .owned .bool },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "either" } [.muts [r, l] [.place, .place, .merged]] [] ["h"] [])
        (.ret (.copy (loc "r")) [])), "ok"⟩,
    ⟨"a Merged lent whole",
      { params := [("m", .mut, mergedTy .bool .bool)], ret := .owned .bool },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "either" } [.mut (loc "m")] [] ["h"] [])
        (.ret (.copy (loc "r")) [])), "ok"⟩,
    ⟨"a Merged is not opened",
      { params := [("m", .mut, mergedTy .bool .bool)], ret := .owned .bool },
      .unpack (loc "m") (.pack (loc "m") [] (.ret (.const (.bool true)) [])), "core.check.merged"⟩,
    ⟨"a local of type Merged", { ret := .owned .bool },
      .var "m" (mergedTy .bool .bool) (.ret (.const (.bool true)) []), "core.check.merged"⟩,
    ⟨"a Merged is not moved out of its place",
      { params := [("m", .val, mergedTy .bool .bool), ("n", .mut, mergedTy .bool .bool)], ret := .owned .bool },
      .var "old" .bool (.assign (loc "old") (.use (.move (loc "m"))) (.ret (.const (.bool true)) [])),
      "core.check.merged"⟩,
    ⟨"a Merged given for a type parameter",
      { params := [("m", .shr, mergedTy .bool .bool)], ret := .owned .bool },
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "any_of", types := [mergedTy .bool .bool] } [.shr (loc "m")] [] [] [])
        (.ret (.copy (loc "r")) [])), "core.check.merged"⟩ ]

/-- The places `a`, `b` and `y`, lent by `&mut` in the shape given. -/
def nested (shape : List Nat) : Arg KTm KTy := .muts [loc "a", loc "b", loc "y"] (joins shape)

def tupleCases : List Case := heldYieldCases ++ [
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
  ⟨"a nested tuple of places lent by &mut, each part written back",
    tupleMainSig (c "Bool.true"), tupleMainBody "order_inner" (nested [0, 0, 0, 2, 2]) "b", "ok"⟩,
  ⟨"a nested tuple of places, the first part of the inner tuple",
    tupleMainSig (v "y"), tupleMainBody "order_inner" (nested [0, 0, 0, 2, 2]) "b", "core.check.join"⟩,
  ⟨"a nested tuple of places in another shape",
    tupleMainSig (c "Bool.true"), tupleMainBody "order_inner" (nested [0, 0, 2, 0, 2]) "b", "core.check.call"⟩,
  ⟨"a nested tuple of places without its shape",
    tupleMainSig (c "Bool.true"), tupleMainBody "order_inner" (nested []) "b", "core.check.call"⟩,
  ⟨"a nested tuple of places whose shape leaves out a place",
    tupleMainSig (c "Bool.true"), tupleMainBody "order_inner" (nested [0, 0, 2]) "b", "core.check.place-tuple"⟩,
  ⟨"a nested tuple of places whose parts overlap",
    tupleMainSig (c "Bool.true"),
    tupleMainBody "order_inner" (.muts [loc "a", loc "b", loc "b"] (joins [0, 0, 0, 2, 2])) "b", "core.check.apart"⟩,
  ⟨"a tuple of places lent by &mut for a type with a proof",
    tupleMainSig (c "Bool.true"), tupleMainBody "order_same" (.muts [loc "a", loc "b"]) "a", "core.check.call"⟩,
  ⟨"a tuple of places lent by &, its content the parts'",
    tupleMainSig (c "Bool.true"), tupleMainBody "first_of" (.shrs [loc "a", loc "b"]) "r", "ok"⟩,
  ⟨"a tuple of places lent by &, the fact of another part",
    tupleMainSig (v "y"), tupleMainBody "first_of" (.shrs [loc "a", loc "b"]) "r", "core.check.join"⟩]

/-- `fn <f>(t: &T) -> (r: bool) gives (@(r = t.0))`, called by the cases of
`placeProofCases`. -/
def placeProofSig (T : Ty) : Sig :=
  { params := [("t", .shr, T)], ret := .owned .bool
    gives := [("pf", .ty (eq boolTy (v "result") (.field (v "t") "0")))] }

/-- `(a: bool, b: bool, @(a = b))`. -/
def sameTuple : Ty := .tuple [.bool, .bool, .logical (.ty (eq boolTy (.bound 1) (.bound 0))) .plain] [2]

/-- The functions that `placeProofCases` call: at `sameTuple`, at a tuple
whose inner tuple has a proof about a component of the outer one,
`(a: bool, (b: bool, @(a = b)))`, and at one with a logical component that
is no proof. -/
def placeProofFns : List (String × Sig) :=
  let inner : Ty := .tuple [.bool, .logical (.ty (eq boolTy (.bound 1) (.bound 0))) .plain] [1]
  [("same", placeProofSig sameTuple), ("same_inner", placeProofSig (.tuple [.bool, inner])),
   ("ghost", placeProofSig (.tuple [.bool, .logical (.ty (c "Nat")) .plain]))]

/-- Tuples of places that carry proofs (`core.check.place-tuple.proofs`,
RFC 0136). -/
def placeProofCases : List TraitCase :=
  let refl : KTm := apps (c "Eq.refl" [1]) [boolTy, c "Bool.true"]
  -- `a := true; b := true; r := <f>(&<arg>) -> (h); return copy r [h]`
  let run (f : String) (arg : Arg KTm KTy) : S :=
    .var "a" .bool (.var "b" .bool
      (.assign (loc "a") (.use (.const (.bool true)))
        (.assign (loc "b") (.use (.const (.bool true)))
          (.var "r" .bool
            (.assign (loc "r") (.call { callee := .fn f } [arg] [] ["h"] [])
              (.ret (.copy (loc "r")) [.term (v "h")]))))))
  let pair (proofs : List (List KTm)) : Arg KTm KTy := .group [loc "a", loc "b"] [0, 0, 2] proofs
  let inner (proofs : List (List KTm)) : Arg KTm KTy := .group [loc "a", loc "b"] [0, 0, 1, 2] proofs
  let base (sig : Sig) (body : S) (name expect : String) : TraitCase :=
    { name, impls := [], bodies := [], fns := placeProofFns, sig, body, expect }
  let case_ (name f : String) (arg : Arg KTm KTy) := base (tupleMainSig (c "Bool.true")) (run f arg) name
  -- `b` is any value here, so `refl` proves nothing about it
  let any (name f : String) (arg : Arg KTm KTy) := base (tupleMainSig (v "y")) (tupleMainBody f arg "r") name
  [ case_ "places with a proof about them" "same" (pair [[refl]]) "ok",
    any "places with a proof about other values" "same" (pair [[refl]]) "core.check.place-tuple",
    case_ "places without the proof of their tuple type" "same" (pair []) "core.check.place-tuple",
    case_ "places with a proof too many" "same" (pair [[refl, refl]]) "core.check.place-tuple",
    case_ "places with the proofs of a tuple too many" "same" (pair [[refl], [refl]])
      "core.check.place-tuple",
    case_ "a plain tuple of places where the type has a proof" "same" (.shrs [loc "a", loc "b"])
      "core.check.call",
    case_ "an inner proof about a place of the outer tuple" "same_inner" (inner [[refl]]) "ok",
    any "an inner proof about other values" "same_inner" (inner [[refl]]) "core.check.place-tuple",
    case_ "an inner proof given to the outer tuple" "same_inner" (inner [[], [refl]])
      "core.check.place-tuple",
    case_ "a logical component that is no proof" "ghost" (.group [loc "a"] [0, 1] [[.nat 5]])
      "core.check.place-tuple" ]

/-! ## Logical results (`core.check.call`) -/

/-- `struct Tag<; a: Nat> { b: bool }`. -/
def tagStruct : StructDecl :=
  { name := "Tag", indices := [("a", .ty (c "Nat"))], fields := [("b", .bool)], plain := true }

/-- `fn fresh_tag() -> (k: Nat; Tag<; k>)`, trusted: its logical result `k`
is bound before the result, whose type names it. -/
def freshTagSig : Sig :=
  { params := [], ret := .owned (.named "Tag" [] [v "k"] []), gives := [("k", .ty (c "Nat"))],
    results := 1 }

/-- `var r: Tag<; <idx>>; r := fresh_tag() -> (k); return true` -/
def freshTagBody (idx : KTm) : S :=
  .var "r" (.named "Tag" [] [idx] [])
    (.assign (loc "r") (.call { callee := .fn "fresh_tag" } [] [] ["k"] [])
      (.ret (.const (.bool true)) []))

def freshMainSig : Sig := { params := [], ret := .owned .bool }

def openTag (indices : List KTm) : S :=
  .var "tag" (.named "Tag" [] indices [])
    (.unpack (loc "tag") (.ret (.const (.bool true)) []))

def logicalResultCases : List Case := [
  ⟨"open a record with its declared index", freshMainSig, openTag [.nat 7], "ok"⟩,
  ⟨"open a record missing its index", freshMainSig, openTag [], "core.check.unpack"⟩,
  ⟨"open a record with an extra index", freshMainSig, openTag [.nat 7, .nat 8], "core.check.unpack"⟩,
  ⟨"a call binds a logical result the result's type names", freshMainSig, freshTagBody (v "k"), "ok"⟩,
  ⟨"the result's type at another index than the logical result", freshMainSig, freshTagBody (.nat 0),
    "core.check.assign"⟩,
  -- `fn unit() -> () gives(result === ()) { let u: () = (); u }`
  ⟨"a unit built from no elements is the unit value",
    { params := [], ret := .owned (.tuple []),
      gives := [("h", .ty (eq unitTy (v "result") (c "PUnit.unit" [1])))] },
    .var "u" (.tuple []) (.assign (loc "u") (.tuple [] (some (.tuple [])))
      (.ret (.copy (loc "u")) [.term (apps (c "Eq.refl" [1]) [unitTy, c "PUnit.unit" [1]])])), "ok"⟩]

/-- A scope returns a tag indexed by the new key with a permission, and a
fact (RFC 0080 D8). The permission, field `1` of the result, is an ordinary
value: the exit takes it or any other of its type (RFC 0109). Enter and exit are the functions an implementation
of the language item `scope` names (`core.check.enter`); even a call to the
right exit must satisfy its full signature. -/
def scopeCases : List TraitCase :=
  let pinDecl : StructDecl := { name := "Pin", fields := [("_seal", .tuple [])], plain := true, phantom := true }
  let pinTy : Ty := .named "Pin" [] [] []
  let beginOn (recv : Ty) : Sig := { freshTagSig with
    params := [("x", .shr, recv)],
    ret := .owned (.tuple [.named "Tag" [] [v "k"] [], pinTy])
    gives := freshTagSig.gives ++ [("b", .ty boolTy)] }
  let exitOn (recv : Ty) (pin := pinTy) : Sig := {
    params := [("x", .shr, recv), ("p", .val, pin)],
    generic := [("k", .ty (c "Nat"))], ret := .owned .bool,
    gives := [("done", .ty boolTy)] }
  let beginSig := beginOn .bool
  let exitSig := exitOn .bool
  let scopeTrait : TraitDecl :=
    { name := "Scope", interface := .lam (.sort 1) boolTy
      members := [("enter", beginOn (.param "Self")), ("exit", exitOn (.param "Self"))] }
  let scopeImpl : Impl :=
    { name := "scope_bool", ty := .bool, trait := "Scope", witness := star, members := [("enter", "begin"), ("exit", "begin_exit")] }
  let release : S := .release "held" [] (retBool true)
  let given : Place KTm KTy := .field (loc "tag") "1"
  let exitOf (g : String) (idx : KTm) (q : Place KTm KTy) (fact := "done") : RVal KTm KTy :=
    .call { callee := .fn g, indices := [idx] } [.shr (loc "held"), .val (.move q)] [] [fact] []
  let finish (g : String) (idx : KTm) (q := given) : S :=
    .var "out" .bool (.assign (loc "out") (exitOf g idx q) release)
  let endCall := finish "begin_exit" (v "key")
  let usedUp (rest : S) : S := .var "used" .bool (.assign (loc "used") (exitOf "consume" (v "key") given "gone") rest)
  let issued (rest : S) : S :=
    .var "again" pinTy (.assign (loc "again") (.call { callee := .fn "issue" } [] [] [] []) rest)
  let copyCall : S := .var "out" .bool (.assign (loc "out")
    (.call { callee := .fn "begin_exit", indices := [v "key"] }
      [.shr (loc "held"), .val (.copy given)] [] ["done"] []) release)
  let case_ (name : String) (rest : S) (expect : String)
      (endSig := exitSig) (facts := ["fact"]) (scope := some "Scope")
      (copy := false) : TraitCase :=
    { name, sig := { params := [("x", .val, .bool)], ret := .owned .bool }, structs := [{ pinDecl with copy }],
      traits := [scopeTrait], impls := [flagImpl, scopeImpl], scopeTrait := scope,
      fns := [("pair_get", pairGetSig), ("begin", beginSig), ("begin_exit", endSig),
        ("other_exit", exitSig), ("consume", exitSig), ("issue", { params := [], ret := .owned pinTy })],
      body := .hold "held" false (loc "x") []
        (.enter "tag" { callee := .fn "begin" } "held" [] ("key" :: facts) (.unpack (loc "tag") rest)), expect }
  -- `scoped::<Us>()` for `fn scoped<T: Scope>() -> bool`, by the evidence
  -- `e` (`gen.scope.tuple`, `core.check.evidence`)
  let part : Ev := .impl "scope_bool" [] [] []
  let ofTuple (name : String) (Us : List Ty) (e : Ev) (expect : String) : TraitCase :=
    { case_ name endCall expect with
      fns := (case_ name endCall expect).fns ++
        [("scoped", { typeParams := [{ name := "T", bounds := ["Scope"] }], params := [], ret := .owned .bool })]
      body := .var "out" .bool (.assign (loc "out")
        (.call { callee := .fn "scoped", types := [.tuple Us], evidence := [e] } [] [] [] []) (retBool true)) }
  let two : Ev := .impl "scope.tuple.2" [.bool, .bool] [] [part, part]
  -- `trait Lend { type Key; type Inside<k: Self::Key>; }`: the parameter's
  -- type is worked out by the evidence that `Self` meets the trait
  let sort1 : KTm := .sort 1
  let lend : TraitDecl :=
    { name := "Lend", assocs := ["Key", "Inside"]
      assocParams := [("Inside", [("k", .assoc "Lend" "Key" [.param "Self"] [] [.bound (.param "Self") 0 []])])]
      interface := .lam sort1 (.lam sort1 (.lam (.pi (.bound 0) sort1) (.pi (.bound 1) boolTy))) }
  -- `impl Lend for bool { type Key = bool; type Inside<k: bool> = bool; }`
  -- whose witness takes a key of type `K`, beside `fn lent<T: Lend>() -> bool`
  let keyed (name : String) (K : KTm) (expect : String) : TraitCase :=
    { name, sig := { ret := .owned .bool }, body := retBool true, expect, structs := [pinDecl]
      traits := [scopeTrait, lend]
      impls := [flagImpl, scopeImpl,
        { name := "lend_bool", ty := .bool, trait := "Lend", witness := .lam K star
          assocTys := [("Key", .bool), ("Inside", .bool)], assocBinders := [("Inside", ["k"])] }]
      fns := [("pair_get", pairGetSig), ("begin", beginSig), ("begin_exit", exitSig),
        ("lent", { typeParams := [{ name := "T", bounds := ["Lend"] }], params := [], ret := .owned .bool })]
      bodies := [("lent", retBool true)] }
  [ keyed "an associated type indexed by another associated type of Self" boolTy "ok",
    keyed "a witness that takes a key of another type" (c "Nat") "core.check.trait",
    ofTuple "a tuple of scopes is a scope" [.bool, .bool] two "ok",
    ofTuple "a tuple of a scope and a tuple of scopes is a scope" [.bool, .tuple [.bool, .bool]]
      (.impl "scope.tuple.2" [.bool, .tuple [.bool, .bool]] [] [part, two]) "ok",
    ofTuple "a tuple with a part that is no scope" [.bool, .int 8 false false]
      (.impl "scope.tuple.2" [.bool, .int 8 false false] [] [part, part]) "core.check.evidence",
    ofTuple "a tuple of scopes without its parts' evidence" [.bool, .bool]
      (.impl "scope.tuple.2" [.bool, .bool] [] []) "core.check.evidence",
    ofTuple "a tuple of scopes of another length" [.bool, .bool]
      (.impl "scope.tuple.3" [.bool, .bool, .bool] [] [part, part, part]) "core.check.evidence",
    ofTuple "a tuple of one scope is no scope" [.bool]
      (.impl "scope.tuple.1" [.bool] [] [part]) "core.check.evidence",
    case_ "enter binds key before result and exits" endCall "ok",
    case_ "release without exit" release "core.check.enter.pinned",
    case_ "a function with the exit's signature that the implementation does not name"
      (finish "other_exit" (v "key")) "core.check.enter.pinned",
    case_ "exit at another index" (finish "begin_exit" (.nat 0)) "core.check.enter.pinned",
    case_ "an ordinary call uses the permission up" (finish "consume" (v "key")) "core.check.enter.pinned",
    case_ "the exit takes another permission of the type" (usedUp (issued (finish "begin_exit" (v "key") (loc "again")))) "ok",
    case_ "the exit takes a permission moved to another local"
      (.var "kept" pinTy (.assign (loc "kept") (.use (.move given)) (finish "begin_exit" (v "key") (loc "kept")))) "ok",
    case_ "a scope is exited twice"
      (.var "early" .bool (.assign (loc "early") (exitOf "begin_exit" (v "key") given)
        (issued (finish "begin_exit" (v "key") (loc "again"))))) "core.check.enter.pinned",
    case_ "an exit whose signature is not the trait's" endCall "core.check.trait"
      (exitOn .bool .bool),
    case_ "enter of no implementation of the language item" endCall "core.check.enter" (scope := none),
    case_ "enter omits a binding" endCall "core.check.call" exitSig [],
    case_ "the exit moves another part of the result" (finish "begin_exit" (v "key") (.field (loc "tag") "0"))
      "core.check.call",
    case_ "a permission of a Copy type is copied to the exit" copyCall "ok" (copy := true),
    case_ "a permission of a Copy type is moved to the exit" endCall "core.check.move" (copy := true),
    case_ "a permission that is not Copy is copied to the exit" copyCall "core.check.copy",
    case_ "the permission is moved away before the exit"
      (.var "lost" pinTy (.assign (loc "lost") (.use (.move given)) endCall)) "core.check.move",
    case_ "a join inside the scope keeps the entry" (.join "j" [] [] endCall (.jump "j" [])) "ok",
    case_ "a path exits before a join inside the scope"
      (.var "early" .bool (.join "j" [] [] endCall
        (.assign (loc "early") (exitOf "begin_exit" (v "key") given) (.jump "j" []))))
      "core.check.hold.exit" ]

/-- An implementation's function may name its logical parameters and results
otherwise than the trait's member, which the types it takes and returns
name (`core.check.trait`). What an implementation or a call puts in for
`Self` keeps its own names: it is never taken for one the member binds. -/
def signatureNameCases : List TraitCase :=
  let tag (k : KTm) : Ty := .named "Tag" [] [k] []
  let sig (recv : Ty) (n : String) (taken : KTm := v n) (r := "r") (given : KTm := v r) (results := 1) : Sig :=
    { params := [("x", .shr, recv), ("p", .val, tag taken)], generic := [(n, .ty (c "Nat"))]
      ret := .owned (tag given), gives := [(r, .ty (c "Nat"))], results }
  let issue : TraitDecl :=
    { name := "Issue", interface := .lam (.sort 1) boolTy, members := [("swap", sig (.param "Self") "k")] }
  let case_ (name : String) (f : Sig) (expect : String) (term : KTm := v "j") : TraitCase :=
    { name, sig := concreteSig, traits := [issue]
      impls := [flagImpl, { name := "issue_bool", ty := .bool, trait := "Issue", witness := star, members := [("swap", "bool_swap")] }]
      fns := [("pair_get", pairGetSig), ("bool_swap", f)]
      bodies := [("bool_swap", .ret (.move (loc "p")) [.term term])]
      body := getOf pair "p", expect }
  -- `trait Keep { keep<n>(x: &Self, p: Tag<n>) -> Tag<n> }`, for `Tag<n>`
  let keep (recv : Ty) (lead : List String) (n : String) (given : KTm := v n) : Sig :=
    { params := [("x", .shr, recv), ("p", .val, tag (v n))]
      generic := (lead ++ [n]).map fun x => (x, .ty (c "Nat")), ret := .owned (tag given) }
  let keeps (outer : List (String × KTm)) : TraitDecl :=
    { name := "Keep", interface := .lam (.sort 1) boolTy, indices := outer.map fun (x, A) => (x, .ty A)
      members := [("keep", keep (.param "Self") [] "n")] }
  let keepImpl : Impl :=
    { name := "keep_tag", ty := tag (v "n"), trait := "Keep", witness := star, indices := [("n", .ty (c "Nat"))]
      members := [("keep", "tag_keep")] }
  let kept (name : String) (given : KTm) (expect : String) (own := "j")
      (outer : List (String × KTm) := []) : TraitCase :=
    { name, sig := concreteSig, traits := [keeps outer], impls := [flagImpl, keepImpl]
      fns := [("pair_get", pairGetSig), ("tag_keep", keep (tag (v "n")) ["n"] own given)]
      bodies := [("tag_keep", .ret (.move (loc "p")) [])]
      body := getOf pair "p", expect }
  let called (name : String) (taken : KTm) (expect : String) : TraitCase :=
    { name, traits := [keeps []], impls := [flagImpl, keepImpl]
      sig := { generic := [("n", .ty (c "Nat"))], params := [("x", .val, tag (v "n")), ("p", .val, tag taken)]
               ret := .owned (tag taken) }
      fns := [("pair_get", pairGetSig), ("tag_keep", keep (tag (v "n")) ["n"] "j")]
      bodies := [("tag_keep", .ret (.move (loc "p")) [])]
      body := .var "y" (tag taken) (.assign (loc "y")
        (.call { callee := .member "Keep" [tag (v "n")] "keep" [], indices := [.nat 5]
                 evidence := [.impl "keep_tag" [] [v "n"] []] }
          [.shr (loc "x"), .val (.move (loc "p"))] [] [] []) (.ret (.move (loc "y")) [])), expect }
  [ case_ "a function names its logical parameter and result as it likes" (sig .bool "j" (r := "s")) "ok",
    case_ "a function names its logical parameter as the trait names its result"
      (sig .bool "r" (r := "k")) "ok" (v "r"),
    case_ "a function takes a type at another index" (sig .bool "j" (taken := .nat 0)) "core.check.trait" (.nat 0),
    case_ "a function returns a type at its parameter, not its result"
      (sig .bool "j" (r := "s") (given := v "j")) "core.check.trait",
    case_ "a function's logical result is a fact of the trait's"
      (sig .bool "j" (r := "s") (given := v "j") (results := 0)) "core.check.trait",
    kept "an implementation names its own index as the member names its parameter" (v "j") "ok",
    kept "a function returns a type at the implementation's index, not at its parameter" (v "n")
      "core.check.trait",
    kept "a function names its parameter as its implementation names an index" (v "n")
      "core.syntax.functions" (own := "n"),
    kept "a trait names its index as its member names a parameter" (v "j") "core.syntax.functions"
      (outer := [("n", c "Nat")]),
    called "a call's receiver names the caller's index as the member names its parameter" (.nat 5) "ok",
    called "a call takes a type at the caller's index, not at its argument" (v "n") "core.check.call" ]

/-- An exclusive scope (`core.check.enter.exclusive`): `enter` and `exit`
take the place by `&mut`. Until the exit nothing else reaches the place,
and what was known of its value is lost at the entry and at the exit. -/
def exclusiveScopeCases : List TraitCase :=
  let pinTy : Ty := .named "Pin" [] [] []
  let beginOn (recv : Ty) (mode : Mode) : Sig := { freshTagSig with
    params := [("x", mode, recv)],
    ret := .owned (.tuple [.named "Tag" [] [v "k"] [], pinTy]) }
  let exitOn (recv : Ty) (mode : Mode) (gives : List (String × KTy) := []) : Sig := {
    params := [("x", mode, recv), ("p", .val, pinTy)],
    generic := [("k", .ty (c "Nat"))], ret := .owned .bool, gives }
  let scopeMut (mode : Mode) : TraitDecl :=
    { name := "ScopeMut", interface := .lam (.sort 1) boolTy
      members := [("enter", beginOn (.param "Self") mode), ("exit", exitOn (.param "Self") mode)] }
  let impl : Impl :=
    { name := "scope_mut_bool", ty := .bool, trait := "ScopeMut", witness := star, members := [("enter", "begin"), ("exit", "begin_exit")] }
  let enter (name key held : String) (rest : S) : S :=
    .enter name { callee := .fn "begin" } held [] [key] (.unpack (loc name) rest)
  let leave (name key held out : String) (mode : Mode) (rest : S) : S :=
    .var out .bool (.assign (loc out)
      (.call { callee := .fn "begin_exit", indices := [v key] }
        [if mode == .mut then .mut (loc held) else .shr (loc held), .val (.move (.field (loc name) "1"))] [] [] [])
      rest)
  let done : S := retBool true
  let whole (inside : S → S) : S :=
    .hold "held" true (loc "x") [] (enter "tag" "key" "held"
      (inside (leave "tag" "key" "held" "out" .mut (.release "held" [] done))))
  -- returns `@(x === old x)` by reflexivity after the scope, or before it
  let kept (body : S → S) : S := body (.ret (.const (.bool true)) [.term (refl boolTy (v "x"))])
  let case_ (name : String) (body : S) (expect : String) (mode := Mode.mut)
      (gives : List (String × KTy) := []) : TraitCase :=
    { name, sig := { params := [("x", .mut, .bool)], ret := .owned .bool, gives },
      structs := [{ name := "Pin", fields := [("_seal", .tuple [])], plain := true, phantom := true }],
      traits := [scopeMut mode], impls := [flagImpl, impl], scopeTraitMut := some "ScopeMut",
      fns := [("pair_get", pairGetSig), ("begin", beginOn .bool mode), ("begin_exit", exitOn .bool mode)],
      body, expect }
  let unchanged : List (String × KTy) := [("pf", .ty (eq boolTy (v (finalName "x")) (v "x")))]
  [ case_ "an exclusive scope is entered and exited" (whole id) "ok",
    case_ "an exclusive scope entered through a shared hold"
      (.hold "held" false (loc "x") [] (enter "tag" "key" "held"
        (leave "tag" "key" "held" "out" .mut (.release "held" [] done)))) "core.check.enter",
    case_ "a shared entry through an exclusive hold" (whole id) "core.check.enter" .shr,
    case_ "an exclusive scope entered twice through one hold"
      (whole (enter "again" "key2" "held")) "core.check.enter",
    case_ "an exclusive scope entered again through a hold of the held place"
      (whole fun rest => .hold "inner" true (loc "held") [] (enter "again" "key2" "inner"
        (leave "again" "key2" "inner" "out2" .mut (.release "inner" [] rest)))) "core.check.apart",
    case_ "an exclusive scope entered while an earlier hold of the held place is in force"
      (.hold "held" true (loc "x") [] (.hold "inner" true (loc "held") [] (enter "tag" "key" "held"
        (.release "inner" [] (leave "tag" "key" "held" "out" .mut (.release "held" [] done))))))
      "core.check.hold",
    case_ "two exclusive entries of one place, the inner hold taken before the outer entry"
      (.hold "held" true (loc "x") [] (.hold "inner" true (loc "held") [] (enter "tag" "key" "held"
        (enter "again" "key2" "inner" (leave "again" "key2" "inner" "out2" .mut (.release "inner" []
          (leave "tag" "key" "held" "out" .mut (.release "held" [] done))))))))
      "core.check.hold",
    case_ "an exclusive scope entered while the held place is held by &"
      (.hold "held" true (loc "x") [] (.hold "seen" false (loc "held") [] (enter "tag" "key" "held"
        (.release "seen" [] (leave "tag" "key" "held" "out" .mut (.release "held" [] done))))))
      "core.check.hold",
    case_ "an exclusive scope entered after an earlier hold of the held place is released"
      (.hold "held" true (loc "x") [] (.hold "inner" true (loc "held") [] (.release "inner" []
        (enter "tag" "key" "held" (leave "tag" "key" "held" "out" .mut (.release "held" [] done))))))
      "ok",
    case_ "the held place is read while an exclusive scope is entered"
      (whole fun rest => .var "seen" .bool (.assign (loc "seen") (.use (.copy (loc "held"))) rest))
      "core.check.hold",
    case_ "the held place is held by & while an exclusive scope is entered"
      (whole fun rest => .hold "seen" false (loc "held") [] (.release "seen" [] rest)) "core.check.apart",
    case_ "an exclusive scope is not exited before its release"
      (.hold "held" true (loc "x") [] (enter "tag" "key" "held" (.release "held" [] done)))
      "core.check.enter.pinned",
    case_ "a place no scope entered keeps its value" (kept id) "ok" (gives := unchanged),
    case_ "the place an exclusive scope lent is not known to keep its value"
      (kept fun rest => .hold "held" true (loc "x") [] (enter "tag" "key" "held"
        (leave "tag" "key" "held" "out" .mut (.release "held" [] rest)))) "core.check.join"
      (gives := unchanged) ]

/-- Scopes entered for a key that already exists (`core.check.enter.key`,
RFC 0145): `life_begin` gives a key and the permission of its time,
`life_end` takes the permission and proves that the time is over, `enter` of
the language items `during` and `during_mut` borrows the permission, and
`exit` needs that proof. So one key serves several places. -/
def keyedScopeCases : List TraitCase :=
  let nat := c "Nat"
  let alive (k : KTm) : Ty := .named "Alive" [] [k] []
  let aliveDecl : StructDecl :=
    { name := "Alive", indices := [("i", .ty nat)], fields := [("_seal", .tuple [])], plain := true, phantom := true }
  let over (k : KTm) : KTy := .ty (eq nat k (.nat 0))
  let enterOn (recv : Ty) (mode : Mode) : Sig :=
    { params := [("x", mode, recv), ("p", .shr, alive (v "k"))], generic := [("k", .ty nat)]
      ret := .owned .bool, gives := [("b", .ty boolTy)] }
  let exitOn (recv : Ty) (mode : Mode) : Sig :=
    { params := [("x", mode, recv)], needs := [{ name := "h", ty := over (v "k") }]
      generic := [("k", .ty nat)], ret := .owned .bool }
  let during (name : String) (mode : Mode) : TraitDecl :=
    { name, interface := .lam (.sort 1) boolTy
      members := [("enter", enterOn (.param "Self") mode), ("exit", exitOn (.param "Self") mode)] }
  let impl (trait : String) : Impl :=
    { name := "during_bool", ty := .bool, trait, witness := star, members := [("enter", "begin"), ("exit", "begin_exit")] }
  let of (x : String) (mode : Mode) : Arg KTm KTy := if mode == .mut then .mut (loc x) else .shr (loc x)
  -- `alive := life_begin() -> (k)` and `life_end(alive) -> (dead)`
  let life (n : String) (rest : S) : S :=
    .var ("alive" ++ n) (alive (v ("k" ++ n))) (.assign (loc ("alive" ++ n))
      (.call { callee := .fn "life_begin" } [] [] ["k" ++ n] []) rest)
  let ended (n : String) (rest : S) : S :=
    .var ("u" ++ n) (.tuple []) (.assign (loc ("u" ++ n))
      (.call { callee := .fn "life_end", indices := [v ("k" ++ n)] } [.val (.move (loc ("alive" ++ n)))] [] ["dead" ++ n] []) rest)
  let enter (r held : String) (rest : S) (k := "k") (p := "alive") : S :=
    .enter r { callee := .fn "begin", indices := [v k] } held [.shr (loc p)] [r ++ "_fact"] rest
  let leave (held : String) (rest : S) (k := "k") (proofs := ["dead"]) (mode := Mode.shr) : S :=
    .var (held ++ "_out") .bool (.assign (loc (held ++ "_out"))
      (.call { callee := .fn "begin_exit", indices := [v k] } [of held mode] (proofs.map fun h => .term (v h)) [] []) rest)
  let hold (held x : String) (rest : S) (exclusive := false) : S := .hold held exclusive (loc x) [] rest
  let release (held : String) (rest : S) : S := .release held [] rest
  let done : S := retBool true
  let case_ (name : String) (body : S) (expect : String) (mode := Mode.shr) (named := true) : TraitCase :=
    let trait := if mode == .mut then "DuringMut" else "During"
    { name, sig := { params := [("x", .mut, .bool), ("y", .mut, .bool)], ret := .owned .bool }
      structs := [aliveDecl], traits := [during trait mode], impls := [flagImpl, impl trait]
      duringTrait? := if named && mode != .mut then some trait else none
      duringTraitMut? := if named && mode == .mut then some trait else none
      fns := [("pair_get", pairGetSig), ("begin", enterOn .bool mode), ("begin_exit", exitOn .bool mode),
        ("life_begin", { params := [], ret := .owned (alive (v "k")), gives := [("k", .ty nat)], results := 1 }),
        ("life_end", { params := [("p", .val, alive (v "k"))], generic := [("k", .ty nat)], ret := .owned (.tuple [])
                       gives := [("over", over (v "k"))] })]
      body, expect }
  let one (inside : S → S) : S :=
    life "" (hold "held" "x" (enter "r" "held" (inside (ended "" (leave "held" (release "held" done))))))
  let oneMut (exclusive : Bool) : S :=
    life "" (hold "held" "x" (enter "r" "held" (ended "" (leave "held" (release "held" done) (mode := .mut)))) exclusive)
  [ case_ "a place is lent for a key" (one id) "ok",
    case_ "two places are lent for one key"
      (life "" (hold "held" "x" (hold "held2" "y" (enter "r" "held" (enter "r2" "held2" (ended ""
        (leave "held2" (leave "held" (release "held2" (release "held" done)))))))))) "ok",
    case_ "one place is lent twice for one key"
      (life "" (hold "held" "x" (hold "held2" "x" (enter "r" "held" (enter "r2" "held2" (ended ""
        (leave "held2" (leave "held" (release "held2" (release "held" done)))))))))) "ok",
    case_ "a place is released while its key is in force"
      (life "" (hold "held" "x" (enter "r" "held" (release "held" (ended "" done))))) "core.check.enter.pinned",
    case_ "a place is released with no exit after its key is over"
      (life "" (hold "held" "x" (enter "r" "held" (ended "" (release "held" done))))) "core.check.enter.pinned",
    case_ "a place is exited before its key is over"
      (life "" (hold "held" "x" (enter "r" "held" (leave "held" (ended "" (release "held" done)))))) "core.check.call",
    case_ "a place is exited with no proof that its key is over"
      (life "" (hold "held" "x" (enter "r" "held" (ended "" (leave "held" (release "held" done) (proofs := [])))))) "core.check.call",
    case_ "a place is exited at another key"
      (life "" (life "2" (hold "held" "x" (enter "r" "held" (ended "2"
        (leave "held" (release "held" (ended "" done)) (k := "k2") (proofs := ["dead2"]))))))) "core.check.enter.pinned",
    case_ "a place is exited with the proof of another key"
      (life "" (life "2" (hold "held" "x" (enter "r" "held" (ended "2"
        (leave "held" (release "held" (ended "" done)) (proofs := ["dead2"]))))))) "core.check.call",
    case_ "a place is exited twice for one key"
      (life "" (hold "held" "x" (enter "r" "held" (ended ""
        (.var "early" .bool (.assign (loc "early")
          (.call { callee := .fn "begin_exit", indices := [v "k"] } [.shr (loc "held")] [.term (v "dead")] [] [])
          (leave "held" (release "held" done)))))))) "core.check.enter.pinned",
    case_ "a place is lent after its key is over"
      (life "" (ended "" (hold "held" "x" (enter "r" "held" (leave "held" (release "held" done)))))) "core.check.call",
    case_ "a place is lent with the permission of another key"
      (life "" (life "2" (hold "held" "x" (enter "r" "held" (ended "" (leave "held" (release "held" (ended "2" done))))
        (p := "alive2"))))) "core.check.call",
    case_ "a hold is entered twice for one key"
      (one (enter "r2" "held")) "core.check.enter",
    case_ "the enter of a keyed scope called as a function"
      (life "" (hold "held" "x" (.var "r" .bool (.assign (loc "r")
        (.call { callee := .fn "begin", indices := [v "k"] } [.shr (loc "held"), .shr (loc "alive")] [] ["fact"] [])
        (release "held" (ended "" done)))))) "core.check.enter",
    case_ "a keyed scope of no language item" (one id) "core.check.enter" (named := false),
    case_ "a place is lent exclusively for a key" (oneMut true) "ok" .mut,
    case_ "a place is lent exclusively for a key through a shared hold" (oneMut false) "core.check.enter" .mut,
    case_ "a place lent exclusively for a key is read"
      (life "" (hold "held" "x" (enter "r" "held" (.var "seen" .bool (.assign (loc "seen") (.use (.copy (loc "held")))
        (ended "" (leave "held" (release "held" done) (mode := .mut)))))) true)) "core.check.hold" .mut ]

/-- Even an unused external entry is checked before erasure. -/
def foreignCases : List TraitCase :=
  let pair : StructDecl := {
    name := "Wire", cAbi := true, plain := true, copy := true,
    fields := [("left", .bool), ("right", .bool)] }
  let wire : Ty := .named "Wire" [] [] []
  let externalSig : Sig := { params := [("arg", .val, wire)], ret := .owned .bool, cAbi := true }
  let u8 : Ty := .int 8 false false
  -- rights of `std`, `Rights` and one with something to claim
  let right (name : String) (fields : List (String × Ty)) : StructDecl :=
    { name, fields, plain := true, phantom := true, sealed := some "std" }
  let rights : List StructDecl :=
    [right "Abort" [("_seal", .tuple [])], right "Heap" [("_seal", .tuple [])],
     { right "Here" [("_seal", .tuple [])] with indices := [("t", .ty (c "Nat"))] },
     { right "Open" [("_open", .tuple [])] with sealed := none },
     { right "Claim" [("claim", .logical (.ty (c "False")) .plain)] with proofs := ["claim"] },
     { name := "Table", fields := [("first", .bool), ("other", .bool), ("group", .tuple [.bool])] },
     { name := "Generic", typeParams := [{ name := "T" }], fields := [("value", .param "T")] }]
  let named (name : String) : Ty := .named name [] [] []
  -- a right that names something, as a thread's `Current` does
  let here : Ty := .named "Here" [] [c "Nat.zero"] []
  let taking (ps : List (Mode × Ty)) : Sig :=
    { externalSig with params := ps.mapIdx fun i p => (s!"a{i}", p) }
  let case_ (name : String) (sig : Sig) (record := pair) (expect := "core.check.foreign")
      (ends : S := retBool true) : TraitCase :=
    { name, sig := freshMainSig, body := retBool true, structs := record :: rights,
      fns := [("pair_get", pairGetSig), ("external", sig)],
      bodies := [("pair_get", pairGetBody), ("external", ends)], expect }
  -- `fn external(x: u8, y: u8, f: extern fn(&mut u8, &u8) -> bool) -> bool { f(..) }`
  let calls (name : String) (args : List (Arg KTm KTy)) (expect : String) : TraitCase :=
    case_ name
      { params := [("x", .val, u8), ("y", .val, u8), ("f", .val, .externFn [.mut, .shr] [u8, u8] .bool)]
        ret := .owned .bool }
      pair expect
      (.var "r" .bool (.assign (loc "r") (.callPtr (.copy (loc "f")) args) (.ret (.copy (loc "r")) [])))
  -- a Proverb object, and one with a type parameter
  let table : Ty := named "Table"
  let field (x : String) : List (Place KTm KTy) := [.field (loc x) "first"]
  -- the right to end an object of foreign code
  let anyT : TyParam := { name := "T", maybeLinear := true, maybeForeign := true }
  let own : StructDecl :=
    { name := "Foreign", typeParams := [anyT], linear := true, sealed := some "std",
      fields := [("pointer", .ptr (.param "T")), ("now", .logical (.ty (c "Nat")) .plain)] }
  let list : StructDecl :=
    { name := "list", foreign := true, fields := [(foreignRest, .logical (.ty (c "Nat")) .plain)] }
  let ownOf (t : Ty) : Ty := .named "Foreign" [t] [] []
  let held (name : String) (t : Ty) (owner := own) (expect := "core.check.foreign") :
      TraitCase :=
    { case_ name { params := [("a", .val, ownOf t)], ret := .owned (ownOf t), cAbi := true } pair expect
        (.ret (.move (loc "a")) []) with structs := pair :: owner :: list :: rights }
  -- a box of an object of Proverb: a pointer, facts and rights
  let box : StructDecl :=
    { name := "Box", typeParams := [{ name := "T" }], linear := true, sealed := some "std",
      fields := [("pointer", .ptr (.param "T")), ("at", .logical (.ty (c "Nat")) .plain), ("grant", named "Claim")] }
  let boxOf (t : Ty) : Ty := .named "Box" [t] [] []
  let boxed (name : String) (t : Ty) (owner := box) (expect := "core.check.foreign") : TraitCase :=
    { case_ name { params := [("a", .val, boxOf t)], ret := .owned (boxOf t), cAbi := true } pair expect
        (.ret (.move (loc "a")) []) with structs := pair :: owner :: list :: rights }
  -- one pointer that may be null, and enums that are not
  let maybe : EnumDecl :=
    { name := "Maybe", typeParams := [{ name := "T", maybeLinear := true }]
      variants := [("Some", [.param "T"]), ("None", [])] }
  let orNull (name : String) (t : Ty) (maybe := maybe) (expect := "core.check.foreign") (mode := Mode.val) :
      TraitCase :=
    let T : Ty := .named "Maybe" [t] [] []
    { case_ name { params := [("a", mode, T)], ret := .owned (if mode == .val then T else .bool), cAbi := true }
        pair expect (if mode == .val then .ret (.move (loc "a")) [] else retBool true)
      with structs := pair :: own :: box :: list :: rights, enums := [maybe] }
  -- results that C sees as a tag and a union
  let either : EnumDecl :=
    { name := "Either", typeParams := [{ name := "T", maybeLinear := true }, { name := "E" }],
      variants := [("Ok", [.param "T"]), ("Err", [.param "E"])] }
  let enums (maybe either : EnumDecl) (t : TraitCase) : TraitCase :=
    { t with structs := pair :: own :: box :: list :: rights, enums := [maybe, either] }
  let tagged (name : String) (t : Ty) (maybe := maybe) (expect := "core.check.foreign") : TraitCase :=
    let T : Ty := .named "Maybe" [t] [] []
    enums maybe either <| case_ name { params := [], ret := .owned T, cAbi := true } pair expect
      (.var "o" T (.assign (loc "o") (.variant T "None" [] []) (.ret (.move (loc "o")) [])))
  let failed (name : String) (t : Ty) (either := either) (expect := "core.check.foreign") : TraitCase :=
    let T : Ty := .named "Either" [t, .bool] [] []
    enums maybe either <| case_ name { params := [("a", .val, .bool)], ret := .owned T, cAbi := true } pair expect
      (.var "o" T (.assign (loc "o") (.variant T "Err" [.copy (loc "a")] []) (.ret (.move (loc "o")) [])))
  let returning (name : String) (ps : List (Mode × Ty)) (places : List (Bool × Ty))
      (what : List (Place KTm KTy)) (expect := "core.check.foreign") : TraitCase :=
    case_ name { taking ps with ret := .places places } pair expect (.retPlaces what [])
  [ case_ "copyable external struct" externalSig pair "ok",
    case_ "plain struct without external declaration" externalSig { pair with cAbi := false },
    case_ "logical field in an external struct" externalSig
      { pair with fields := pair.fields ++ [("hidden", .logical (.ty boolTy) .plain)] },
    case_ "caller obligation" { externalSig with needs := [{ name := "proof", ty := .ty (c "True") }] },
    case_ "borrowed plain values" (taking [(.shr, .bool), (.mut, u8), (.shr, wire)]) pair "ok",
    case_ "borrowed slices and a text"
      (taking [(.shr, .slice u8), (.mut, .slice u8), (.shr, .slice wire), (.shr, .str)]) pair "ok",
    case_ "a text lent to be changed" (taking [(.mut, .str)]),
    case_ "a slice by value" (taking [(.val, .slice u8)]),
    case_ "a slice of what C cannot see" (taking [(.shr, .slice (.tuple [.bool]))]),
    case_ "a borrowed tuple, of which C has the address" (taking [(.shr, .tuple [.bool])]) pair "ok",
    case_ "a borrowed array, of which C has the address" (taking [(.mut, .array u8 (.lit 4))]) pair "ok",
    case_ "a slice of slices" (taking [(.shr, .slice (.slice u8))]),
    case_ "characters and pointers" (taking [(.val, .char), (.val, .ptr wire), (.shr, .ptr u8)])
      pair "ok",
    case_ "a 128-bit integer" (taking [(.val, .int 128 false false)]),
    case_ "lent rights" (taking [(.shr, .slice u8), (.shr, named "Abort"), (.shr, named "Heap")])
      pair "ok",
    case_ "a right lent twice" (taking [(.shr, named "Abort"), (.shr, named "Abort")]),
    -- `Suspend` is lent so, and Core does not tell it from another right
    case_ "a right lent with `&mut`" (taking [(.mut, named "Abort")]) (expect := "ok"),
    case_ "a right that names something, lent" (taking [(.shr, here)]) pair "ok",
    case_ "a right that names something, by value" (taking [(.val, here)]),
    case_ "a right that names something, lent with `&mut`" (taking [(.mut, here)]),
    case_ "a right of its own" (taking [(.val, named "Abort"), (.shr, named "Heap")]) (expect := "ok"),
    case_ "a right of its own and lent" (taking [(.val, named "Abort"), (.shr, named "Abort")]),
    case_ "a right given back" { taking [(.val, named "Abort")] with ret := .owned (named "Abort") }
      (ends := .ret (.move (loc "a0")) []),
    case_ "a claim of its own" (taking [(.val, named "Claim")]),
    case_ "a right that anyone can build" (taking [(.shr, named "Open")]),
    case_ "a right that holds a claim" (taking [(.shr, named "Claim")]),
    case_ "a fact about what a borrow holds at the end"
      { externalSig with
        params := [("arg", .mut, .bool)],
        gives := [("kept", .ty (apps (c "Eq" [1]) [boolTy, v (finalName "arg"), v "arg"]))] }
      pair "ok" (.ret (.const (.bool true)) [.term (refl boolTy (v "arg"))]),
    case_ "nonpropositional result" { externalSig with gives := [("value", .ty boolTy)] },
    -- `foreign.callback.generic`
    case_ "a type parameter" { externalSig with typeParams := [{ name := "T" }] } pair "ok",
    case_ "a const parameter" { externalSig with typeParams := [{ name := "N", const := true }] },
    case_ "a context of any type"
      { taking [(.mut, .param "T"), (.shr, .param "T")] with typeParams := [{ name := "T" }] } pair "ok",
    case_ "a context by value" { taking [(.val, .param "T")] with typeParams := [{ name := "T" }] },
    case_ "a slice of contexts" { taking [(.shr, .slice (.param "T"))] with typeParams := [{ name := "T" }] },
    -- `foreign.callback.type`
    case_ "a callback" (taking [(.val, .externFn [.mut, .shr] [table, u8] .bool), (.shr, .externFn [] [] u8)])
      pair "ok",
    case_ "an ordinary function pointer" (taking [(.val, .fnPtr [.val] [u8] .bool)]),
    -- `core.check.call-pointer`
    calls "a call through a callback" [.mut (loc "x"), .shr (loc "y")] "ok",
    calls "a call through a callback that lends one place twice" [.mut (loc "x"), .shr (loc "x")]
      "core.check.apart",
    calls "a call through a callback with too few arguments" [.mut (loc "x")] "core.check.call",
    calls "a call through a callback with a value where it borrows"
      [.mut (loc "x"), .val (.copy (loc "y"))] "core.check.call",
    case_ "nonportable return" { externalSig with ret := .owned (.tuple [.bool]) },
    case_ "borrowed objects" (taking [(.shr, table), (.mut, table), (.shr, named "Opt")]) pair "ok",
    case_ "an object by value" (taking [(.val, table)]),
    case_ "a slice of objects" (taking [(.shr, .slice table)]),
    case_ "an object with a type argument" (taking [(.shr, .named "Generic" [.bool] [] [])]) pair "ok",
    case_ "a borrowed `Phantom` value" (taking [(.shr, named "Claim")]),
    held "an owned foreign object, taken and given back" (named "list") own "ok",
    held "an owned plain value of C, taken and given back" wire own "ok",
    held "an owned Proverb object" table,
    held "an owned integer" u8,
    { case_ "the owner of a foreign object, of which C has the address"
        (taking [(.mut, ownOf (named "list"))]) pair "ok" with structs := pair :: own :: list :: rights },
    held "an owner that may be forgotten" (named "list") { own with linear := false },
    held "an owner that anyone can build" (named "list") { own with sealed := none },
    held "an owner with more at run time" (named "list")
      { own with fields := own.fields ++ [("more", .bool)] },
    boxed "a box of an object, taken and given back" table box "ok",
    boxed "a box of a plain value" wire box "ok",
    boxed "a box of an integer" u8 box "ok",
    boxed "a box of a slice" (.slice u8),
    boxed "a box of a tuple" (.tuple [table]) box "ok",
    boxed "a box of a right" (named "Abort"),
    boxed "a box that may be forgotten" table { box with linear := false },
    boxed "a box that anyone can build" table { box with sealed := none },
    boxed "a box with more at run time" table { box with fields := box.fields ++ [("more", .bool)] },
    boxed "a box whose pointer is not first" table { box with fields := box.fields.reverse },
    boxed "a box that points to something else" table
      { box with fields := ("pointer", .ptr u8) :: box.fields.drop 1 },
    orNull "a box that may be missing" (boxOf table) maybe "ok",
    orNull "an owner that may be missing" (ownOf (named "list")) maybe "ok",
    orNull "an address that may be null" (.ptr u8) maybe "ok",
    orNull "the variant without a value first" (.ptr u8) { maybe with variants := maybe.variants.reverse } "ok",
    orNull "a callback that may be missing" (.externFn [.shr] [u8] .bool) maybe "ok",
    orNull "an ordinary function pointer that may be missing" (.fnPtr [.shr] [u8] .bool),
    orNull "an integer that may be missing" u8,
    orNull "a box that cannot cross, which may be missing" (boxOf (.slice u8)),
    orNull "a missing value beside a third variant" (.ptr u8) { maybe with variants := ("More", []) :: maybe.variants },
    orNull "two pointers" (.ptr u8) { maybe with variants := [("Left", [.param "T"]), ("Right", [.param "T"])] },
    orNull "a pointer beside another payload" (.ptr u8)
      { maybe with variants := [("Some", [.param "T", .bool]), ("None", [])] },
    orNull "a union with a pointer" (.ptr u8) { maybe with union := true },
    orNull "a borrow of an address that may be null" (.ptr u8) maybe "ok" .shr,
    tagged "an integer returned that may be missing" u8 maybe "ok",
    tagged "a missing value inside one that may be missing" (.named "Maybe" [u8] [] []) maybe "ok",
    tagged "nothing returned, which may be missing" (.tuple []) maybe "ok",
    failed "an integer or an error" u8 either "ok",
    failed "nothing or an error" (.tuple []) either "ok",
    failed "a box or an error" (boxOf table) either "ok",
    failed "an owner that may be missing or an error" (.named "Maybe" [ownOf (named "list")] [] []) either "ok",
    tagged "a tuple returned that may be missing" (.tuple [.bool]),
    tagged "an object returned that may be missing" table,
    tagged "a right returned that may be missing" (named "Abort"),
    tagged "a borrowed slice's type that may be missing" (.ptr (.slice u8)) maybe "ok",
    failed "a 128-bit integer or an error" (.int 128 false false),
    failed "a box that cannot cross or an error" (boxOf (.slice u8)),
    tagged "an integer beside a third variant" u8 { maybe with variants := maybe.variants ++ [("More", [])] },
    failed "two values or an error" u8 { either with variants := [("Ok", [.param "T", .param "T"]), ("Err", [.param "E"])] },
    failed "a value of the declaration's own or an error" u8
      { either with variants := [("Ok", [.bool]), ("Err", [.param "E"])] },
    failed "a result that must be used up" u8 { either with linear := true },
    returning "a borrowed field" [(.shr, table)] [(false, .bool)] (field "a0") "ok",
    returning "a field that may be changed" [(.mut, table)] [(true, .bool)] (field "a0") "ok",
    returning "a borrowed object as the result" [(.shr, table)] [(false, table)] [loc "a0"] "ok",
    returning "a slice given back" [(.shr, .slice u8)] [(false, .slice u8)] [loc "a0"] "ok",
    returning "a slice given back to be changed" [(.mut, .slice u8)] [(true, .slice u8)]
      [loc "a0"] "ok",
    returning "a text given back" [(.shr, .str)] [(false, .str)] [loc "a0"] "ok",
    -- the ordinary rule of an accessor
    returning "what was lent with `&` given back to be changed" [(.shr, table)] [(true, .bool)]
      (field "a0") "core.check.accessor-def",
    returning "two places" [(.mut, table)] [(true, .bool), (true, .bool)]
      (field "a0" ++ [.field (loc "a0") "other"]),
    returning "a borrowed tuple as the result" [(.shr, table)] [(false, .tuple [.bool])]
      [.field (loc "a0") "group"] "ok",
    returning "a borrowed right as the result" [(.shr, named "Abort")] [(false, named "Abort")]
      [loc "a0"],
    { returning "a fact about a borrowed result" [(.shr, table)] [(false, .bool)] (field "a0") "ok" with
      fns := [("pair_get", pairGetSig), ("external",
        { taking [(.shr, table)] with
          ret := .places [(false, .bool)]
          gives := [("same", .ty (eq boolTy (v "result") (.field (v "a0") "first")))] })]
      bodies := [("pair_get", pairGetBody),
        ("external", .retPlaces (field "a0") [.term (refl boolTy (.field (v "a0") "first"))])] } ]

/-- `foreign.value.enum`, `layout.repr.tag`: an `extern enum` names the type of
its tag. -/
def foreignEnumCases : List TraitCase :=
  let int (bits : Nat) (signed := false) : Ty := .int bits signed false
  let kind : EnumDecl :=
    { name := "Kind", plain := true, copy := true, tag := some (int 8), variants := [("Deletion", []), ("Value", [])] }
  let event : EnumDecl :=
    { kind with name := "Event", variants := [("Closed", []), ("Moved", [int 32, .bool]), ("Seen", [named "Kind"])] }
  let table : StructDecl := { name := "Table", fields := [("first", .bool)] }
  let object : Sig := { ret := .owned .bool, cAbi := true }
  let case_ (name : String) (sig : Sig) (kind := kind) (event := event) (expect := "core.check.foreign")
      (ends : S := retBool true) : TraitCase :=
    let numbered (d : EnumDecl) : EnumDecl :=
      { d with tagValues := if d.tag.isSome then List.range d.variants.length else [] }
    { name, sig := freshMainSig, body := retBool true, structs := [table], enums := [numbered kind, numbered event],
      fns := [("pair_get", pairGetSig), ("external", sig)],
      bodies := [("pair_get", pairGetBody), ("external", ends)], expect }
  let same (name : String) (t : String) (kind := kind) (event := event) (expect := "core.check.foreign") : TraitCase :=
    case_ name { object with params := [("a", .val, named t)], ret := .owned (named t) } kind event expect
      (.ret (.copy (loc "a")) [])
  let arms := [("Closed", []), ("Moved", ["n", "b"]), ("Seen", ["k"])].map fun (x, vars) =>
    (x, some vars, retBool (x == "Moved"))
  [ same "an enum that is its tag" "Kind" (expect := "ok"),
    same "an enum with payloads" "Event" (expect := "ok"),
    same "a tag of eight bytes" "Kind" { kind with tag := some (int 64) } (expect := "ok"),
    same "a signed tag" "Kind" { kind with tag := some (int 8 true) } (expect := "ok"),
    case_ "borrowed enums and a slice of them" { object with
      params := [("a", .shr, named "Event"), ("b", .mut, named "Kind"), ("c", .shr, .slice (named "Kind"))] }
      (expect := "ok"),
    same "an enum that names no tag" "Kind" { kind with tag := none },
    same "an enum that cannot be copied" "Kind" { kind with copy := false },
    same "a payload that cannot cross" "Event" (event := { event with variants := [("Held", [named "Table"])] }),
    same "a payload of 128 bits" "Event" (event := { event with variants := [("Wide", [int 128])] }),
    case_ "a tag of 128 bits" object (expect := "layout.repr.tag") { kind with tag := some (int 128) },
    case_ "a tag that is no integer" object (expect := "layout.repr.tag") { kind with tag := some .bool },
    case_ "more variants than tags" object (expect := "layout.repr.tag")
      { kind with variants := (List.range 257).map fun i => (s!"V{i}", []) },
    case_ "as many variants as tags" object
      { kind with variants := (List.range 256).map fun i => (s!"V{i}", []) } (expect := "ok"),
    case_ "a signed tag with more than half of its patterns" object (expect := "ok")
      { kind with tag := some (int 8 true), variants := (List.range 129).map fun i => (s!"V{i}", []) },
    case_ "a tag without a variant" object (expect := "layout.repr.tag") { kind with variants := [] },
    case_ "a tag of a generic enum" object (expect := "ok") { kind with typeParams := [{ name := "T" }] },
    case_ "a tag of a union" object (expect := "layout.repr.tag") { kind with union := true, variants := [("Only", [.bool])] },
    { case_ "a value with a tag of its own, built and matched" object (expect := "ok") with
      body := .var "e" (named "Event")
        (.assign (loc "e") (.variant (named "Event") "Moved" [.const (.int 7 32 false false), .const (.bool true)] [])
          (.case (.copy (loc "e")) "which" arms)) } ]
  where named (name : String) : Ty := .named name [] [] []

/-- `foreign.object.foreign`, `foreign.object.fields`: an object that foreign
code makes is used behind `&`, `&mut` and `Ptr` alone. -/
def foreignObjectCases : List TraitCase :=
  let field (x : String) (A : KTm) : String × Ty := (x, .logical (.ty A) .plain)
  let list : StructDecl :=
    { name := "list", foreign := true, fields := [field "len" (c "Nat"), field foreignRest (c "Nat")] }
  let obj : Ty := .named "list" [] [] []
  let u8 : Ty := .int 8 false false
  let unitSig (ps : List (String × Mode × Ty)) : Sig := { params := ps, ret := .owned (.tuple []) }
  let declared (name : String) (d : StructDecl) (expect := "foreign.object.foreign") : TraitCase :=
    { name, sig := freshMainSig, body := retBool true, structs := [d], expect }
  let typed (name : String) (sig : Sig) (expect := "foreign.object.foreign") : TraitCase :=
    { name, sig := freshMainSig, body := retBool true, structs := [list, { name := "Opt2", typeParams := [{ name := "T" }], fields := [("x", .param "T")] }],
      fns := [("pair_get", pairGetSig), ("f", sig)],
      bodies := [("pair_get", pairGetBody), ("f", retUnit [])], expect }
  let body (name expect : String) (sig : Sig) (s : S) : TraitCase :=
    { name, sig, body := s, structs := [list], expect }
  let logicOf (name expect : String) (gives : KTy) (p : KTm) : TraitCase :=
    { name, sig := { params := [("a", .shr, obj), ("b", .shr, obj)], ret := .owned .bool,
                     gives := [("same", gives)] },
      body := .ret (.const (.bool true)) [.term p], structs := [list], expect }
  let len (x : String) : KTm := .field (v x) "len"
  -- a type parameter that may stand for a foreign object, and a struct that
  -- holds a pointer to one
  let T : Ty := .param "T"
  let any : TyParam := { name := "T", maybeLinear := true, maybeForeign := true }
  let ownOf (t : Ty) : Ty := .named "Foreign" [t] [] []
  let own : StructDecl := { name := "Foreign", typeParams := [any], fields := [("p", .ptr T)] }
  let unit : Ty := .tuple []
  let done : S := .ret (.const .unit) []
  let generic (name expect : String) (sig : Sig) (s : S) (holds := own) : TraitCase :=
    { name, sig := { sig with ret := .owned unit }, body := s, structs := [list, holds],
      fns := [("pair_get", pairGetSig), ("on_any", { unitSig [("x", .shr, T)] with typeParams := [any] }),
        ("on_sized", { unitSig [("x", .shr, T)] with typeParams := [{ name := "T" }] })],
      bodies := [("pair_get", pairGetBody), ("on_any", done), ("on_sized", done)], expect }
  let calls (f : String) (t : Ty) : S :=
    .var "u" unit (.assign (loc "u") (.call { callee := .fn f, types := [t] } [.shr (loc "a")] [] [] []) done)
  let over (ps : List (String × Mode × Ty)) : Sig := { unitSig ps with typeParams := [any] }
  [ generic "held by what points to it" "ok" (unitSig [("a", .shr, ownOf obj)]) done,
    generic "held in a tuple there" "foreign.object.foreign" (unitSig [("a", .val, ownOf (.tuple [obj]))]) done,
    generic "held by what stores it" "foreign.object.foreign" (unitSig [("a", .shr, ownOf obj)]) done
      { own with fields := [("p", T)] },
    generic "an argument of a parameter for any type" "ok" (unitSig [("a", .shr, obj)]) (calls "on_any" obj),
    generic "an argument of another parameter" "foreign.object.foreign" (unitSig [("a", .shr, obj)])
      (calls "on_sized" obj),
    generic "a parameter for any type, borrowed" "ok" (over [("a", .shr, T), ("b", .mut, T)]) (calls "on_any" T),
    generic "a parameter for any type, by value" "foreign.object.foreign" (over [("a", .val, T)]) done,
    generic "a parameter for any type, of another" "foreign.object.foreign" (over [("a", .shr, T)])
      (calls "on_sized" T),
    generic "a local of a parameter for any type" "foreign.object.foreign" (over []) (.var "l" T done),
    generic "a parameter for any type, moved out of a borrow" "core.ctx.unsized" (over [("a", .mut, T)])
      (.var "u" unit (.assign (loc "u") (.use (.move (loc "a"))) done)),
    declared "a foreign object" list "ok",
    declared "one that states nothing" { list with fields := [field foreignRest (c "Nat")] } "ok",
    declared "one that hides nothing" { list with fields := [field "len" (c "Nat")] },
    declared "one with a run-time field" { list with fields := ("n", u8) :: list.fields },
    declared "one that is Copy" { list with copy := true, plain := true },
    declared "one with a type parameter" { list with typeParams := [{ name := "T" }] },
    typed "borrowed and behind a pointer"
      (unitSig [("a", .shr, obj), ("b", .mut, obj), ("p", .val, .ptr obj)]) "ok",
    typed "a parameter by value" (unitSig [("a", .val, obj)]),
    typed "a result by value" { ret := .owned obj },
    typed "in a tuple" (unitSig [("a", .shr, .tuple [obj, u8])]),
    typed "in a slice" (unitSig [("a", .shr, .slice obj)]),
    typed "a type argument" (unitSig [("a", .shr, .named "Opt2" [obj] [] [])]),
    typed "a type argument behind a pointer" (unitSig [("p", .val, .ptr (.named "Opt2" [obj] [] []))]),
    typed "a parameter of a function pointer"
      (unitSig [("p", .val, .fnPtr [.val] [obj] (.tuple []))]),
    typed "a borrow in a function pointer"
      (unitSig [("p", .val, .fnPtr [.shr] [obj] (.tuple []))]) "ok",
    { declared "a field" list "foreign.object.foreign" with
      structs := [list, { name := "Holder", fields := [("l", obj)] }] },
    body "a local" "foreign.object.foreign" freshMainSig (.var "l" obj (retBool true)),
    body "moved out of a borrow" "core.ctx.unsized" (unitSig [("a", .mut, obj)]) (.ret (.move (loc "a")) []),
    body "replaced" "core.check.replace" (unitSig [("a", .mut, obj)])
      (.var "l" u8 (.assign (loc "l") (.replace (loc "a") (.const (.int 1 8 false false))) (retUnit []))),
    body "built" "foreign.object.foreign" (unitSig [("a", .mut, obj)])
      (.assign (loc "a") (.struct obj [] []) (retUnit [])),
    body "taken apart" "core.check.destruct" (unitSig [("a", .mut, obj)])
      (.destruct (loc "a") (retUnit [])),
    logicOf "its field equals itself" "ok" (.ty (apps (c "Eq" [1]) [c "Nat", len "a", len "a"]))
      (refl (c "Nat") (len "a")),
    logicOf "two objects are one" "core.check.join" (.ty (apps (c "Eq" [1]) [c "Nat", len "a", len "b"]))
      (refl (c "Nat") (len "a")) ]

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
  ⟨"a Discard Phantom value may be dropped", { callerSig with params := [("t", .val, tokTy)] },
    retTrue [], "ok"⟩,
  ⟨"a !Discard Phantom value may not be dropped", { callerSig with params := [("t", .val, linTokTy)] },
    retTrue [], "core.check.return"⟩,
  ⟨"an erased function passes a Phantom value on", erasedRoundSig, erasedRound, "ok"⟩,
  ⟨"two snapshots of a Phantom struct are equal by its canonical value", sameTokSig,
    sameTok tokCanonical, "ok"⟩,
  ⟨"two snapshots of a Phantom struct are not equal by reflexivity of one", sameTokSig,
    sameTok (.var "a"), "core.check.join"⟩,
  ⟨"an erased function with a runtime result", { erasedRoundSig with ret := .owned .bool },
    erasedRound (retTrue []), "fn.erase.signature"⟩,
  ⟨"an erased function with a runtime parameter",
    { erasedRoundSig with params := [("n", .val, .bool)] }, erasedRound, "fn.erase.signature"⟩,
  ⟨"an erased function with a runtime local", erasedRoundSig, erasedWithLocal, "fn.erase.body"⟩,
  ⟨"an erased function with a loop", erasedRoundSig, erasedLoop, "fn.erase.body"⟩,
  ⟨"an erased function that calls a runtime function", erasedRoundSig, erasedCallsRuntime,
    "fn.erase.body"⟩,
  ⟨"an erased function that aborts", erasedRoundSig, erasedAborts, "fn.erase.body"⟩,
  ⟨"the address of an erased function", addressSig, addressBody, "fn.erase.signature"⟩,
  ⟨"a pointer is copied and returned", samePtrSig (v "p"), samePtrBody, "ok"⟩,
  ⟨"two pointers are not known to share an address", addrSig, addrBody, "core.check.join"⟩,
  ⟨"a payload read in its arm", peekSig, peekBody false, "ok"⟩,
  ⟨"a payload read in another variant's arm", peekSig, peekBody true, "core.check.select"⟩,
  ⟨"a place matched in its arms keeps its content at the join", peekSig, peekJoinBody, "ok"⟩,
  ⟨"a payload read through the place is the arm's name", lookSig, lookBody, "ok"⟩,
  ⟨"the arm's equation proves the payload", unwrapOptSig (some_ (v "result")), unwrapOptBody, "ok"⟩,
  ⟨"the arm's equation is not of another variant", unwrapOptSig none_, unwrapOptBody, "core.check.join"⟩,
  ⟨"a variant built, with its value", wrapOptSig, wrapOptBody (refl (.shapeTy optShape) (some_ (v "b"))), "ok"⟩,
  ⟨"a variant built, with another value", wrapOptSig, wrapOptBody (refl (.shapeTy optShape) none_), "core.check.join"⟩,
  ⟨"an abort that borrows Abort", { callerSig with params := [("ab", .shr, Shares.abortTy)] },
    Shares.abortCall "ab", "ok"⟩,
  ⟨"an abort with no Abort", callerSig, Shares.abortCall "ab", "core.ctx"⟩,
  ⟨"an abort that borrows another value",
    { callerSig with params := [("ab", .shr, .named "Pair" [] [] [])] },
    Shares.abortCall "ab", "core.check.call"⟩,
  ⟨"a path ended by a proof of False", { callerSig with generic := [("no", .ty (c "False"))] },
    .absurd (v "no"), "ok"⟩,
  ⟨"a path ended by a proof of something else", { callerSig with generic := [("yes", .ty (c "True"))] },
    .absurd (v "yes"), "core.check.absurd"⟩] ++ tupleCases ++ mergedCases ++ logicalResultCases

/-- `fn takes_true<p: @True>() -> bool`, a trusted declaration with a proof
in its generic group, as a proved primitive has. -/
def takesTrueSig : Sig :=
  { generic := [("p", .ty (c "True"))], params := [], ret := .owned .bool }

/-- The base program with this file's declarations after its own: `Pair`,
`check`, the Phantom tokens `Tok` and `LinTok` with the erased `pass`, and
`std`'s `Abort` with `abort`. -/
def withDecls (base : Program) : Program :=
  { base with
    structs := base.structs ++ [{ name := "Pair", fields := [("a", .bool), ("b", .bool)], plain := true },
      tagStruct, sameDecl, mergedDecl, Shares.abortDecl, tokDecl "Tok" false, tokDecl "LinTok" true]
    enums := base.enums ++ [{ name := "Opt", variants := [("None", []), ("Some", [.bool])] }]
    fns := base.fns ++ [("check", checkSig), ("order", orderSig), ("order_inner", orderInnerSig),
      ("order_same", orderSameSig), ("first_of", firstOfSig),
      ("either", eitherSig), ("either_and", eitherAndSig), ("either_pairs", eitherPairsSig),
      ("both_of", bothOfSig), ("flip", flipSig),
      ("any_of", { typeParams := [{ name := "T", maybeLinear := true }], params := [("t", .shr, .param "T")], ret := .owned .bool }),
      ("takes_true", takesTrueSig), ("fresh_tag", freshTagSig), ("abort", Shares.abortSig),
      ("pass", passSig)] }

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

/-- A current value reads its place, even when the proof is reflexive.
An earlier snapshot is still usable and the alias itself is readable. -/
def heldNow (exclusive : Bool) (value : KTm) : S :=
  .var "y" .bool
    (.assign (loc "y") (.use (.const (.bool true)))
      (.hold "h" exclusive (loc "y") []
        (.letE "e" (.ty (eq boolTy value (c "Bool.true"))) (refl boolTy (c "Bool.true"))
          (.release "h" [] (.ret (.copy (loc "y")) [])))))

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
  ⟨"current capture through the exclusive alias", nowSig, heldNow true (.now 0 "h"),
    .ok [(0, c "Bool.true")]⟩,
  ⟨"current capture through the exclusively held parent", nowSig, heldNow true (.now 0 "y"),
    .error "core.check.hold"⟩,
  ⟨"current capture through a shared parent", nowSig, heldNow false (.now 0 "y"),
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

/-- `forall n: Nat, n <= 5`, which nothing decides by evaluation. -/
def everySmall : KTm := .pi (c "Nat") (apps (c "Nat.le") [.bound 0, .nat 5])

/-- `P || !P` for a closed `P`, by the value of `Prop.classical P`
(`logic.classical`). -/
def classicalSplit (P : KTm) : KTm :=
  let value := .app (c "Prop.classical") P
  let sides := [P, .pi P (c "False")]
  let is (b : String) := eq boolTy value (c b)
  let side (b name lemma : String) :=
    .lam (is b) (apps (c name) (sides ++ [apps (c ("Prop.classical." ++ lemma)) [P, .bound 0]]))
  apps (c "Bool.rec" [0])
    [.lam boolTy (.pi (eq boolTy value (.bound 0)) (apps (c "Or") sides)),
     side "Bool.false" "Or.inr" "refute", side "Bool.true" "Or.inl" "sound",
     value, refl boolTy value]

/-- Apply the signed-byte theorem to an i8. The result specifies both
the unsigned code and the integer decoded from that code. -/
def signedByteCase (label : String) (z : Int) (u : Nat) (expect : String) : Case :=
  let good := refl boolTy (c "Bool.true")
  let x := intNum z
  let proof := apps (c "Int.signed_bytes") [.nat 128, x,
    apps (c "Nat.ble.sound") [.nat 1, .nat 128, good],
    apps (c "Int.ble.sound") [intNum (-128), x, good],
    apps (c "Int.blt.sound") [x, intNum 128, good]]
  let fact := andProp (natLe (.nat (u + 1)) (.nat 256))
    (eq (c "Int") (apps (c "Int.ofBits") [.nat 128, .nat u]) x)
  ⟨s!"signed bytes, {label}", nowSig, factBody fact proof, expect⟩

/-- Check the converse at the sign boundary and outside the code space. -/
def bytesSignedCase (label : String) (r : Nat) (expect : String) : Case :=
  let range := apps (c "Nat.ble.sound") [.nat (r+1), .nat 256, refl boolTy (c "Bool.true")]
  let proof := apps (c "Int.bytes_signed") [.nat 128, .nat r, range]
  let word := apps (c "Int.ofBits") [.nat 128, .nat r]
  let fact := eq (c "Nat") (apps (c "Int.toBits") [.nat 256, word]) (.nat r)
  ⟨s!"signed decode, {label}", nowSig, factBody fact proof, expect⟩

/-- Arithmetic of the prelude on numerals, which the kernel computes. -/
def arithCases : List Case := [
  bytesSignedCase "below sign bit" 127 "ok",
  bytesSignedCase "sign bit" 128 "ok",
  bytesSignedCase "all bits" 255 "ok",
  bytesSignedCase "out of range" 256 "core.syntax.terms",
  signedByteCase "minimum" (-128) 128 "ok",
  signedByteCase "minus one" (-1) 255 "ok",
  signedByteCase "zero" 0 0 "ok",
  signedByteCase "maximum" 127 127 "ok",
  signedByteCase "wrong code" (-1) 254 "core.syntax.terms",
  signedByteCase "below minimum" (-129) 127 "core.syntax.terms",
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
      (apps (c "Int.blt.refute") [intNum (-1), intNum 0, refl boolTy (c "Bool.false")]), "core.syntax.terms"⟩,
  ⟨"a split on a proposition with no decider", nowSig,
    factBody (apps (c "Or") [everySmall, .pi everySmall (c "False")]) (classicalSplit everySmall), "ok"⟩,
  ⟨"a classical value does not compute", nowSig,
    factBody (eq boolTy (.app (c "Prop.classical") (c "True")) (c "Bool.true"))
      (refl boolTy (c "Bool.true")), "core.syntax.terms"⟩]


/-! ## Array and slice contents (RFC 0031) -/

/-- `List.length (fst b) = n` for `b : [u8; 2]`. -/
def arrayLenIs (n : Nat) : KTm :=
  let E := intTy 8 false
  apps (c "Eq" [1]) [c "Nat", listLen 1 E (arrayList 1 E (.nat 2) (v "b")), .nat n]

/-- `fn main(b: [u8; 2]) -> bool gives(@(len(b) = n)) { true # (snd b) }`:
the length of an array's list is its type's, a fact its snapshot carries.
The list is the prelude's (`Lists.withLists`). -/
def listCases : List TraitCase :=
  let arr : Ty := .array u8 (.lit 2)
  let E := intTy 8 false
  let snd : KTm := apps (c "PSigma.snd" [1, 0]) [listTy 1 E, arrayRange 1 E (.nat 2), v "b"]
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
       definitions := [{ name := "AssetOfNat", type := .sort 1, value := .app (.constant "Asset" [1]) (.constant "Nat" []) }] },
   { case "a definition that builds an asset" 2 "core.syntax.decls" with
       definitions := [{ name := "forged", type := .app (.constant "Asset" [1]) (.constant "Nat" [])
                         value := .app (.app (.constant "Asset.mk" [1]) (.constant "Nat" [])) (.nat "0") }] },
   -- each proof of `0 = 1` is only the other: a definition names those
   -- before it alone
   { case "two definitions that prove each other" 2 "core.syntax.decls" with
       definitions :=
         let false_ : ProofKernel.Term := .app (.app (.app (.constant "Eq" [1]) (.constant "Nat" [])) (.nat "0")) (.nat "1")
         [{ name := "one", type := false_, value := .constant "two" [] },
          { name := "two", type := false_, value := .constant "one" [] }] },
   { case "a definition that names the asset recursor" 2 "core.syntax.decls" with
       definitions := [{ name := "key", type := .pi (.app (.constant "Asset" [1]) (.constant "Nat" [])) (.constant "Nat" [])
                         value := .lam (.app (.constant "Asset" [1]) (.constant "Nat" []))
                           (.app (.app (.app (.app (.constant "Asset.rec" [1, 1]) (.constant "Nat" []))
                             (.lam (.app (.constant "Asset" [1]) (.constant "Nat" [])) (.constant "Nat" [])))
                             (.lam (.constant "Nat" []) (.bound 0))) (.bound 0)) }] }]

/-- An array length is replaced at any depth in a type (`core.syntax.types`).
`carriers` are types that hold an array:
`fn relay<const N: usize>(x: C<[bool; N]>) -> C<[bool; N]> { x }` is called
at each. -/
def arrayLengthCases : List TraitCase :=
  let const_ (x : String) : TyParam := { name := x, const := true }
  let gopt (T : Ty) : Ty := .named "GOpt" [T] [] []
  let goptDecl : EnumDecl :=
    { name := "GOpt", typeParams := [{ name := "T" }], plain := true,
      variants := [("None", []), ("Some", [.param "T"])] }
  -- each with whether it is copied, not moved
  let carriers : List (String × (Ty → Ty) × Bool) :=
    [("an array", id, true), ("an array in an enum", gopt, false), ("an array in a struct", wrapOf, false),
     ("an array in a tuple", fun T => .tuple [.bool, T], true),
     ("an array in an array", fun T => .array T (.lit 2), true)]
  let arr (n : Len) : Ty := .array .bool n
  -- `main` has const parameters `N` and `M`; `relay` binds its own `N`
  let case_ (C : Ty → Ty) (copy : Bool) (name : String) (len arg : Len)
      (expect : String) : TraitCase :=
    let use (x : String) := if copy then .copy (loc x) else .move (loc x)
    let T := C (arr len)
    let P := C (arr (.param "N"))
    { name, structs := [wrapDecl], enums := [goptDecl], expect
      fns := [("pair_get", pairGetSig),
              ("relay", { typeParams := [const_ "N"], params := [("x", .val, P)], ret := .owned P })]
      bodies := [("pair_get", pairGetBody), ("relay", .ret (use "x") [])]
      sig := { typeParams := [const_ "N", const_ "M"], params := [("o", .val, T)], ret := .owned T }
      body := .var "r" T (.assign (loc "r")
        (.call { callee := .fn "relay", types := [.const arg] } [.val (use "o")] [] [] [])
        (.ret (use "r") [])) }
  -- `struct Held<const N: usize> { p: (bool, [bool; N]) }` and
  -- `fn main(x: Held<arg>) -> (bool, [bool; len]) { x.p }`
  let held (name : String) (arg len : Len) (expect : String) : TraitCase :=
    let field (n : Len) : Ty := .tuple [.bool, arr n]
    { name, expect
      structs := [{ name := "Held", typeParams := [const_ "N"], plain := true, fields := [("p", field (.param "N"))] }]
      sig := { typeParams := [const_ "N", const_ "M"],
               params := [("x", .val, .named "Held" [.const arg] [] [])], ret := .owned (field len) }
      body := .unpack (loc "x") (.ret (.copy (.field (loc "x") "p")) []) }
  carriers.flatMap (fun (what, C, copy) =>
    let case_ := case_ C copy
    [ case_ s!"{what} at a literal" (.lit 2) (.lit 2) "ok",
      case_ s!"{what} at the caller's parameter" (.param "M") (.param "M") "ok",
      case_ s!"{what} at another literal" (.lit 2) (.lit 3) "core.check.call",
      -- the caller's `N` is not the callee's
      case_ s!"{what} of the caller's own length of the same name" (.param "N") (.param "M") "core.check.call" ]) ++
  [ held "an array in a field's tuple at a parameter" (.param "M") (.param "M") "ok",
    held "an array in a field's tuple at another literal" (.lit 2) (.lit 3) "core.check.return",
    held "an array in a field's tuple keeping the struct's own length" (.param "M") (.param "N")
      "core.check.return" ]

/-! ## Layout (RFC 0082 `mach.value`, D167) -/

/-- `fn main<T>() -> bool gives(@(fact)) { true # proof }` about the layout
of `T` at a 64-bit target (`max = 2^63 - 1`): the alignment is a power of
two and divides the size by unfolding `Layout.align` and `Layout.size`, and
both fit the target by `Layout.fits`; nothing else is known. A concrete
type's are computed (`sizeCases`). -/
def layoutCases : List TraitCase :=
  let max : KTm := .nat (2 ^ 63 - 1)
  let A : KTm := .var (layoutName "T")
  let eqN (a b : KTm) := apps (c "Eq" [1]) [c "Nat", a, b]
  let case (name : String) (fact proof : KTm) (expect : String) : TraitCase :=
    { name, sig := { typeParams := [{ name := "T" }], params := [], ret := .owned .bool, gives := [("pf", .ty fact)] }
      body := .ret (.const (.bool true)) [.term proof], expect }
  let align := apps (c "Layout.align") [max, A]
  let size := apps (c "Layout.size") [max, A]
  let fits := apps (c "Layout.fits") [max, A]
  let sizeFits := natLe size max
  let alignFits := natLe align (.app (c "Nat.succ") max)
  -- one byte more than the largest value
  let over := apps (c "Layout.make") [max, .nat 0, .nat (2 ^ 63)]
  let valid (l : KTm) := apps (c "Layout.in_range") [max, l]
  let good := refl (c "Bool") (c "Bool.true")
  let empty := apps (c "Layout.zero") [max]
  let array := apps (c "Layout.array") [max, over, .nat 0]
  let placed := apps (c "Layout.placed") [.nat 1, .nat 0, .nat 0, c "Layout.nothing"]
  let record := apps (c "Layout.whole") [max, apps (c "Layout.field") [max, placed, over]]
  -- an enum whose only variant holds `placed` and then `over`
  let tagged :=
    let p := apps (c "Layout.field") [max, placed, over]
    let scan := apps (c "Layout.scan") [max, .app (c "Layout.scanned") max, p, .nat 0]
    apps (c "Layout.enum") [max, c "Bool.true", c "Bool.true", scan,
      apps (c "Layout.beside") [max, scan, c "Layout.beside_none", p, .nat 0],
      apps (c "Layout.after") [max, .app (c "Layout.tag") (.nat 0), p, p], .nat 0]
  let low (n : Nat) := apps (c "PSigma.fst" [1, 0]) [c "Nat", c (fitsName 8 false), .app (c "Bytes.octet") (.nat n)]
  let product (n : Nat) := apps (c "Nat.mul") [.nat n, size]
  let law (n : Nat) := apps (c "Layout.array_size") [max, A, .nat n]
  let extent (n m : Nat) :=
    let l := apps (c "Layout.array") [max, A, .nat n]
    KTm.pi (valid l) (apps (c "And") [valid A, eqN (apps (c "Layout.size") [max, l]) (product m)])
  let slice (l : KTm) := apps (c "Layout.slice") [max, l, apps (c "Layout.make") [max, .nat 3, .nat 2]]
  let extend (p l : KTm) := apps (c "Layout.field") [max, p, l]
  let first := extend placed A
  let byte := apps (c "Layout.scalar") [max, .nat 0]
  let fields := extend first byte
  let whole := apps (c "Layout.whole") [max, fields]
  let bytes (l : KTm) := apps (c "Layout.size") [max, l]
  let offset := bytes (apps (c "Layout.offset") [max, placed, A, whole])
  let previous (h : KTm) := apps (c "Layout.before") [max, first, byte, whole,
      apps (c "Layout.whole_bound") [max, fields, h]]
  let field (h : KTm) := apps (c "Layout.field_bound") [max, placed, A, whole, previous h]
  let contains (w : KTm) := apps (c "And") [valid A, natLe (apps (c "Nat.add") [offset, w]) (bytes whole)]
  -- A repeated record shares its layout with an array. Its second
  -- offset still places the first field before placing the second.
  let zero := apps (c "Layout.placed") [.nat 0, .nat 0, .nat 0, c "Layout.nothing"]
  let one := extend zero A
  let two := extend one A
  let repeated (n : Nat) := apps (c "Layout.array") [max, A, .nat n]
  let second (n : Nat) :=
    let off := bytes (apps (c "Layout.offset") [max, one, A, repeated n])
    KTm.pi (valid (repeated n)) (apps (c "And")
      [valid A, natLe (apps (c "Nat.add") [off, size]) (bytes (repeated n))])
  let twice (n : Nat) :=
    let start := apps (c "Layout.uniform_start") [size]
    let step (p : KTm) (i : Nat) (prev : KTm) :=
      apps (c "Layout.uniform_next") [max, p, A, .nat i, .nat n, .bound 0, prev]
    let done := step one 1 (step zero 0 start)
    let bound := apps (c "Layout.uniform_bound") [max, two, A, .nat 2, .nat n, .bound 0, done,
      apps (c "Nat.ble.sound") [.nat 2, .nat n, good]]
    KTm.lam (valid (repeated n)) (apps (c "Layout.field_bound") [max, one, A, repeated n, bound])
  let offTwo := bytes (apps (c "Layout.offset") [max, two, A, repeated 3])
  let third (fits : KTm) :=
    let start := apps (c "Layout.uniform_start") [size]
    let step (p : KTm) (i : Nat) (prev : KTm) :=
      apps (c "Layout.uniform_next") [max, p, A, .nat i, .nat 3, fits, prev]
    apps (c "Layout.uniform_offset") [max, two, A, .nat 2, .nat 3, fits,
      step one 1 (step zero 0 start), apps (c "Nat.ble.sound") [.nat 2, .nat 3, good]]
  let same (n : Nat) :=
    apps (c "Layout.same_array") [max, A, byte, .nat n]
  let sizeOfBytes (n : Nat) := bytes (apps (c "Layout.array") [max, byte, .nat n])
  let sameExtent (n m : Nat) :=
    KTm.pi (eqN size (bytes byte)) <|
      KTm.pi (eqN align (apps (c "Layout.align") [max, byte]))
        (eqN (bytes (repeated n)) (sizeOfBytes m))
  [case "array size, equal representations" (sameExtent 3 3) (same 3) "ok",
   case "array size, zero count" (sameExtent 0 0) (same 0) "ok",
   case "array size, common overflow" (sameExtent (2 ^ 63) (2 ^ 63)) (same (2 ^ 63)) "ok",
   case "array size, different counts" (sameExtent 3 2) (same 3) "core.check.join",
   case "field bounds, second repeated field" (second 2) (twice 2) "ok",
   case "field bounds, repeated field beyond end" (second 1) (twice 1) "core.check.join",
   case "uniform field offset, two strides"
     (.pi (valid (repeated 3)) (eqN offTwo (product 2)))
     (.lam (valid (repeated 3)) (third (.bound 0))) "ok",
   case "uniform field offset, requires the whole range"
     (eqN offTwo (product 2)) (third good) "core.check.join",
   case "field bounds, generic middle field"
     (.pi (valid whole) (contains size)) (.lam (valid whole) (field (.bound 0))) "ok",
   case "field bounds, larger width"
     (.pi (valid whole) (contains (.app (c "Nat.succ") size)))
     (.lam (valid whole) (field (.bound 0))) "core.check.join",
   case "field bounds, requires whole range"
     (contains size) (field good) "core.check.join",
   case "field bounds, fixed prefix"
     (.pi (valid whole) (apps (c "And") [valid byte, natLe (.nat 1) (bytes whole)]))
     (.lam (valid whole) (apps (c "Layout.before") [max, placed, A, whole, previous (.bound 0)])) "ok",
   case "slice layout, inherits the element premise"
     (.pi (valid A) (valid (slice A))) (.lam (valid A) (.bound 0)) "ok",
   case "slice layout, no unconditional premise" (valid (slice A)) good "core.check.join",
   case "slice layout, oversized element" (valid (slice over)) good "core.check.join",
   case "slice layout, descriptor extent" (eqN (apps (c "Layout.size") [max, slice over]) (.nat 16))
     (refl (c "Nat") (.nat 16)) "ok",
   case "array size, empty" (extent 0 0) (law 0) "ok",
   case "array size, nonempty" (extent 3 3) (law 3) "ok",
   case "array size, other count" (extent 3 4) (law 3) "core.check.join",
   case "low byte, the upper limit" (eqN (low 255) (.nat 255)) (refl (c "Nat") (.nat 255)) "ok",
   case "low byte, the next digit" (eqN (low 257) (.nat 1)) (refl (c "Nat") (.nat 1)) "ok",
   case "low byte, the whole number" (eqN (low 257) (.nat 257)) (refl (c "Nat") (.nat 257)) "core.check.join",
   case "layout fits, the empty type" (valid empty) good "ok",
   case "layout fits, the largest value" (valid (apps (c "Layout.make") [max, .nat 0, max])) good "ok",
   case "layout fits, a parameter needs a premise" (valid A) good "core.check.join",
   case "layout fits, overflow differs from empty" (valid over) good "core.check.join",
   case "layout fits, an empty array still has an element type" (valid array) good "core.check.join",
   case "layout fits, an oversized field inside a small record" (valid record) good "core.check.join",
   case "layout fits, an oversized payload of a variant" (valid tagged) good "core.check.join",
   case "the alignment is a power of two" (eqN align (.app (c "pow2") (apps (c "Layout.log") [max, A]))) (refl (c "Nat") align) "ok",
   case "the size fits the target" sizeFits (apps (c "And.left") [sizeFits, alignFits, fits]) "ok",
   case "the alignment fits the target" alignFits (apps (c "And.right") [sizeFits, alignFits, fits]) "ok",
   case "a type parameter's size is not known" (eqN size (.nat 0)) (refl (c "Nat") size) "core.check.join",
   case "a type parameter's alignment is not known" (eqN align (.nat 1)) (refl (c "Nat") align) "core.check.join",
   case "a trait value's size is not seen"
     (eqN (apps (c "Layout.size") [max, apps (c "Layout.package") [max, ktmKeys.atom 0, A]]) (.nat 0))
     (refl (c "Nat") (.nat 0)) "core.check.join",
   case "no layout is over the largest size" (eqN (apps (c "Layout.size") [max, over]) (.nat 0)) (refl (c "Nat") (.nat 0)) "ok"]

/-! ## Exact types (RFC 0166 `core.type.exact`) -/

/-- The exact type a type variable stands for, outside any tuple type. -/
def exactVar (T : String) : KTm := .app (.var (exactName T)) unitTy

/-- Whether two types have one exact type, by computation:
`fn same<T, U>() -> bool needs(@(T::exact === U::exact)) { true }` is called
at them with a proof by reflexivity. -/
def exactCases (P : Program) : List TraitCase :=
  let nat := c "Nat"
  let E := c "ExactType"
  let eqE (a b : KTm) := apps (c "Eq" [2]) [E, a, b]
  let name (n : Nat) : KTm := .app (c "ExactType.Name") (.nat n)
  let apply (f x : KTm) : KTm := apps (c "ExactType.Apply") [f, x]
  -- `struct Tag<; i: Nat> { b: bool }`, `struct Right<A; v: A> { }`,
  -- `struct Tried<; i: Nat, h: @(i = i)> { b: bool }`, `struct Kept<; R: Type> { }`
  let tag : StructDecl := { name := "Tag", indices := [("i", .ty nat)], fields := [("b", .bool)], plain := true }
  let right : StructDecl :=
    { name := "Right", typeParams := [{ name := "A" }], indices := [("v", .ty (.var "A"))], fields := [], plain := true }
  let tried : StructDecl :=
    { tag with name := "Tried", indices := [("i", .ty nat), ("h", .ty (eq nat (.var "i") (.var "i")))], proofIndices := ["h"] }
  let kept : StructDecl := { name := "Kept", indices := [("R", .ty (.sort 1))], fields := [], plain := true }
  let structs := [tag, { tag with name := "Other" }, right, tried, kept, wrapDecl]
  let tagOf (t : KTm) : Ty := .named "Tag" [] [t] []
  let rightOf (A v : KTm) : Ty := .named "Right" [.logical (.ty A) .plain] [v] []
  let generic := [("n", KTy.ty nat), ("f", .ty (.pi nat nat))]
  let sameSig : Sig :=
    { typeParams := [{ name := "T" }, { name := "U" }], params := [], ret := .owned .bool
      needs := [{ name := "h", ty := .ty (eqE (exactVar "T") (exactVar "U")) }] }
  let exactOf (T : Ty) : KTm := .app (exactTerm { P with structs } T) unitTy
  let same (title : String) (T U : Ty) (expect : String) : TraitCase :=
    { name := title, structs, fns := [("pair_get", pairGetSig), ("same", sameSig)]
      bodies := [("pair_get", pairGetBody), ("same", retBool true)]
      sig := { generic, params := [], ret := .owned .bool }
      body := .var "r" .bool
        (.assign (loc "r")
          (.call { callee := .fn "same", types := [T, U] } [] [.term (apps (c "Eq.refl" [2]) [E, exactOf T])] [] [])
          (.ret (.copy (loc "r")) []))
      expect }
  let other := "core.check.call"
  let ownSig (E' : KTm) : Sig :=
    { typeParams := [{ name := "T" }], params := [], ret := .owned .bool
      needs := [{ name := "h", ty := .ty (eqE (exactVar "T") E') }] }
  -- `T`'s exact type is the value written out
  let is (title : String) (T : Ty) (E' : KTm) (expect : String := "ok") : TraitCase :=
    { name := title, structs, fns := [("pair_get", pairGetSig), ("own", ownSig E')]
      bodies := [("pair_get", pairGetBody), ("own", retBool true)]
      sig := { generic, params := [], ret := .owned .bool }
      body := .var "r" .bool
        (.assign (loc "r") (.call { callee := .fn "own", types := [T] } [] [.term (apps (c "Eq.refl" [2]) [E, E'])] [] [])
          (.ret (.copy (loc "r")) []))
      expect }
  -- `(k: Nat, Tag<t>)`
  let dep (t : KTm) : Ty := .tuple [.logical (.ty nat) .plain, tagOf t] []
  let gives (use : Place KTm KTy → Operand KTm KTy) (title : String) (T U : Ty) (expect : String) : TraitCase :=
    { name := title, structs, sig := { params := [("x", .val, T)], ret := .owned U }
      body := .ret (use (loc "x")) [], expect }
  let moves := gives .move
  let copies := gives .copy
  let constant : KTm := .app (.lam nat (.nat 0)) (.bound 0)
  -- the type of the logic `A`, and the pairs of `()` and a number
  let logicAs (A form : KTm) : KTm :=
    apply (apply (name 15) (apps (c "ExactType.Value") [A, .lam A unitTy, .lam A (c "PUnit.unit" [1])])) form
  let logic (A : KTm) : KTm := logicAs A (name 0)
  let numbers : KTm := apps (c "PSigma" [1, 1]) [unitTy, .lam unitTy nat]
  let second : KTm := .lam numbers (apps (c "PSigma.snd" [1, 1]) [unitTy, .lam unitTy nat, .bound 0])
  [ is "a pointer's exact type, written out" (.ptr .bool) (apply (name 8) (name 3)),
    is "a handle's exact type, written out" (.static .bool) (apply (name 17) (name 3)),
    is "an integer type's, its width, sign and whether it is a size" (.int 64 false true)
      (apply (apply (apply (name 2) (name 64)) (name 0)) (name 1)),
    is "an array type's, its length a value" (.array .bool (.lit 3))
      (apply (apply (name 9) (name 3)) (apps (c "ExactType.Value") [unitTy, .lam unitTy nat, .lam unitTy (.nat 3)])),
    is "a function pointer's, its modes as one number" (.fnPtr [.shr, .mut] [.bool, .char] .str)
      (apply (apply (apply (apply (name 12) (name 14)) (name 3)) (name 4)) (name 6)),
    is "a tuple type's" (.tuple [.bool, .char] [])
      (apply (apply (apply (apply (name 11) (name 0)) (name 3)) (name 0)) (name 4)),
    is "a type of the logic's" (.logical (.ty (.pi nat nat)) .plain) (logic (.pi nat nat)),
    is "a tuple type's whose second part names the first" (dep (.bound 0))
      (apply (apply (apply (apply (name 11) (name 1)) (logic nat)) (name 2))
        (apply (name 0x1546167) (apps (c "ExactType.Value") [numbers, .lam numbers nat, second]))),
    is "a pointer's exact type is not that of a pointer to another type" (.ptr .bool) (apply (name 8) (name 4)) other,
    is "a declared type's, its name as a number and its arguments" (tagOf (.nat 5))
      (apply (name 0x1546167) (apps (c "ExactType.Value") [unitTy, .lam unitTy nat, .lam unitTy (.nat 5)])),
    same "one type twice" (.ptr u8) (.ptr u8) "ok",
    -- all these pairs have one snapshot type
    same "pointers to two types" (.ptr u8) (.ptr .bool) other,
    same "a handle and the value it leads to" (.static u8) u8 other,
    same "a handle and a pointer" (.static u8) (.ptr u8) other,
    same "`usize` and `u64`" (.int 64 false true) (.int 64 false false) other,
    same "two declarations with the same fields" (tagOf (.nat 0)) (.named "Other" [] [.nat 0] []) other,
    same "a claim about five and one about seven" (tagOf (.nat 5)) (tagOf (.nat 7)) other,
    same "claims about one value written in two ways" (tagOf (apps (c "Nat.add") [.nat 2, .nat 3])) (tagOf (.nat 5)) "ok",
    same "claims about a variable and about another value" (tagOf (.var "n")) (tagOf (.nat 5)) other,
    same "claims about values of two types" (rightOf nat (.nat 0)) (rightOf boolTy (c "Bool.false")) other,
    same "a struct of two of them" (wrapOf (tagOf (.nat 5))) (wrapOf (tagOf (.nat 7))) other,
    same "arrays of two lengths" (.array u8 (.lit 2)) (.array u8 (.lit 3)) other,
    same "two proofs of one fact" (.named "Tried" [] [.nat 0, refl nat (.nat 0)] [])
      (.named "Tried" [] [.nat 0, apps (c "Eq.refl" [1]) [nat, apps (c "Nat.add") [.nat 0, .nat 0]]] []) "ok",
    same "a proof is not among the arguments, the number before it is" (.named "Tried" [] [.nat 0, refl nat (.nat 0)] [])
      (.named "Tried" [] [.nat 1, refl nat (.nat 1)] []) other,
    -- a part that names an earlier one
    same "a part about the part before it" (dep (.bound 0)) (dep (.bound 0)) "ok",
    same "a part about the part before it and one about zero" (dep (.bound 0)) (dep (.nat 0)) other,
    same "a part about the part before it and one about a function of it" (dep (.bound 0)) (dep (.app (.var "f") (.bound 0))) other,
    -- which parts a part names is part of the type, also where the value is
    -- the same at every value of them
    same "a part that names the one before it, for a value that does not depend on it" (dep constant) (dep (.nat 0)) other,
    moves "a tuple by value at a type whose part names the one before it for nothing" (dep constant) (dep (.nat 0)) "ok",
    copies "a pointer to a tuple whose part names the one before it for nothing" (.ptr (dep constant)) (.ptr (dep (.nat 0)))
      "core.check.return",
    copies "a pointer to a tuple, its value argument written in another way" (.ptr (dep (apps (c "Nat.add") [.nat 0, .nat 0])))
      (.ptr (dep (.nat 0))) "ok",
    -- a type that names records has no exact type
    is "a type argument whose own argument is a type of the logic" (.named "Kept" [] [nat] []) (name 0) "core.type.exact",
    is "a pointer to such a type" (.ptr (.named "Kept" [] [nat] [])) (name 0) "core.type.exact",
    moves "such a type outside type arguments" (.named "Kept" [] [nat] []) (.named "Kept" [] [nat] []) "ok",
    { moves "a parameter marked as a proof that is a number" u8 u8 "core.type.exact" with
        structs := [{ tag with proofIndices := ["i"] }] } ]

/-- Types of the logic as parts of other types, told apart by their forms
where they are one to proofs (`core.type.logical`). A form is a mark that
proofs do not see, so most of these are marks on `Nat`. -/
def logicFormCases (P : Program) : List TraitCase :=
  let nat := c "Nat"
  let nat8 := intTy 8 false
  let usize : Ty := .int 64 false true
  let u64 : Ty := .int 64 false false
  -- `struct Shown<T> { v: T }` with the model `List<ModelOf<T>>`, whose
  -- definition gives the empty list
  let shownOwn : OwnModel :=
    { ty := listTy 1 (.var (modelName "T")), fn := "shown_model", form := .parts [.model (.param "T")] }
  let shown : StructDecl := { wrapDecl with name := "Shown", own := some shownOwn }
  let shownDef : ProofKernel.Definition :=
    let L := typeVarContext (2 ^ 63 - 1) "T"
    let snaps := ({ P with structs := [shown] }.withSnapshots).types
    let (names, types) := telescope snaps L
    let shape : KTm := .shapeTy (.named "Shown" (.ofList [.var "T"]))
    let M : KTm := .var (modelName "T")
    match lower snaps L names [] (.lam shape (.app (c "List.Nil" [1]) M)), lower snaps L names [] (.pi shape (listTy 1 M)) with
    | .ok v, .ok t => { name := "shown_model", type := closePi types t, value := closeLam types v }
    | _, _ => { name := "shown_model", type := .sort 0, value := .sort 0 }
  -- `struct Marked<T> { b: bool }`
  let marked : StructDecl := { name := "Marked", typeParams := [{ name := "T" }], fields := [("b", .bool)], plain := true, copy := true }
  let markedOf (T : Ty) : Ty := .named "Marked" [T] [] []
  let structs := [wrapDecl, shown, marked]
  let shownOf (T : Ty) : Ty := .named "Shown" [T] [] []
  let P := { P with structs, definitions := P.definitions ++ [shownDef] }.withSnapshots
  let as (A : KTm) (form : Form KTm KTy) : Ty := .logical (.ty A) form
  let logicalNat := as nat .plain
  let exact (T : Ty) : KTm := .app (exactTerm P T) unitTy
  let eqE (a b : KTm) := apps (c "Eq" [2]) [c "ExactType", a, b]
  let base : TraitCase :=
    { name := "", structs, definitions := [shownDef], expect := "ok", sig := { params := [], ret := .owned .bool }, body := retBool true }
  let sameSig : Sig :=
    { typeParams := [{ name := "T" }, { name := "U" }], params := [], ret := .owned .bool
      needs := [{ name := "h", ty := .ty (eqE (exactVar "T") (exactVar "U")) }] }
  let call (types : List Ty) (E : KTm) : S :=
    .var "r" .bool
      (.assign (loc "r") (.call { callee := .fn "f", types } [] [.term (apps (c "Eq.refl" [2]) [c "ExactType", E])] [] [])
        (.ret (.copy (loc "r")) []))
  let f (sig : Sig) : TraitCase :=
    { base with fns := [("pair_get", pairGetSig), ("f", sig)], bodies := [("pair_get", pairGetBody), ("f", retBool true)] }
  let same (name : String) (T U : Ty) (expect : String := "ok") : TraitCase :=
    { f sameSig with name, body := call [T, U] (exact T), expect }
  let other := "core.check.call"
  -- `fn f<T>() needs(@(E === E))` for the exact type `E` of `G`, which
  -- mentions `T`, called at `X` with a proof about that of `GX`, `G` there
  let at_ (name : String) (G X GX : Ty) (expect : String := "ok") : TraitCase :=
    let E := exact G
    { f { typeParams := [{ name := "T" }], params := [], ret := .owned .bool, needs := [{ name := "h", ty := .ty (eqE E E) }] } with
      name, body := call [X] (exact GX), expect }
  let T : Ty := .param "T"
  let list (A : KTm) (form : Form KTm KTy) : Ty := as (listTy 1 A) (.parts [form])
  let modelT := as (.var (modelName "T")) (.model T)
  let snapT := as (.var "T") (.snap T)
  let moves (name : String) (from_ to : Ty) (expect : String) : TraitCase :=
    { base with name, sig := { params := [("x", .val, from_)], ret := .owned to }, body := .ret (.copy (loc "x")) [], expect }
  -- `impl<T> Flag for X`, for each of `heads`, by the function `model_get<T>(x: &X) -> bool`
  let heads (name : String) (heads : List Ty) (expect : String := "ok") : TraitCase :=
    let get (i : Nat) := s!"model_get{i}"
    let numbered := heads.zipIdx
    { base with
      name, expect
      impls := numbered.map fun (ty, i) =>
        { name := s!"flag_model{i}", typeParams := [{ name := "T" }], ty, trait := "Flag", witness := star
          assocTys := [("Out", .bool)], members := [("get", get i)] }
      fns := ("pair_get", pairGetSig) ::
        numbered.map fun (ty, i) => (get i, { typeParams := [{ name := "T" }], params := [("x", .shr, ty)], ret := .owned .bool })
      bodies := ("pair_get", pairGetBody) :: numbered.map fun (_, i) => (get i, retBool true) }
  let modelOf (X : Ty) : Ty := as (modelImage P X) (.model X)
  [ heads "an implementation for the model of a generic struct" [modelOf (wrapOf T)],
    heads "two implementations for the model of a generic struct" [modelOf (wrapOf T), modelOf (wrapOf T)] "core.check.trait",
    -- for `bool` both are for `List<bool>`
    heads "implementations for the model and the snapshot type of a parameter in lists"
      [list (.var (modelName "T")) (.model T), list (.var "T") (.snap T)] "core.check.trait",
    same "one model twice" (as nat (.model (wrapOf usize))) (as nat (.model (wrapOf usize))),
    same "models of two types" (as nat (.model (wrapOf usize))) (as nat (.model (wrapOf u64))) other,
    same "a type's model and its snapshot type" (as nat (.model (wrapOf u8))) (as nat (.snap (wrapOf u8))) other,
    same "a model and the type that it is to proofs" (as nat (.model (wrapOf u8))) logicalNat other,
    same "the model of an integer type is `Nat`" (as nat (.model u8)) logicalNat,
    same "the snapshot type of a snapshot type" (as nat8 (.snap (as nat8 (.snap u8)))) (as nat8 (.snap u8)),
    same "`Snap<usize>` and `Snap<u64>`" (as (intTy 64 false) (.snap usize)) (as (intTy 64 false) (.snap u64)),
    same "the model of a slice is the list of models" (as (listTy 1 nat) (.model (.slice (wrapOf u8)))) (list nat (.model (wrapOf u8))),
    same "the model of a tuple is the tuple of models" (as unitTy (.model (.tuple [u8, wrapOf u8])))
      (as unitTy (.parts [.plain, .model (wrapOf u8)])),
    same "the snapshot type of a tuple is not the tuple of them" (as unitTy (.snap (.tuple [logicalNat, logicalNat])))
      (as unitTy (.self (.tuple [logicalNat, logicalNat]))) other,
    same "the model of a pointer is the pointer" (as nat (.model (.ptr u8))) (as nat (.self (.ptr u8))),
    -- a handle is the value it leads to (`types.static`)
    same "the snapshot type of a handle is the value's" (as nat8 (.snap (.static u8))) (as nat8 (.snap u8)),
    same "the model of a handle is the value's" (as nat (.model (.static (wrapOf u8)))) (as nat (.model (wrapOf u8))),
    same "lists of handles and of values" (list nat8 (.self (.static u8))) (list nat8 (.self u8)) other,
    at_ "a parameter's snapshot type at a handle" (.ptr snapT) (.static u8) (.ptr (as nat8 (.snap u8))),
    same "lists of models of two types" (list nat (.model (wrapOf usize))) (list nat (.model (wrapOf u64))) other,
    same "lists of a type and of its snapshots" (list nat8 (.self u8)) (list nat8 (.snap u8)) other,
    same "the model that a type declares" (as (listTy 1 nat) (.model (shownOf u8))) (list nat .plain),
    same "the model that a type declares, of another type's model" (as (listTy 1 nat) (.model (shownOf (wrapOf u8)))) (list nat .plain) other,
    same "two types with one mark" (as nat (.model (wrapOf u8))) (as boolTy (.model (wrapOf u8))) other,
    -- the exact type of a type in generic code, at a type argument
    at_ "a parameter's model at a struct" (.ptr modelT) (wrapOf u8) (.ptr (as (modelImage P (wrapOf u8)) (.model (wrapOf u8)))),
    at_ "a parameter's model at another struct" (.ptr modelT) (wrapOf usize) (.ptr (as nat (.model (wrapOf u64)))) other,
    at_ "a parameter's model at an integer type" (.ptr modelT) u8 (.ptr logicalNat),
    at_ "a parameter's snapshot type at a type of the logic" (.ptr snapT) logicalNat (.ptr logicalNat),
    at_ "a list of a parameter at `bool`" (.ptr (list (.var "T") (.self T))) .bool (.ptr (list boolTy .plain)),
    at_ "a list of a parameter's snapshots at `bool`" (.ptr (list (.var "T") (.snap T))) .bool (.ptr (list boolTy .plain)),
    at_ "a list of a parameter at a tuple" (.ptr (list (.var "T") (.self T))) (.tuple [logicalNat, logicalNat])
      (.ptr (list (image P (.tuple [logicalNat, logicalNat])) (.parts [.plain, .plain]))),
    at_ "a list of a parameter's models at a type that declares its own" (.ptr (list (.var (modelName "T")) (.model T))) (shownOf u8)
      (.ptr (list (listTy 1 nat) (.parts [.plain]))),
    -- a value is of the type that it is to proofs, a type's argument is not
    moves "a value of a type of the logic at another form" (as nat (.model (wrapOf u8))) logicalNat "ok",
    moves "a struct of a type of the logic at another form" (markedOf (as nat (.model (wrapOf u8)))) (markedOf logicalNat) "core.check.return",
    moves "a struct of a type of the logic at a form written in another way" (markedOf (as nat (.model u8))) (markedOf logicalNat) "ok" ]

/-- What no term is known for differs from type to type (`unknownOf`). A
function gives a value of a type about its type argument, and another takes
one: the value is accepted at the type it was made for and at no other. -/
def unknownCases (P : Program) : List TraitCase :=
  let next : TraitDecl :=
    { name := "Next", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)), assocs := ["Out", "Two"]
      assocBounds := [("Out", "Next"), ("Two", "Next")] }
  let into (name : String) : TraitDecl :=
    { name, interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["A"] }
  -- `struct Sized<; n: Nat>`, `struct Exact<; e: ExactType>`, `struct Kept<; A: Type>`
  let about (name : String) (A : KTm) : StructDecl := { name, indices := [("x", .ty A)], fields := [("b", .bool)], plain := true }
  let structs := [about "Sized" (c "Nat"), about "Exact" (c "ExactType"), about "Kept" (.sort 1)]
  let sized (layout : KTm) : Ty := .named "Sized" [] [apps (c "Layout.size") [.nat P.maxSize, layout]] []
  let exact (e : KTm) : Ty := .named "Exact" [] [.app e unitTy] []
  let kept (A : KTm) : Ty := .named "Kept" [] [A] []
  let P := { P with structs, traits := [next, into "Into", into "Onto"], scope := [{ name := "F", bounds := ["Next"] }] }
  let case (name : String) (ofT ofMade : Ty) (made taken : Ty) (expect : String) : TraitCase :=
    { name, structs, traits := P.traits, expect
      fns := [("pair_get", pairGetSig), ("make", { typeParams := [{ name := "T" }], params := [], ret := .owned ofT }),
        ("take", { typeParams := [{ name := "T" }], params := [("t", .val, ofT)], ret := .owned .bool })]
      sig := { typeParams := P.scope, params := [], ret := .owned .bool }
      body := .var "t" ofMade
        (.assign (loc "t") (.call { callee := .fn "make", types := [made] } [] [] [] [])
          (.var "r" .bool
            (.assign (loc "r") (.call { callee := .fn "take", types := [taken] } [.val (.move (loc "t"))] [] [] [])
              (.ret (.copy (loc "r")) [])))) }
  -- `Any<|S: Into<u8>| -> Ptr<S>>`, and with `Onto<u8>` too, one table larger
  let one : Ty := .any [([("Into", [u8], [])], false)] [] (.ptr (.param (anyBinder 0 0)))
  let both : Ty := .any [([("Into", [u8], []), ("Onto", [u8], [])], false)] [] (.ptr (.param (anyBinder 0 0)))
  -- `<<F as Next>::Out as Next>::Out` and `<<F as Next>::Out as Next>::Two`
  let out : Ty := .assoc "Next" "Out" [.param "F"] [] []
  let outOut : Ty := .assoc "Next" "Out" [out] [] []
  let outTwo : Ty := .assoc "Next" "Two" [out] [] []
  let sizes := fun T => sized (layoutTerm P T)
  let exacts := fun T => exact (exactTerm P T)
  let snaps := fun T => kept (image P T)
  let ofSize := sized (.var (layoutName "T"))
  let ofExact := exact (.var (exactName "T"))
  let ofSnap := kept (.var "T")
  let other := "core.check.call"
  [ case "one trait value's size" ofSize (sizes one) one one "ok",
    case "two trait values' sizes" ofSize (sizes one) one both other,
    case "the size of one associated type of an associated type" ofSize (sizes outOut) outOut outOut "ok",
    case "the sizes of two associated types of an associated type" ofSize (sizes outOut) outOut outTwo other,
    case "the exact type of one of them" ofExact (exacts outOut) outOut outOut "ok",
    case "the exact types of two of them" ofExact (exacts outOut) outOut outTwo other,
    case "the exact types of pointers to two of them" ofExact (exacts (.ptr outOut)) (.ptr outOut) (.ptr outTwo) other,
    case "the snapshot type of one of them" ofSnap (snaps outOut) outOut outOut "ok",
    case "the snapshot types of two of them" ofSnap (snaps outOut) outOut outTwo other ]

/-- Admission order (`core.syntax.decls`): an inductive type whose
constructor names a definition is admitted after it, and a definition
names only what is admitted before it. -/
def orderCases : List TraitCase :=
  let alias : ProofKernel.Definition := { name := "Alias", type := .sort 1, value := .constant "Nat" [] }
  let holder (after : Option String) : ProofKernel.Inductive :=
    { name := "Holder", params := 0, type := .sort 1, after
      ctors := [{ name := "Holder.mk", type := .pi (.constant "Alias" []) (.constant "Holder" []) }] }
  let useHolder : ProofKernel.Definition := { name := "UseHolder", type := .sort 1, value := .constant "Holder" [] }
  let case (name : String) (definitions : List ProofKernel.Definition)
      (inductives : List ProofKernel.Inductive) (expect : String) : TraitCase :=
    { name, sig := { params := [], ret := .owned .bool }, body := retBool true, expect
      definitions, inductives }
  [case "a type admitted after the definition its constructor names" [alias] [holder "Alias"] "ok",
   case "a type admitted before the definition its constructor names" [alias] [holder none] "core.syntax.decls",
   case "a definition after the type it names" [alias, useHolder] [holder "Alias"] "ok",
   case "a definition before the type it names" [alias, useHolder] [holder "UseHolder"] "core.syntax.decls",
   case "types listed in another order than they are admitted" [alias, useHolder]
     [holder "Alias", { holder none with name := "Other", ctors := [] }] "ok",
   case "a type after a definition that is not there" [alias] [holder "Missing"] "core.syntax.decls"]

def extCases : List TraitCase :=
  let nat := c "Nat"
  let case (name : String) (fact proof : KTm) (expect : String) : TraitCase :=
    { name, sig := { params := [], ret := .owned .bool, gives := [("pf", .ty fact)] }
      body := .ret (.const (.bool true)) [.term proof], expect }
  let eq (ty x y : KTm) := apps (c "Eq" [1]) [ty, x, y]
  [case "functions equal everywhere are equal"
     (.pi (.sort 1) (.pi (.sort 1) (.pi (.pi (.bound 1) (.bound 1)) (.pi (.pi (.bound 2) (.bound 2))
       (.pi (.pi (.bound 3) (eq (.bound 3) (apps (.bound 2) [.bound 0]) (apps (.bound 1) [.bound 0])))
         (eq (.pi (.bound 4) (.bound 4)) (.bound 2) (.bound 1)))))))
     (c "funext" [1,1]) "ok",
   -- `fun x => x` and itself, pointwise by `Eq.refl`
   case "funext applies to a pointwise proof" (eq (.pi nat nat) (.lam nat (.bound 0)) (.lam nat (.bound 0)))
     (apps (c "funext" [1,1]) [nat, nat, .lam nat (.bound 0), .lam nat (.bound 0),
       .lam nat (apps (c "Eq.refl" [1]) [nat, .bound 0])]) "ok",
   case "funext is for functions between types, not between universes"
     (eq (.pi (.sort 1) (.sort 1)) (.lam (.sort 1) (.bound 0)) (.lam (.sort 1) (.bound 0)))
     (apps (c "funext" [1,1]) [.sort 1, .sort 1, .lam (.sort 1) (.bound 0), .lam (.sort 1) (.bound 0),
       .lam (.sort 1) (apps (c "Eq.refl" [2]) [.sort 1, .bound 0])]) "core.check.join"]

/-! ## Declared propositions (RFC 0070, `core.decl.prop`) -/

/-- Each case declares propositions and definitions over them; `main` does
nothing. The propositions, as source writes them:

```
logic fn step(a: Nat, b: Nat) -> Prop { b === a + 1 }

prop Reachable(from: Nat, to: Nat) {
    Same => { from === to }
    Via(middle: Nat) => { step(from, middle) && Reachable(middle, to) }
}
prop Below(x: Nat) { Intro => { forall |y: Nat| y < x ==> Below(y) } }
prop Never(n: Nat) {}
```
-/
def propCases : List TraitCase :=
  let nat := Integers.nat
  let prop := Integers.prop
  let ap (f : String) (args : List Integers.N) : Integers.N := Integers.ap (.c f) args
  let eqNat (a b : Integers.N) : Integers.N := Integers.ap (.c "Eq" [1]) [nat, a, b]
  let v (x : String) : Integers.N := .v x
  let pis (binders : List (String × Integers.N)) (b : Integers.N) : Integers.N :=
    binders.foldr (fun (x, A) b => .pi x A b) b
  let lams (binders : List (String × Integers.N)) (b : Integers.N) : Integers.N :=
    binders.foldr (fun (x, A) b => .lam x A b) b
  let declare (name : String) (params : Nat) (type : Integers.N) (ctors : List (String × Integers.N))
      (after : Option String := none) : ProofKernel.Inductive :=
    { name, params, type := type.close [], after
      ctors := ctors.map fun (c, t) => { name := s!"{name}.{c}", type := t.close [] } }
  let relation := pis [("from", nat), ("to", nat)] prop
  let step := Integers.defn "step" relation
    (lams [("a", nat), ("b", nat)] (eqNat (v "b") (Integers.succ (v "a"))))
  let R (a b : Integers.N) := ap "Reachable" [a, b]
  let ends := [("from", nat), ("to", nat)]
  let same := ("Same", pis (ends ++ [("eq", eqNat (v "from") (v "to"))]) (R (v "from") (v "to")))
  let viaBinders := ends ++ [("middle", nat), ("step", ap "step" [v "from", v "middle"]),
    ("rest", R (v "middle") (v "to"))]
  let reachable := declare "Reachable" 0 relation
    [same, ("Via", pis viaBinders (R (v "from") (v "to")))] (after := "step")
  let below := declare "Below" 0 (.pi "x" nat prop)
    [("Intro", pis [("x", nat), ("all", pis [("y", nat), ("lt", ap "Nat.le" [Integers.succ (v "y"), v "x"])]
      (ap "Below" [v "y"]))] (ap "Below" [v "x"]))]
  let never := declare "Never" 1 (.pi "n" nat prop) []
  let equal := declare "Equal" 0 relation
    [("Refl", pis (ends ++ [("eq", eqNat (v "from") (v "to"))]) (ap "Equal" [v "from", v "to"]))]
  let case (name : String) (inductives : List ProofKernel.Inductive)
      (definitions : List ProofKernel.Definition) (expect : String) : TraitCase :=
    { name, inductives, definitions, sig := { ret := .owned .bool }, body := retBool true, expect }
  let refl (a : Integers.N) := Integers.ap (.c "Eq.refl" [1]) [nat, a]
  -- `Reachable(0, 1)`, built with one step
  let one := Integers.defn "one" (R (.nat 0) (.nat 1))
    (ap "Reachable.Via" [.nat 0, .nat 1, .nat 1, refl (.nat 1), ap "Reachable.Same" [.nat 1, .nat 1, refl (.nat 1)]])
  let skipped := Integers.defn "skipped" (R (.nat 0) (.nat 1))
    (ap "Reachable.Via" [.nat 0, .nat 1, .nat 0, refl (.nat 0), ap "Reachable.Same" [.nat 1, .nat 1, refl (.nat 1)]])
  -- transitivity, by induction on the first proof
  let toC (a : String) := R (v a) (v "c")
  let transType := pis [("a", nat), ("b", nat), ("c", nat), ("ab", R (v "a") (v "b")), ("bc", toC "b")] (toC "a")
  let trans (via : Integers.N) := Integers.defn "trans" transType
    (lams [("a", nat), ("b", nat), ("c", nat), ("ab", R (v "a") (v "b"))]
      (ap "Reachable.rec" [
        lams (ends ++ [("h", R (v "from") (v "to"))]) (.pi "bc" (toC "to") (toC "from")),
        lams (ends ++ [("eq", eqNat (v "from") (v "to"))])
          (Integers.ap (.c "Eq.rec" [0, 1]) [nat, v "from",
            lams [("x", nat), ("_", eqNat (v "from") (v "x"))] (.pi "bc" (toC "x") (toC "from")),
            .lam "bc" (toC "from") (v "bc"), v "to", v "eq"]),
        lams (viaBinders ++ [("ih", .pi "bc" (toC "to") (toC "middle")), ("bc", toC "to")]) via,
        v "a", v "b", v "ab"]))
  let viaIh := ap "Reachable.Via" [v "from", v "c", v "middle", v "step", .app (v "ih") (v "bc")]
  let viaRest := ap "Reachable.Via" [v "from", v "c", v "middle", v "step", v "rest"]
  -- a self-reference under a function: the hypothesis is one for each `y`
  let again := Integers.defn "again" (pis [("x", nat), ("h", ap "Below" [v "x"])] (ap "Below" [v "x"]))
    (.lam "x" nat (ap "Below.rec" [
      lams [("x", nat), ("h", ap "Below" [v "x"])] (ap "Below" [v "x"]),
      lams [("x", nat),
        ("all", pis [("y", nat), ("lt", ap "Nat.le" [Integers.succ (v "y"), v "x"])] (ap "Below" [v "y"])),
        ("ih", pis [("y", nat), ("lt", ap "Nat.le" [Integers.succ (v "y"), v "x"])] (ap "Below" [v "y"]))]
        (ap "Below.Intro" [v "x", v "ih"]),
      v "x"]))
  let anything := Integers.defn "anything" (pis [("n", nat), ("h", ap "Never" [v "n"])] (.c "False"))
    (lams [("n", nat), ("h", ap "Never" [v "n"])]
      (ap "Never.rec" [v "n", .lam "h" (ap "Never" [v "n"]) (.c "False"), v "h"]))
  -- a value taken out of a proof, with and without a universe for the motive
  let value (levels : List Nat) := Integers.defn "value"
    (pis [("a", nat), ("b", nat), ("h", ap "Equal" [v "a", v "b"])] nat)
    (lams [("a", nat), ("b", nat), ("h", ap "Equal" [v "a", v "b"])]
      (Integers.ap (.c "Equal.rec" levels) [
        lams (ends ++ [("h", ap "Equal" [v "from", v "to"])]) nat,
        lams (ends ++ [("eq", eqNat (v "from") (v "to"))]) (v "from"), v "a", v "b", v "h"]))
  let symmetric := Integers.defn "symmetric"
    (pis [("a", nat), ("b", nat), ("h", ap "Equal" [v "a", v "b"])] (eqNat (v "a") (v "b")))
    (.lam "a" nat (.lam "b" nat (ap "Equal.rec" [
        lams (ends ++ [("h", ap "Equal" [v "from", v "to"])]) (eqNat (v "from") (v "to")),
        lams (ends ++ [("eq", eqNat (v "from") (v "to"))]) (v "eq"), v "a", v "b"])))
  let unary (name : String) (params : Nat) (arm : Integers.N) := declare name params (.pi "n" nat prop)
    [("Arm", pis [("n", nat), ("h", arm)] (ap name [v "n"]))]
  let bad := "core.syntax.decls"
  [case "a recursive relation that uses a definition, and a proof of it" [reachable] [step, one] "ok",
   case "a step to the wrong state" [reachable] [step, skipped] bad,
   case "a proof by induction, with an index that changes" [reachable] [step, trans viaIh] "ok",
   case "an induction that uses the part where its hypothesis is needed" [reachable] [step, trans viaRest] bad,
   case "a relation admitted before the definition it uses" [{ reachable with after := none }] [step] bad,
   case "a proposition after a definition that is not there" [{ never with after := "none_such" }] [] bad,
   case "an index that changes, declared as a parameter" [{ reachable with params := 2 }] [step] bad,
   case "a self-reference under forall and implication" [below] [again] "ok",
   case "a self-reference left of an implication"
     [unary "Bad" 1 (.pi "h" (ap "Bad" [v "n"]) (eqNat (v "n") (v "n")))] [] bad,
   case "a self-reference inside a disjunction"
     [unary "Bad" 1 (ap "Or" [eqNat (v "n") (.nat 0), ap "Bad" [v "n"]])] [] bad,
   case "a self-reference in its own argument"
     [declare "Bad" 0 (.pi "p" prop prop)
       [("Arm", pis [("p", prop), ("h", ap "Bad" [ap "Bad" [v "p"]])] (ap "Bad" [v "p"]))]] [] bad,
   case "a proposition with no arms proves anything" [never] [anything] "ok",
   case "a proof used to prove a proposition" [equal] [symmetric] "ok",
   case "a proof used to compute a value" [equal] [value []] bad,
   case "a proof used to compute a value, at a universe Lean would allow" [equal] [value [1]] bad]

/-- The library's `Charter` bound to the prelude's (`core.check.bound`). -/
def boundCases : List TraitCase :=
  let arr : Ty := .array u8 (.lit 2)
  let E := intTy 8 false
  let snd : KTm := apps (c "PSigma.snd" [1, 0]) [listTy 1 E, arrayRange 1 E (.nat 2), v "b"]
  let main : Sig :=
    { params := [("b", .val, arr)], ret := .owned .bool, gives := [("pf", .ty (arrayLenIs 2))] }
  let case (name : String) (bound : List (String × BoundDecl)) (expect : String) : TraitCase :=
    { name, sig := main, body := .ret (.const (.bool true)) [.term snd], expect, bound }
  let T := Shares.charterTrait
  [case "the library's charter declared as the prelude's" [("Charter", .trait T)] "ok",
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
  let n := listLen 1 E (seqList 1 E (sliceRange width 1 E) (v "s"))
  let size := CTy.int width false true
  { name := s!"slice length at {width} bits"
    sig := { params := [("s", .shr, .slice u8)], ret := .owned size
             gives := [("pf", .ty (eq (c "Nat") (intModel width false "result") n))] }
    body := .var "r" size (.assign (loc "r") (.len (loc "s"))
      (.ret (.copy (loc "r")) [.term (refl (c "Nat") n)]))
    expect := "ok" }

/-- A range that covers an array has the array's contents
(`core.check.element`, `core.check.call.part`). `take` leaves the elements
of `s` in `x`, and `main` states what an array lent to it then holds. -/
def coverCases : List TraitCase :=
  let E := intTy 32 false
  let arr (n : Len) : Ty := .array u32 n
  let three := arr (.lit 3)
  let listOf (T : Ty) (t : KTm) : KTm :=
    match T with
    | .array _ n => seqList 1 E (arrayRange 1 E (lenTm n)) t
    | _ => seqList 1 E (sliceRange 64 1 E) t
  let sl : Ty := .slice u32
  let same (a b : KTm) : KTy := .ty (eq (listTy 1 E) a b)
  /- `fn take(x: &mut [u32], s: &[u32]) -> ((); h: @(final x's elements = s's))` -/
  let take : Sig :=
    { params := [("x", .mut, sl), ("s", .shr, sl)], ret := .owned (.tuple [])
      gives := [("h", same (listOf sl (v (finalName "x"))) (listOf sl (v "s")))] }
  /- `fn take2(p: &mut ([u32], [u32]), s: &[u32])`, which does so with `p.0` -/
  let take2 : Sig :=
    { params := [("p", .mut, .tuple [sl, sl]), ("s", .shr, sl)], ret := .owned (.tuple [])
      gives := [("h", same (listOf sl (.field (v (finalName "p")) "0")) (listOf sl (v "s")))] }
  let inside (lo hi n : Nat) : KTm :=
    apps (c "And.intro") [natLe (.nat lo) (.nat hi), natLe (.nat hi) (.nat n),
      embed (numeralLe lo hi), embed (numeralLe hi n)]
  let part (p : Place KTm KTy) (lo hi : Nat) (n : Nat := 3) : Place KTm KTy :=
    .range p (ixc lo) (ixc hi) (inside lo hi n)
  let fns := [("pair_get", pairGetSig), ("take", take), ("take2", take2)]
  let call (f : String) (as : List (Arg KTm KTy)) (h : String) (us : List KTm) (rest : S) : S :=
    .var ("u" ++ h) (.tuple []) (.assign (loc ("u" ++ h)) (.call { callee := .fn f } as [] [h] us) rest)
  let done (h : KTm) : S := .ret (.const .unit) [.term h]
  let main (ps : List (String × Mode × Ty)) (a b : KTm) : Sig :=
    { params := ps, ret := .owned (.tuple []), gives := [("pf", same a b)] }
  let fin (x : String) := v (finalName x)
  let case (name : String) (sig : Sig) (body : S) (expect : String) : TraitCase :=
    { name, fns, sig, body, expect }
  let lent := [("a", Mode.mut, three), ("s", .shr, sl)]
  let left := main lent (listOf three (fin "a")) (listOf sl (v "s"))
  let read := [("a", Mode.shr, three), ("b", .mut, sl)]
  let pair := .tuple [three, .bool]
  let rows := arr (.lit 3)
  let grid : Ty := .array rows (.lit 2)
  let gridE := seqTy 1 E (arrayRange 1 E (.nat 3))
  let row (t : KTm) (i : Nat) (h : KTm) : KTm :=
    apps (c "List.get" [1]) [gridE, seqList 1 gridE (arrayRange 1 gridE (.nat 2)) t, .nat i, h]
  let n : Len := .param "n"
  let wide := arr n
  [ case "an array lent whole as a slice holds what the callee left" left
      (call "take" [.mut (part (loc "a") 0 3), .shr (loc "s")] "h" [] (done (v "h"))) "ok",
    case "an array lent whole, said to keep its old elements"
      (main lent (listOf three (fin "a")) (listOf three (v "a")))
      (call "take" [.mut (part (loc "a") 0 3), .shr (loc "s")] "h" [] (done (v "h"))) "core.check.join",
    case "an array of which a range is lent does not hold only what the callee left" left
      (call "take" [.mut (part (loc "a") 0 2), .shr (loc "s")] "h" [] (done (v "h"))) "core.check.join",
    case "a range that starts past the first element does not cover its array" left
      (call "take" [.mut (part (loc "a") 1 3), .shr (loc "s")] "h" [] (done (v "h"))) "core.check.join",
    case "a range past the end of its array" left
      (call "take" [.mut (part (loc "a") 0 4), .shr (loc "s")] "h" [] (done (v "h"))) "core.check.element",
    case "an array read whole as a slice has its own elements"
      (main read (listOf sl (fin "b")) (listOf three (v "a")))
      (call "take" [.mut (loc "b"), .shr (part (loc "a") 0 3)] "h" [] (done (v "h"))) "ok",
    case "a range of an array read as a slice has not all its elements"
      (main read (listOf sl (fin "b")) (listOf three (v "a")))
      (call "take" [.mut (loc "b"), .shr (part (loc "a") 0 2)] "h" [] (done (v "h"))) "core.check.join",
    case "a range of an array read as a slice has the elements of that range"
      (main read (listOf sl (fin "b"))
        (apps (c "List.drop" [1]) [E, .nat 0, apps (c "List.take" [1]) [E, .nat 2, listOf three (v "a")]]))
      (call "take" [.mut (loc "b"), .shr (part (loc "a") 0 2)] "h" [] (done (v "h"))) "ok",
    -- `new` holds and `old` does not: were the array not covered, the
    -- message would name `new`, and the compiler's checker is compared on
    -- the message
    case "an array of a const length lent whole, said to keep its old elements"
      { typeParams := [{ name := "n", const := true }], params := [("a", .mut, wide), ("s", .shr, sl)]
        ret := .owned (.tuple [])
        gives := [("new", same (listOf wide (fin "a")) (listOf sl (v "s"))),
          ("old", same (listOf wide (fin "a")) (listOf wide (v "a")))] }
      (call "take" [.mut (.range (loc "a") (.const (.int 0 64 false true)) (.param "n")
          (apps (c "And.intro") [natLe (.nat 0) (lenTm n), natLe (lenTm n) (lenTm n),
            apps (c "Nat.zero_le'") [lenTm n], .app (c "Nat.le.refl") (lenTm n)])),
        .shr (loc "s")] "h" [] (.ret (.const .unit) [.term (v "h"), .term (v "h")])) "core.check.join",
    case "a range up to a value only proved to be the length does not cover the array"
      { params := [("a", .mut, three), ("k", .val, .int 64 false false), ("s", .shr, sl)]
        needs := [{ name := "e", ty := .ty (andProp (natLe (.nat 0) (intModel 64 false "k"))
            (natLe (intModel 64 false "k") (.nat 3))) },
          { name := "q", ty := .ty (eq (c "Nat") (intModel 64 false "k") (.nat 3)) }]
        ret := .owned (.tuple [])
        gives := [("pf", same (listOf three (fin "a")) (listOf sl (v "s")))] }
      (call "take" [.mut (.range (loc "a") (ixc 0) (.copy (loc "k")) (v "e")), .shr (loc "s")] "h" []
        (done (v "h"))) "core.check.join",
    case "an array in a tuple lent whole as a slice"
      (main [("a", .mut, pair), ("s", .shr, sl)] (listOf three (.field (fin "a") "0")) (listOf sl (v "s")))
      (call "take" [.mut (part (.field (loc "a") "0") 0 3), .shr (loc "s")] "h" [] (done (v "h"))) "ok",
    case "an array lent whole through a hold of it" left
      (.hold "x" true (loc "a") [] (call "take" [.mut (part (loc "x") 0 3), .shr (loc "s")] "h" []
        (.release "x" [] (done (v "h"))))) "ok",
    case "an array used while a range of the whole of it is lent" left
      (call "take" [.mut (part (loc "a") 0 3), .shr (part (loc "a") 0 3)] "h" [] (done (v "h")))
      "core.check.apart",
    case "one array of an array lent whole as a slice, not another"
      (main [("a", .mut, grid), ("s", .shr, sl)]
        (listOf rows (row (fin "a") 1 (apps (c "List.index_lt" [1]) [gridE,
          seqList 1 gridE (arrayRange 1 gridE (.nat 2)) (fin "a"), .nat 1, .nat 2, embed (numeralLe 2 2),
          seqProof 1 gridE (arrayRange 1 gridE (.nat 2)) (fin "a")]))) (listOf sl (v "s")))
      (call "take" [.mut (part (.elem (loc "a") (ixc 0) (embed (numeralLe 1 2))) 0 3), .shr (loc "s")]
        "h" [] (done (v "h"))) "core.check.join",
    case "an array lent whole in a tuple of places"
      (main [("a", .mut, three), ("b", .mut, sl), ("s", .shr, sl)]
        (listOf three (fin "a")) (listOf sl (v "s")))
      (call "take2" [.muts [part (loc "a") 0 3, loc "b"], .shr (loc "s")] "h" [] (done (v "h"))) "ok",
    case "the other place of a tuple of places does not hold it"
      (main [("a", .mut, three), ("b", .mut, sl), ("s", .shr, sl)]
        (listOf sl (fin "b")) (listOf sl (v "s")))
      (call "take2" [.muts [part (loc "a") 0 3, loc "b"], .shr (loc "s")] "h" [] (done (v "h")))
      "core.check.join" ]

/-- What an accessor yields when its place is held as a descriptor, the
address of its data and a length: a slice, text, or a struct around a slice.
`caller` holds the place that `back` yields and reads its length. -/
def descriptorCases : List TraitCase :=
  let case (name : String) (t : Ty) (ex : Bool) (p : Place KTm KTy → Place KTm KTy) : TraitCase :=
    let mode : Mode := if ex then .mut else .shr
    let lend : Arg KTm KTy := if ex then .mut (loc "x") else .shr (loc "x")
    { name, structs := [wrapDecl]
      fns := [("pair_get", pairGetSig),
        ("back", { params := [("x", mode, t)], ret := .places [(ex, t)] })]
      bodies := [("pair_get", pairGetBody), ("back", .retPlaces [loc "x"] [])]
      sig := { params := [("x", mode, t)], ret := .owned usz }
      body := .var "r" usz (.holdCall "y" { callee := .fn "back" } [lend] [] [] []
        (.assign (loc "r") (.len (p (loc "y"))) (.release "y" [] (.ret (.copy (loc "r")) []))))
      expect := "ok" }
  [ case "an accessor yields a slice" (.slice u32) false id,
    case "an accessor yields a slice exclusively" (.slice u32) true id,
    case "an accessor yields text" .str false id,
    case "an accessor yields a struct around a slice" (wrapOf (.slice u32)) false (.field · "v"),
    case "an accessor yields a struct around a slice exclusively" (wrapOf (.slice u32)) true
      (.field · "v") ]

/-- Tuples and arrays that hold a `Note` are at its level, one above ordinary
types, and so are the models of their values
(`types.logical.model.structural`): a call to `seen` states a fact about the
model of `p`. -/
def sequenceModelAtItsLevelCases : List TraitCase :=
  let base := flipCase [] [] "ok" "" (own := true)
  let note : Ty := .named "Note" [] [] []
  let at_ (u : ProofKernel.Univ) (A t : KTm) : KTm := apps (.const "Eq" [u]) [A, t, t]
  let case (T : Ty) (M value : KTm) (expect name : String) (u : ProofKernel.Univ := 2)
      (typeParams : List TyParam := []) : TraitCase :=
    let m := KTm.app (.var (modelFnName "T")) (v "x")
    let level := ProofKernel.Univ.param 1
    { base with
        name, expect, structs := base.structs ++ [noteDecl], inductives := base.inductives ++ bigInductives
        fns := [("pair_get", pairGetSig),
          ("seen", { typeParams := [{ name := "T", anyLevel := true }], params := [("x", .shr, .param "T")], ret := .owned .bool
                     gives := [("pf", .ty (at_ level (.var (modelName "T")) m))] })]
        bodies := [("pair_get", pairGetBody),
          ("seen", .ret (.const (.bool true)) [.term (apps (.const "Eq.refl" [level]) [.var (modelName "T"), m])])]
        sig := { typeParams, params := [("p", .shr, T)], ret := .owned .bool, gives := [("pf", .ty (at_ u M value))] }
        body := .var "r" .bool
          (.assign (loc "r") (.call { callee := .fn "seen", types := [T] } [.shr (loc "p")] [] ["h"] [])
            (.ret (.copy (loc "r")) [.term (v "h")])) }
  let tup (Ms : List KTm) := positional "()" (Ms.map .scalar)
  let noteM := c "NoteM"
  let byte := tup [noteM, c "Nat"]
  -- an array of `(Flip, Note)`: each element's model swaps the `Flip`
  let mixed : Ty := .tuple [.named "Flip" [] [] [], note]
  let mixedS := positional "()" [.named "Flip" .nil, .named "Note" .nil]
  let mixedM := tup [c "Pair", noteM]
  let mapped (u v : ProofKernel.Univ) (x y : String) : KTm :=
    let flip := KTm.field (.bound 0) "0"
    listMap u v (.shapeTy mixedS) (.shapeTy mixedM)
      (.lam (.shapeTy mixedS) (.record mixedM (.ofList
        [apps (c "Pair.mk") [.field flip x, .field flip y], .app (c "NoteM.mk") (.field (.field (.bound 0) "1") "seen")])))
      (arrayList 2 (.shapeTy mixedS) (.nat 2) (.var "p"))
  [case (.tuple [note, u8]) (.shapeTy byte) (.model (v "p") (.shapeTy byte)) "ok" "the model of a tuple that holds a record",
   case (.tuple [note, u8]) (.shapeTy byte) (.model (v "p") (.shapeTy byte)) (u := 1) "core.check.join"
     "the model of a tuple that holds a record, at the level of ordinary types",
   case (.tuple [.tuple [u8, note], note]) (.shapeTy (tup [.shapeTy (tup [c "Nat", noteM]), noteM]))
     (.model (v "p") (.shapeTy (tup [.shapeTy (tup [c "Nat", noteM]), noteM]))) "ok"
     "the model of a tuple in a tuple that hold records",
   case (.tuple [note, .param "A", note]) (.shapeTy (tup [noteM, .var (modelName "A"), noteM]))
     (.model (v "p") (.shapeTy (tup [noteM, .var (modelName "A"), noteM]))) "ok" (typeParams := [{ name := "A" }])
     "the model of a tuple of records and a type parameter",
   case (.array note (.lit 2)) (listTy 2 noteM) (.model (v "p") (listTy 2 noteM)) "ok" "the model of an array of records",
   case (.array note (.lit 2)) (listTy 1 noteM) (.model (v "p") (listTy 1 noteM)) "core.check.join"
     "the model of an array of records, as a list of ordinary values",
   case (.slice note) (listTy 2 noteM) (.model (v "p") (listTy 2 noteM)) "ok" "the model of a slice of records",
   case (.array (.array note (.lit 2)) (.lit 3)) (listTy 2 (listTy 2 noteM)) (.model (v "p") (listTy 2 (listTy 2 noteM))) "ok"
     "the model of an array of arrays of records",
   case (.array mixed (.lit 2)) (listTy 2 (.shapeTy mixedM)) (mapped 2 2 "b" "a") "ok"
     "the model of an array of tuples of a record and a struct with its own model",
   case (.array mixed (.lit 2)) (listTy 2 (.shapeTy mixedM)) (mapped 2 2 "a" "b") "core.check.join"
     "the model of an array of tuples of a record and a struct with its own model, not its fields in order"]

/-- What an array or a slice of `Note` holds is a list at the level of
`Note` (`core.check.len`, `core.check.element`): of an array built of `n` and
`m`, of one with an element replaced, of one repeated, of a slice's length, and of
an array of a type parameter that any level may be given for. -/
def sequenceAtItsLevelCases : List TraitCase :=
  let note : Ty := .named "Note" [] [] []
  let N := KTm.shapeTy (.named "Note" .nil)
  let arr : Ty := .array note (.lit 2)
  let R := arrayRange 2 N (.nat 2)
  let get (i : Nat) : KTm :=
    apps (c "List.get" [2]) [N, seqList 2 N R (v "result"), .nat i,
      apps (c "List.index_lt" [2]) [N, seqList 2 N R (v "result"), .nat i, .nat 2, embed (numeralLe (i + 1) 2),
        seqProof 2 N R (v "result")]]
  let case (i : Nat) (which : String) (body : S) (expect name : String) : TraitCase :=
    { name, expect, structs := [{ noteDecl with model := none, copy := true }], inductives := bigInductives.take 1
      sig := { params := [("n", .val, note), ("m", .val, note)], ret := .owned arr
               gives := [("pf", .ty (apps (c "Eq" [2]) [N, get i, v which]))] }
      body := .var "a" arr body }
  let done (which : String) : S := .ret (.copy (loc "a")) [.term (apps (c "Eq.refl" [2]) [N, v which])]
  let built (rest : S) : S := .assign (loc "a") (.array note [.copy (loc "n"), .copy (loc "m")]) rest
  let write (rest : S) : S :=
    .assign (loc "a") (.array note [.copy (loc "n"), .copy (loc "n")])
      (.var "o" note (.assign (loc "o") (.replace (.elem (loc "a") (ixc 1) (embed (numeralLe 2 2))) (.copy (loc "m"))) rest))
  let sR := sliceRange 64 2 N
  let len (u : ProofKernel.Univ) (expect name : String) : TraitCase :=
    let n := listLen u N (seqList 2 N sR (v "s"))
    { name, expect, structs := [{ noteDecl with model := none }], inductives := bigInductives.take 1
      sig := { params := [("s", .shr, .slice note)], ret := .owned usz
               gives := [("pf", .ty (eq (c "Nat") (intModel 64 false "result") n))] }
      body := .var "r" usz (.assign (loc "r") (.len (loc "s")) (.ret (.copy (loc "r")) [.term (refl (c "Nat") n)])) }
  -- `fn f<T>(p: &[T; 2])`, for a `T` at any level
  let generic (u : ProofKernel.Univ) (expect name : String) : TraitCase :=
    let E := KTm.var "T"
    let l := seqList u E (arrayRange u E (.nat 2)) (v "p")
    { name, expect
      sig := { typeParams := [{ name := "T", anyLevel := true }], params := [("p", .shr, .array (.param "T") (.lit 2))]
               ret := .owned .bool, gives := [("pf", .ty (apps (c "Eq" [u]) [listTy u E, l, l]))] }
      body := .ret (.const (.bool true)) [.term (apps (c "Eq.refl" [u]) [listTy u E, l])] }
  [generic (.param 0) "ok" "the list of an array of a type at any level",
   generic 1 "core.check.join" "the list of an array of a type at any level, as one of ordinary values",
   case 1 "m" (built (done "m")) "ok" "an element of an array of records",
   case 1 "n" (built (done "n")) "core.check.join" "another element of an array of records",
   case 1 "m" (write (done "m")) "ok" "an element replaced in an array of records",
   case 1 "n" (write (done "n")) "core.check.join" "an element replaced in an array of records, said to keep its value",
   case 0 "n" (.assign (loc "a") (.repeated (.copy (loc "n")) (.lit 2)) (done "n")) "ok" "an element of a repeated record",
   len 2 "ok" "the length of a slice of records",
   len 1 "core.check.join" "the length of a slice of records, as a list of ordinary values"]

/-- The contents of slices, ranges and array values (`core.check.len`,
`core.check.element`): lists of the prelude, which the kernel computes
where they are built of constants. -/
def seqCases : List TraitCase :=
  let E8 := intTy 8 false
  let E32 := intTy 32 false
  let sList := seqList 1 E8 (sliceRange 64 1 E8) (v "s")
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
  let textLength (want : Nat) (expect : String) : TraitCase :=
    { name := s!"UTF8 text length claimed to be {want}"
      statics := [{ name := "%text", ty := .str, init := .const (.str "é🙂") }]
      sig := { ret := .owned usz
               gives := [("pf", .ty (eq (c "Nat") (intModel 64 false "result") (.nat want)))] }
      body := lenBody (.stat "%text") (refl (c "Nat") (.nat want))
      expect }
  let loan (name : String) (width : Nat) (ex : Bool) (expect : String) : TraitCase :=
    let h := eq (c "Nat") (listLen 1 E8 sList) (.nat 2)
    case name
      { params := [("s", .shr, .slice u8)], ret := .owned .bool, needs := [{ name := "h", ty := .ty h }] }
      (.hold "a" ex (.fixed (loc "s") (.lit width) (v "h")) [] (.release "a" [] (retBool true))) expect
  [loan "a slice lent at its exact width" 2 false "ok",
   loan "a slice lent with evidence for a different width" 1 false "core.check.array-loan",
   loan "an array loan cannot upgrade a shared slice" 2 true "core.check.hold",
   textLength 6 "ok", textLength 2 "core.check.join",
   case "a slice's len is its list's length" (lenSig (listLen 1 E8 sList))
     (lenBody (loc "s") (refl (c "Nat") (listLen 1 E8 sList))) "ok",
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
     body := withArray 3 lit (put 1 (readAt 0 (v "h"))), expect := "core.check.join" }] ++ coverCases ++
  descriptorCases ++ sequenceModelAtItsLevelCases ++ sequenceAtItsLevelCases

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
def slot (t : Ty) : Ty := .named "Slot" [t] [] []

/-- The snapshots of `Slot`, with a payload of snapshot type `A`. -/
def slotShape (A : KTm) (name : String := "Slot") : Shape := .named name (.ofList [A])

/-- `@(s === Full(..))` at a `Slot` of payload snapshot type `A`: its
`cases` into `Bool` is `true` (`isVariant`). -/
def slotIs (A : KTm) (s : KTm) (want : String) (name : String := "Slot") : KTy :=
  let shape := slotShape A name
  let arm (w : String) (fields : List KTm) : KTm :=
    fields.foldr (fun d body => .lam d body) (c (if w == want then "Bool.true" else "Bool.false"))
  .ty (eq (c "Bool") (.cases shape s (.lam (.shapeTy shape) (c "Bool")) 1 (.ofList [arm "Empty" [], arm "Full" [.shapeTy (.scalar A)]]))
    (c "Bool.true"))

/-- `fn main() -> bool { let a = size_of<A>(); let b = size_of<B>();
equal(a, b) # refl }`, where `equal` needs `@(a === b)`: accepted where the
two sizes compute to one (`Kernel.layoutTerm`, `mach.value`). -/
def sizeCase (name : String) (A B : Ty) (expect : String) (typeParams : List TyParam := [])
    (more : List StructDecl := []) : TraitCase :=
  let usize : Ty := .int 64 false true
  let sizeOf : Sig :=
    { typeParams := [{ name := "T", maybeLinear := true }], params := [], ret := .owned usize
      intrinsic := some (.mem .sizeOf) }
  let equal : Sig :=
    { params := [("x", .val, usize), ("y", .val, usize)], ret := .owned .bool
      needs := [{ name := "h", ty := .ty (eq (intTy 64 false) (v "x") (v "y")) }] }
  let size (x : String) (T : Ty) (rest : S) : S :=
    .var x usize (.assign (loc x) (.call { callee := .fn "size_of", types := [T] } [] [] [] []) rest)
  let padded : StructDecl :=
    { name := "Padded", fields := [("a", .int 8 false false), ("b", .int 32 false false), ("c", .int 8 false false)] }
  -- `struct Link { v: u64, next: Ptr<Link> }`
  let link : StructDecl :=
    { name := "Link", fields := [("v", .int 64 false false), ("next", .ptr (.named "Link" [] [] []))] }
  { name, expect, structs := [wrapDecl, padded, link] ++ more
    enums := [slotDecl true, { slotDecl true with name := "Tagged", union := false }]
    fns := [("pair_get", pairGetSig), ("size_of", sizeOf), ("equal", equal)]
    bodies := [("pair_get", pairGetBody), ("equal", retBool true)]
    sig := { typeParams, params := [], ret := .owned .bool }
    body := size "a" A <| size "b" B <|
      .var "r" .bool (.assign (loc "r") (.call { callee := .fn "equal" }
        [.val (.copy (loc "a")), .val (.copy (loc "b"))] [.term (refl (intTy 64 false) (v "%0"))] [] [])
        (.ret (.copy (loc "r")) [])) }

/-- A concrete type's size is computed, so two types have provably equal
sizes where they are equal, whatever their snapshot types. -/
def sizeCases : List TraitCase :=
  let int (w : Nat) (s : Bool := false) (z : Bool := false) : Ty := .int w s z
  let (u8, u32, u64) := (int 8, int 32, int 64)
  let bytes (n : Nat) : Ty := .array u8 (.lit n)
  let snap (T : Ty) : Ty := .logical (.ty (match T with | .int w s _ => intTy w s | _ => boolTy)) .plain
  let tagged (T : Ty) : Ty := .named "Tagged" [T] [] []
  let padded : Ty := .named "Padded" [] [] []
  let T : Ty := .param "T"
  let params : List TyParam := [{ name := "T" }, { name := "U" }]
  let rejected := "core.check.call"
  [sizeCase "usize has the size of the integer of the target's width" (int 64 false true) u64 "ok",
   sizeCase "integers of one width have one size" u32 (int 32 true) "ok",
   sizeCase "a float has the size of the integer of its width" (.float 32) u32 "ok",
   sizeCase "integers of two widths have not one size" u32 u64 rejected,
   sizeCase "four bytes have the size of one integer" (bytes 4) u32 "ok",
   sizeCase "three bytes have not the size of one integer" (bytes 3) u32 rejected,
   sizeCase "a pointer has the size of usize" (.ptr T) (int 64 false true) "ok" params,
   sizeCase "a handle has the size of usize" (.static u32) (int 64 false true) "ok",
   sizeCase "a handle to text has its length too" (.static .str) (bytes 16) "ok",
   sizeCase "a handle to a slice has its length too" (.static (.slice T)) (bytes 16) "ok" params,
   -- `T` may be text or a slice, whose handle has a length
   sizeCase "a handle to a type parameter has no known size" (.static T) (int 64 false true) rejected params,
   sizeCase "a struct is laid out with padding" padded (bytes 12) "ok",
   sizeCase "a struct is not the sum of its fields" padded (bytes 6) rejected,
   sizeCase "a struct holding itself through a pointer has a size" (.named "Link" [] [] []) (bytes 16) "ok",
   sizeCase "a generic struct at a known type has a size" (wrapOf u32) u32 "ok",
   sizeCase "a tuple is laid out as a struct" (.tuple [u8, u32]) (bytes 8) "ok",
   sizeCase "a union has the size of its largest variant" (slot u32) u32 "ok",
   sizeCase "an enum has its tag's bytes too" (tagged u32) (bytes 8) "ok",
   sizeCase "an enum's payload is at its own alignment" (tagged u64) (bytes 16) "ok",
   sizeCase "a union has not the size of an enum with its variants" (slot u32) (tagged u32) rejected,
   -- `Tagged` has a variant with nothing and one with `T`
   sizeCase "a pointer or nothing is one pointer" (tagged (.ptr u8)) (.ptr u8) "ok",
   sizeCase "a pointer at a type parameter or nothing is one pointer" (tagged (.ptr T)) (.ptr T) "ok" params,
   sizeCase "a struct around one pointer or nothing is one pointer"
     (tagged (.tuple [.tuple [], wrapOf (.ptr u8), snap u32])) (.ptr u8) "ok",
   sizeCase "an integer as wide as a pointer keeps its enum's tag" (tagged u64) (.ptr u8) rejected,
   sizeCase "two pointers leave null for nothing" (tagged (.tuple [.ptr u8, .ptr u8])) (.array u64 (.lit 2)) "ok",
   sizeCase "a bool or nothing is one byte" (tagged .bool) (bytes 1) "ok",
   sizeCase "a bool has spare values for two enums around it" (tagged (tagged .bool)) (bytes 1) "ok",
   sizeCase "a char or nothing has the size of a char" (tagged .char) .char "ok",
   sizeCase "a byte has no spare values" (tagged u8) (bytes 2) "ok",
   sizeCase "an enum stored as a pointer has no null left" (tagged (tagged (.ptr u8))) (.array u64 (.lit 2)) "ok",
   sizeCase "a union's pointer keeps the tag of an enum around it" (tagged (slot (.ptr u8))) (.array u64 (.lit 2)) "ok",
   -- a pointer would be stored with no tag, and a `u64` with one
   sizeCase "an enum at a type parameter has no known size" (tagged T) (.tuple [u64, T]) rejected params,
   sizeCase "an enum at a type parameter has one size" (tagged T) (tagged T) "ok" params,
   sizeCase "logical parts have no size" (snap u32) (bytes 0) "ok",
   sizeCase "a snapshot has not the size of its value" (snap u32) u32 rejected,
   sizeCase "a tuple with a snapshot has the size of its other part" (.tuple [u32, snap u32]) u32 "ok",
   sizeCase "a struct at a snapshot has not the size of one at its value" (wrapOf (snap u32)) (wrapOf u32) rejected,
   sizeCase "a type parameter has one size" T T "ok" params,
   sizeCase "a struct at a type parameter has one size" (wrapOf T) (wrapOf T) "ok" params,
   sizeCase "two type parameters have not one size" T (.param "U") rejected params]

/-- A struct `Number` of an integer `n` and the proof `ok` that it meets each
comparison of `says`, whose conditions are `conditions`, each proved by the
part of `ok` at its position. -/
def numberDecl (w : Nat) (signed : Bool) (says : List (SpareValues.Compare × NumBound))
    (conditions : List (SpareValues.Compare × NumBound) := says) (typeParams : List TyParam := []) : StructDecl :=
  let number := if signed then intModel w true "n" else .app (c "Int.ofNat") (intModel w false "n")
  let prop := fun (o, b) =>
    (Condition.prop { field := "n", compare := o, bound := b, proof := star } number).getD (c "False")
  let rec both : List KTm → KTm
    | [] => c "True"
    | [p] => p
    | p :: ps => apps (c "And") [p, both ps]
  let rec parts : List KTm → KTm → List KTm
    | [], _ => []
    | [_], h => [h]
    | p :: ps, h => apps (c "And.left") [p, both ps, h] :: parts ps (apps (c "And.right") [p, both ps, h])
  let whole (x : KTm) : KTm := x.subst [("n", .field (v "%s") "n")]
  let props := says.map prop
  let proofs := parts (props.map whole) (.field (v "%s") "ok")
  { name := "Number", typeParams, plain := true, proofs := ["ok"]
    fields := [("n", .int w signed false), ("ok", .logical (.ty (both props)) .plain)]
    conditions := (conditions.zip proofs).map fun ((o, b), proof) => { field := "n", compare := o, bound := b, proof } }

/-- A struct's proof leaves numbers over (`core.check.spare`), and the size of
an enum around the struct says which. -/
def conditionCases : List TraitCase :=
  let number (args : List Ty := []) : Ty := .named "Number" args [] []
  let tagged (T : Ty) : Ty := .named "Tagged" [T] [] []
  let bytes (n : Nat) : Ty := .array (.int 8 false false) (.lit n)
  let N : List TyParam := [{ name := "N", const := true }]
  let given (n : Nat) : Ty := .const (.lit n)
  let case name d (size : Nat) := sizeCase name (tagged number) (bytes size) "ok" [] [d]
  let refused name d := sizeCase name (tagged number) (bytes 4) "core.check.spare" [] [d]
  let below := numberDecl 32 false [(.lt, .lit 1000)]
  let under := numberDecl 32 false [(.lt, .param "N")] (typeParams := N)
  -- `struct Number<T> { n: T, ok: @(False) }`, whose proof shows anything at each type
  let (u32, u64) : Ty × Ty := (.int 32 false false, .int 64 false false)
  let at_ (T : Ty) : Condition :=
    let x := (KTm.app (c "Int.ofNat") (intModel 32 false "n")).subst [("n", .field (v "%s") "n")]
    let goal := (Condition.prop { field := "n", compare := .lt, bound := .lit 5, proof := star } x).getD (c "False")
    { field := "n", given := some (number [T]), compare := .lt, bound := .lit 5
      proof := apps (c "False.elim" [0]) [goal, .field (v "%s") "ok"] }
  let case' name (T : Ty) (conditions : List Condition) (size : Nat) (expect : String) :=
    sizeCase name (tagged (number [T])) (bytes size) expect [{ name := "T" }]
      [{ name := "Number", typeParams := [{ name := "T" }], plain := true, proofs := ["ok"], conditions
         fields := [("n", .param "T"), ("ok", .logical (.ty (c "False")) .plain)] }]
  [case "a number below a bound has spare values" below 4,
   case "a number that is not zero has one spare value" (numberDecl 64 false [(.ne, .lit 0)]) 8,
   case "a proof without a condition leaves nothing over" { below with conditions := [] } 8,
   case "two bounds of a signed number" (numberDecl 8 true [(.ge, .lit (-5)), (.le, .lit 5)]) 1,
   case "a bound past the numbers of the type leaves nothing over" (numberDecl 32 false [(.lt, .lit (2 ^ 32))]) 8,
   case "a bound below the numbers of the type leaves nothing over" (numberDecl 32 false [(.ge, .lit (-1))]) 8,
   case "a number that cannot exist has no spare values" (numberDecl 32 false [(.lt, .lit 0)]) 8,
   case "a bound is computed as the proof computes it"
     (numberDecl 32 false [(.lt, .op .add (.op .shl (.lit 1) (.lit 31)) (.neg (.op .rem (.lit 7) (.lit 4))))]) 4,
   sizeCase "a bound that is a const parameter" (tagged (number [given 7])) (bytes 4) "ok" [] [under],
   sizeCase "a const parameter whose bound leaves nothing over"
     (tagged (number [given (2 ^ 32)])) (bytes 8) "ok" [] [under],
   sizeCase "a const parameter that is not known leaves the layout unknown"
     (tagged (number [.const (.param "N")])) (bytes 4) "core.check.call" N [under],
   refused "a proof of a weaker bound" (numberDecl 32 false [(.lt, .lit 1000)] [(.lt, .lit 999)]),
   refused "a proof of another comparison" (numberDecl 32 false [(.lt, .lit 1000)] [(.gt, .lit 1000)]),
   refused "a proof of a bound and not of its number by another" (numberDecl 32 false [(.ge, .lit 0)] [(.ne, .lit 0)]),
   refused "a proof about another field"
     { below with fields := ("m", .int 32 false false) :: below.fields
                  conditions := below.conditions.map fun k => { k with field := "m" } },
   refused "a condition on a field that is no integer"
     { below with conditions := below.conditions.map fun k => { k with field := "ok" } },
   refused "a condition on a field that is not there"
     { below with conditions := below.conditions.map fun k => { k with field := "k" } },
   case' "a number of a type parameter has the spare values of its own type" u32 [at_ u32] 4 "ok",
   case' "a condition at another integer type does not count" u64 [at_ u32] 16 "ok",
   case' "a number of a type that is not known leaves the layout unknown" (.param "T") [at_ u32] 4 "core.check.call",
   case' "a condition at a type that is no integer" u32 [at_ .bool] 4 "core.check.spare",
   case' "a condition at another struct" u32 [{ at_ u32 with given := some (.named "Wrap" [u32] [] []) }] 4
     "core.check.spare",
   case' "a condition with evidence that the type's bound doesn't ask for" u32
     [{ at_ u32 with given := some (.named "Number" [u32] [] [.impl "flag_pair" [] [] []]) }] 4 "core.check.spare",
   case' "a proof at a type parameter that shows nothing" u32 [{ at_ u32 with proof := star }] 4 "core.check.spare"]

/-- Lengths and sizes in `fn main<const n: usize>(p: [u8; n])`: a length that
`main`'s type names is `main`'s, and one of a declaration or an implementation
is the argument given for it, even where both are called `n`.
`struct Hold<const n: usize> { x: F }` for a field `F` that is `[u8; n]` in
the end. -/
def lengthCases : List TraitCase :=
  let bytes : Ty := .array u8 (.param "n")
  let (n, five) : Ty × Ty := (.const (.param "n"), .const (.lit 5))
  let params : List TyParam := [{ name := "n", const := true }]
  let tag (n : Ty) : Ty := .named "Tag" [n] [] []
  let hold (n : Ty) : Ty := .named "Hold" [n] [] []
  let has : TraitDecl := { name := "Has", interface := flagTrait.interface, assocs := ["Out"] }
  -- `impl<const n: usize> Has for Tag<n> { type Out = [u8; n]; }`
  let hasImpl : Impl :=
    { name := "has_tag", typeParams := params, ty := tag n, trait := "Has"
      witness := star, assocTys := [("Out", bytes)] }
  let out (n : Ty) : Ty := .assoc "Has" "Out" [tag n] [] [.impl "has_tag" [n] [] []]
  let case (name : String) (field A B : Ty) (expect : String) : TraitCase :=
    let t := sizeCase name A B expect
    { t with
      traits := [has], impls := [flagImpl, hasImpl]
      structs := t.structs ++ [{ name := "Hold", typeParams := params, fields := [("x", field)] },
        { name := "Tag", typeParams := params, fields := [], phantom := true }]
      sig := { t.sig with typeParams := params, params := [("p", .val, bytes)] } }
  -- `Any<|S: Has| ([u8; n], Ptr<S>)>`
  let hidden : Ty := .any [([("Has", [], [])], false)] [] (.tuple [bytes, .ptr (.param (anyBinder 0 0))])
  let rejected := "core.check.call"
  [case "a struct at the caller's array has one size" bytes (wrapOf bytes) (wrapOf bytes) "ok",
   case "a field's length is not the caller's" bytes (hold five) (wrapOf bytes) rejected,
   case "a field's length is the argument" bytes (hold five) (.array u8 (.lit 5)) "ok",
   case "a field's length is the caller's where it is the argument" bytes (hold n) (wrapOf bytes) "ok",
   case "a field's length behind an associated type is not the caller's" (out n) (hold five) (wrapOf bytes) rejected,
   case "a field's length in a trait value is not the caller's" hidden (hold five) (hold n) rejected,
   case "an implementation's length is not the caller's" bytes (out five) (wrapOf bytes) rejected,
   case "an implementation's length is the argument" bytes (out five) (.array u8 (.lit 5)) "ok"]

/-- What a target fixes of layouts: the width of its pointers and how it
aligns scalars. -/
structure Machine where
  word : Nat
  align : ScalarAlign := {}

/-- `fn main() -> usize gives(@(layout_size::<A>() === n)) { size_of::<A>() }`
on `machine`, or the same of the alignment: `n` is what the proof is told and
what a run gives, where it is accepted. One that is not `built` has a run-time
type that is declared with a number that is no alignment. -/
structure MachineCase where
  name : String
  machine : Machine
  A : Ty
  op : MemOp
  n : Nat
  structs : List StructDecl := []
  expect : String := "ok"
  built : Bool := true

/-- `struct After<T> { a: u8, b: T }`: `b` starts at `T`'s alignment. -/
def afterDecl : StructDecl :=
  { name := "After", typeParams := [{ name := "T" }], fields := [("a", .int 8 false false), ("b", .param "T")] }

def machineProgram (P : Program) (t : MachineCase) : Program :=
  let usize : Ty := .int t.machine.word false true
  let query : Sig :=
    { typeParams := [{ name := "T", maybeLinear := true }], params := [], ret := .owned usize
      intrinsic := some (.mem t.op) }
  let at_ (gives : List (String × KTy)) (proofs : List (LArg KTm KTy)) : Program :=
    traitProgram { P with pointerWidth? := some t.machine.word, scalarAlign := t.machine.align }
      -- `struct Word { a: u8, b: usize }`
      { name := t.name
        structs := [afterDecl, { name := "Word", fields := [("a", .int 8 false false), ("b", usize)] }] ++ t.structs
        enums := [{ slotDecl true with name := "Tagged", union := false }]
        fns := [("pair_get", pairGetSig), ("query", query)], sig := { params := [], ret := .owned usize, gives }
        body := .var "n" usize (.assign (loc "n") (.call { callee := .fn "query", types := [t.A] } [] [] [] [])
          (.ret (.copy (loc "n")) proofs))
        expect := t.expect }
  let Q := at_ [] []
  let of := if t.op == .sizeOf then "Layout.size" else "Layout.align"
  let known := apps (c "Eq" [1]) [c "Nat", apps (c of) [.nat Q.maxSize, layoutTerm Q t.A], .nat t.n]
  at_ [("pf", .ty known)] [.term (refl (c "Nat") (.nat t.n))]

/-- Proofs and runs know each target's own layouts (`mach.value`): an
integer or a float of 64 bits is aligned to 4 bytes by i686's C compiler,
one of 128 bits to 8 by s390x's. The two have opposite pointer widths. -/
def machineCases : List MachineCase :=
  let i686 : Machine := { word := 32, align := { u64 := 4, f64 := 4 } }
  let armv7 : Machine := { word := 32 }
  let s390x : Machine := { word := 64, align := { u128 := 8 } }
  let x86_64 : Machine := { word := 64 }
  let int (w : Nat) (s : Bool := false) : Ty := .int w s false
  let after (T : Ty) : Ty := .named "After" [T] [] []
  let tagged (T : Ty) : Ty := .named "Tagged" [T] [] []
  -- a type's size and alignment on a target
  let both (target : String) (machine : Machine) (type : String) (A : Ty) (size align : Nat) : List MachineCase :=
    [{ name := s!"on {target}, the size of {type}", machine, A, op := .sizeOf, n := size },
     { name := s!"on {target}, the alignment of {type}", machine, A, op := .alignOf, n := align }]
  let wrong (target : String) (machine : Machine) (type : String) (A : Ty) (op : MemOp) (n : Nat) : MachineCase :=
    { name := s!"on {target}, {if op == .sizeOf then "the size" else "the alignment"} of {type} is not {n}"
      machine, A, op, n, expect := "core.check.join" }
  let refused (name : String) (machine : Machine) : MachineCase :=
    { name, machine, A := int 32, op := .sizeOf, n := 4, expect := "core.syntax.decls" }
  both "i686" i686 "a u64" (int 64) 8 4 ++
  both "i686" i686 "a u64 after a byte" (after (int 64)) 12 4 ++
  both "i686" i686 "an f64 after a byte" (after (.float 64)) 12 4 ++
  both "i686" i686 "an i128 after a byte" (after (int 128 true)) 32 16 ++
  both "i686" i686 "an enum with a u64" (tagged (int 64)) 12 4 ++
  both "i686" i686 "three u64s" (.array (int 64) (.lit 3)) 24 4 ++
  both "i686" i686 "a usize after a byte" (.named "Word" [] [] []) 8 4 ++
  both "armv7" armv7 "a u64 after a byte" (after (int 64)) 16 8 ++
  both "armv7" armv7 "an enum with an f64" (tagged (.float 64)) 16 8 ++
  both "s390x" s390x "a u128" (int 128) 16 8 ++
  both "s390x" s390x "a u128 after a byte" (after (int 128)) 24 8 ++
  both "s390x" s390x "a u64 after a byte" (after (int 64)) 16 8 ++
  both "s390x" s390x "a usize after a byte" (.named "Word" [] [] []) 16 8 ++
  both "x86-64" x86_64 "a u128 after a byte" (after (int 128)) 32 16 ++
  [wrong "i686" i686 "a u64 after a byte" (after (int 64)) .sizeOf 16,
   wrong "i686" i686 "a u64" (int 64) .alignOf 8,
   wrong "s390x" s390x "a u128 after a byte" (after (int 128)) .sizeOf 32,
   wrong "armv7" armv7 "a u64 after a byte" (after (int 64)) .sizeOf 12,
   refused "a u64 is aligned as a usize of its width" { word := 64, align := { u64 := 4 } },
   refused "an alignment is a power of two" { word := 32, align := { u64 := 6 } },
   refused "an alignment is not over the size" { word := 32, align := { u128 := 32 } },
   refused "an alignment is not 0" { word := 32, align := { f64 := 0 } }]

/-- `#[repr(align(A))] struct At<T, const A: usize> { v: T }` and
`#[repr(align(64))] struct Line { n: u32 }` (`layout.repr.align`). -/
def atDecl : StructDecl :=
  { name := "At", typeParams := [{ name := "T" }, { name := "A", const := true }], fields := [("v", .param "T")]
    align := some (.param "A") }
def lineDecl : StructDecl := { name := "Line", fields := [("n", .int 32 false false)], align := some (.lit 64) }

/-- A declared alignment raises a struct's and rounds its size up, where it is
a power of two over what its fields ask for and the struct has bytes. A number
that is no alignment changes nothing in a proof, and is not built. -/
def alignCases : List MachineCase :=
  let u8 : Ty := .int 8 false false
  let ptr : Ty := .ptr u8
  let bytes (n : Nat) : Ty := .array u8 (.lit n)
  let at_ (T : Ty) (n : Nat) : Ty := .named "At" [T, .const (.lit n)] [] []
  let line : Ty := .named "Line" [] [] []
  let tagged (T : Ty) : Ty := .named "Tagged" [T] [] []
  let structs := [atDecl, lineDecl]
  let i686 : Machine := { word := 32, align := { u64 := 4, f64 := 4 } }
  let both (type : String) (A : Ty) (size align : Nat) (machine : Machine := { word := 64 }) : List MachineCase :=
    [{ name := s!"the size of {type}", machine, A, op := .sizeOf, n := size, structs },
     { name := s!"the alignment of {type}", machine, A, op := .alignOf, n := align, structs }]
  let unbuilt (type : String) (n : Nat) : List MachineCase :=
    (both type (at_ u8 n) 1 1).map ({ · with built := false })
  let wrong (type : String) (A : Ty) (op : MemOp) (n : Nat) : MachineCase :=
    { name := s!"{if op == .sizeOf then "the size" else "the alignment"} of {type} is not {n}"
      machine := { word := 64 }, A, op, n, structs, expect := "core.check.join" }
  both "a byte aligned to 16" (at_ u8 16) 16 16 ++
  both "17 bytes aligned to 16" (at_ (bytes 17) 16) 32 16 ++
  both "a u32 aligned to 64" line 64 64 ++
  both "a pointer aligned to 4" (at_ ptr 4) 8 8 ++
  unbuilt "a byte aligned to 3" 3 ++
  unbuilt "a byte aligned to 0" 0 ++
  both "a byte aligned to the most there is" (at_ u8 (2 ^ 28)) (2 ^ 28) (2 ^ 28) ++
  unbuilt "a byte aligned to more than there is" (2 ^ 29) ++
  both "no bytes aligned to 16" (at_ (bytes 0) 16) 0 1 ++
  both "an aligned struct after a byte" (.named "After" [at_ u8 16] [] []) 32 16 ++
  both "three aligned structs" (.array line (.lit 3)) 192 64 ++
  both "an aligned struct in one aligned to less" (at_ line 16) 64 64 ++
  -- null is told by the pointer's bytes
  both "an enum with a pointer aligned to 64" (tagged (at_ ptr 64)) 64 64 ++
  both "an enum with a pointer aligned to 8" (tagged (at_ ptr 8)) 8 8 ++
  both "a u64 aligned to 8 on i686" (at_ (.int 64 false false) 8) 8 8 i686 ++
  [wrong "a byte aligned to 16" (at_ u8 16) .sizeOf 1,
   wrong "a byte aligned to 16" (at_ u8 16) .alignOf 1,
   wrong "a byte aligned to 3" (at_ u8 3) .alignOf 3]

/-- The same of `At<T, A>` in `fn main<T, const A: usize>`: its layout is a
function of the two and nothing else is known of it. -/
def openAlignCases : List TraitCase :=
  let at_ (T : Ty) (A : Len) : Ty := .named "At" [T, .const A] [] []
  let u8 : Ty := .int 8 false false
  let case (name : String) (A B : Ty) (expect : String) (decl : StructDecl := atDecl) : TraitCase :=
    let t := sizeCase name A B expect [{ name := "T" }, { name := "A", const := true }]
    { t with structs := t.structs ++ [decl] }
  [case "a struct aligned to a const parameter has one size" (at_ u8 (.param "A")) (at_ u8 (.param "A")) "ok",
   case "one aligned to a const parameter has not the size of its field" (at_ u8 (.param "A")) u8 "core.check.call",
   case "one at a type parameter has not the size of its field" (at_ (.param "T") (.lit 16)) (.param "T")
     "core.check.call",
   case "an alignment names no parameter" u8 u8 "core.check.const" { atDecl with align := some (.param "B") },
   case "an alignment names a type parameter" u8 u8 "core.check.const" { atDecl with align := some (.param "T") }]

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
  let observation (payload : KTm) : EnumDecl :=
    let source := KTm.shapeTy (.named "Slot" (.ofList [payload]))
    let bytes := listTy 1 (intTy 8 false)
    let body := KTm.lam bytes (.lam source (.lam (c "Nat") (.lam (c "Nat") (.bound 3))))
    { slotDecl true with fixedLayout := true, storage := some body }
  [ case_ "a shared observation at the declared snapshot" (observation (.var "T")) (readSig "Full")
      (.select (loc "s") "Full" (v "h") "g" read) "ok",
    case_ "a shared observation specialized at another snapshot" (observation boolTy) (readSig "Full")
      (.select (loc "s") "Full" (v "h") "g" read) "layout.repr.common",
    case_ "a union's variant fixed by select, its payload read" (slotDecl true) (readSig "Full")
      (.select (loc "s") "Full" (v "h") "g" read) "ok",
    case_ "what a union in place holds, known from the select" (slotDecl true)
      { readSig "Full" with gives := [("k", .ty (eq (.shapeTy (slotShape boolTy)) (v "s")
          (.variant (slotShape boolTy) "Full" (.ofList [v "result"]))))] }
      (.select (loc "s") "Full" (v "h") "g"
        (.ret (.copy (.field (.payload (loc "s") "Full") "0")) [.term (v "g")])) "ok",
    case_ "a select in place that names its fact as another" (slotDecl true) (readSig "Full")
      (.select (loc "s") "Full" (v "h") "h" read) "core.check.select",
    case_ "a union's payload read with no variant fixed" (slotDecl true) (readSig "Full") read
      "core.check.select",
    case_ "a union's variant fixed by a proof of another variant" (slotDecl true) (readSig "Empty")
      (.select (loc "s") "Full" (v "h") "g" read) "core.check.select",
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
      (.select (loc "s") "Full" (v "h") "g" (.var "u" (.tuple [])
        (.assign (loc "u") (.call { callee := .fn "drop", types := [slot (.param "T")] } [.val (.move (loc "s"))] [] [] [])
          (.ret (.const .unit) [])))) "core.ctx.drop" ]

/-- The accepted programs that erasure cannot lower yet: types that lead to
themselves at ever larger arguments. -/
def onlyChecked : List String :=
  ["classes, a type that names itself at ever larger types, with Send",
   "classes, an associated type whose look-up goes on without end, for a parameter marked ?Send"]

/-! ## Asm code (`asm.code`, `asm.instr`, `asm.reg`) -/

/-- `struct Rax {}`, which names a register, and its like. -/
def registerDecls : List StructDecl :=
  [("Rax", "x86_64", "rax", false), ("Rcx", "x86_64", "rcx", false), ("Carry", "x86_64", "carry", true),
    ("X0", "aarch64", "x0", false)].map fun (name, arch, reg, flag) =>
    { name, fields := [], plain := true, copy := true, register := some { arch, name := reg, flag } }

/-- `union Reg<R, T> { Empty, Full(T) }`, whose values are in the register
that `R` names. -/
def regDecl : EnumDecl :=
  { name := "Reg", typeParams := [{ name := "R" }, { name := "T" }]
    variants := [("Empty", []), ("Full", [.param "T"])]
    plain := true, copy := true, union := true, inRegister := true }
/-- `struct Address { sum: u64 }`, an address as a number, and a struct like
it that is none. -/
def addressDecls : List StructDecl :=
  [("Address", true), ("Lookalike", false)].map fun (name, address) =>
    { name, address, fields := [("sum", .int 64 false false)], plain := true, copy := true }
/-- `union Mem<T> { Empty, Full(T) }`, an operand in memory. -/
def memDecl : EnumDecl :=
  { name := "Mem", typeParams := [{ name := "T", copy := true }]
    variants := [("Empty", []), ("Full", [.param "T"])]
    plain := true, copy := true, union := true, inMemory := true }
/-- What a register holds. -/
def word : Ty := .int 64 false false
def wordVal (n : Int) : Const := .int n 64 false false
/-- The register `r`, which holds a `u64` or nothing. -/
def reg (r : String) : Ty := .named "Reg" [.named r [] [] [], word] [] []

def memTy (T : Ty) : Ty := .named "Mem" [T] [] []
def memFull (x : String) : KTy := slotIs (intTy 64 false) (v x) "Full" "Mem"
/-- `x === Mem::Full(t)`. -/
def memIs (x : String) (t : KTm) : KTm :=
  let shape := slotShape (intTy 64 false) "Mem"
  eq (.shapeTy shape) (v x) (.variant shape "Full" (.ofList [t]))

/-- The number an unsigned integer of `b` bits is. -/
def numOf (b : Nat) (x : KTm) : KTm :=
  apps (c "PSigma.fst" [1, 0]) [c "Nat", c (fitsName b false), x]

/-- `enum Operand { Register(Nat), Memory(Nat), Constant(Nat) }`, the form of an
instruction's operand (`core.asm.form`). -/
def formInductive : ProofKernel.Inductive :=
  { name := "Form", params := 0, type := .sort 1
    ctors := ["Register", "Memory", "Constant"].map fun k =>
      { name := "Form." ++ k, type := .pi (.constant "Nat" []) (.constant "Form" []) } }
def formOf (k : String) (n : KTm) : KTm := .app (c ("Form." ++ k)) n
/-- The entry `q : Form = form x`. -/
def formEntry (q x : String) : NeedsParam KTy := { name := q, ty := .ty (c "Form"), form := some x }
/-- `match f { Register(_) => r, Memory(_) => m, Constant(_) => k }`, of propositions. -/
def formCases (f r m k : KTm) : KTm :=
  apps (.const "Form.rec" [1]) [.lam (c "Form") (.sort 0), .lam (c "Nat") r, .lam (c "Nat") m, .lam (c "Nat") k, f]

/-- Instructions: `set d, s` puts `s` in any register, `flip d` needs what
`d` holds, `nop` takes nothing, and `nopa` is one of another architecture.
`jfull d` jumps where `d` holds something, and `jmp` always.
`plainfn` is an ordinary function, and `ghost` an erased one. -/
def asmFns : List (String × Sig) :=
  let on (arch text : String) (s : Sig) : Sig := { s with instruction := some { arch, text } }
  let anyReg : Ty := .named "Reg" [.param "R", word] [] []
  let u64 := intTy 64 false
  let full (x : String) := slotIs (intTy 64 false) (v x) "Full" "Reg"
  [("set", on "x86_64" "set {d}, {s}"
      { typeParams := [{ name := "R" }], params := [("d", .mut, anyReg), ("s", .val, word)]
        gives := [("h", full (finalName "d"))] }),
   ("flip_reg", on "x86_64" "flip {d}"
      { typeParams := [{ name := "R" }], params := [("d", .mut, anyReg)]
        needs := [{ name := "h", ty := full "d" }], gives := [("g", full (finalName "d"))] }),
   ("set2", on "x86_64" "set2 {d}, {e}"
      { typeParams := [{ name := "R" }, { name := "Q" }]
        params := [("d", .mut, anyReg), ("e", .mut, .named "Reg" [.param "Q", word] [] [])] }),
   ("store", on "x86_64" "store {d}, {s}"
      { params := [("d", .mut, memTy word), ("s", .val, word)]
        gives := [("h", .ty (memIs (finalName "d") (v "s")))] }),
   ("storew", on "x86_64" "storew {d}"
      { params := [("d", .mut, memTy (.int 32 false false))] }),
   ("read", on "x86_64" "read {s}" { params := [("s", .shr, memTy word)] }),
   ("bump", on "x86_64" "bump {d}"
      { params := [("d", .mut, memTy word)], needs := [{ name := "h", ty := memFull "d" }] }),
   ("store2", on "x86_64" "store2 {d}, {e}"
      { params := [("d", .mut, memTy word), ("e", .mut, memTy word)] }),
   ("storex", on "x86_64" "storex {d}" { params := [("d", .mut, memTy (reg "X0"))] }),
   -- a part of a register, which is its low bits, its number, or any
   ("low32", on "x86_64" "low32 {s}, {t}"
      { params := [("s", .val, .int 32 false false), ("t", .val, word)]
        needs := [{ name := "h", ty := .ty (eq (c "Nat") (numOf 32 (v "s"))
          (apps (c "Nat.mod") [numOf 64 (v "t"), .nat (2 ^ 32)])) }] }),
   ("num32", on "x86_64" "num32 {s}, {t}"
      { params := [("s", .val, .int 32 false false), ("t", .val, word)]
        needs := [{ name := "h", ty := .ty (eq (c "Nat") (numOf 32 (v "s")) (numOf 64 (v "t"))) }] }),
   ("same", on "x86_64" "same {s}, {t}"
      { params := [("s", .val, word), ("t", .val, word)], needs := [{ name := "h", ty := .ty (eq u64 (v "s") (v "t")) }] }),
   ("samemem", on "x86_64" "same {s}, {t}"
      { params := [("s", .shr, memTy word), ("t", .val, word)], needs := [{ name := "h", ty := .ty (memIs "s" (v "t")) }] }),
   ("low8", on "x86_64" "low8 {s}" { params := [("s", .val, .int 8 false false)] }),
   ("signed", on "x86_64" "signed {s}" { params := [("s", .val, .int 32 true false)] }),
   ("size", on "x86_64" "size {s}" { params := [("s", .val, .int 64 false true)] }),
   ("set32", on "x86_64" "set32 {d:32}, {s}"
      { typeParams := [{ name := "R" }], params := [("d", .mut, anyReg), ("s", .val, .int 32 false false)]
        gives := [("h", full (finalName "d"))] }),
   -- instructions that ask for the forms of their operands: any form, no
   -- constant, no two operands in memory
   ("formval", on "x86_64" "formval {s}" { params := [("s", .val, word)], needs := [formEntry "q" "s"] }),
   ("formu32", on "x86_64" "formu32 {s}" { params := [("s", .val, .int 32 false false)], needs := [formEntry "q" "s"] }),
   ("formi32", on "x86_64" "formi32 {s}" { params := [("s", .val, .int 32 true false)], needs := [formEntry "q" "s"] }),
   ("formbool", on "x86_64" "formbool {s}" { params := [("s", .val, .bool)], needs := [formEntry "q" "s"] }),
   ("formreg", on "x86_64" "formreg {d}"
      { typeParams := [{ name := "R" }], params := [("d", .mut, anyReg)], needs := [formEntry "q" "d"] }),
   ("formmem", on "x86_64" "formmem {d}" { params := [("d", .mut, memTy word)], needs := [formEntry "q" "d"] }),
   -- one whose contract reads the address, so the place itself is its operand
   ("ownaddr", on "x86_64" "ownaddr {d}"
      { params := [("d", .mut, memTy word)]
        needs := [formEntry "q" "d", { name := "h", ty := .ty (formCases (v "q") (c "True")
          (apps (.const "Eq" [1]) [c "Nat", .bound 0, .bound 0]) (c "True")) }] }),
   ("noconst", on "x86_64" "noconst {s}"
      { params := [("s", .val, word)]
        needs := [formEntry "q" "s", { name := "h", ty := .ty (formCases (v "q") (c "True") (c "True") (c "False")) }] }),
   ("onemem", on "x86_64" "onemem {d}, {s}"
      { params := [("d", .mut, memTy word), ("s", .val, word)]
        needs := [formEntry "q" "d", formEntry "r" "s",
          { name := "h", ty := .ty (formCases (v "q") (c "True") (formCases (v "r") (c "True") (c "False") (c "True")) (c "True")) }] }),
   ("jlow", { params := [("s", .val, .int 32 false false)], ret := .owned .never
              instruction := some { arch := "x86_64", text := "jlow {s}, {to}", jump := some "to" } }),
   ("plain32", { params := [("s", .val, .int 32 false false)] }),
   -- an address, which is `t + u * 8 + 8`, or, as a value, `t - 8`
   ("sum", on "x86_64" "sum {a}, {t}, {u}"
      { params := [("a", .val, .named "Address" [] [] []), ("t", .val, word), ("u", .val, word)]
        needs := [{ name := "h", ty := .ty (eq (c "Nat") (numOf 64 (.field (v "a") "sum"))
          (apps (c "Nat.mod") [apps (c "Nat.add") [apps (c "Nat.add") [numOf 64 (v "t"),
            apps (c "Nat.mul") [numOf 64 (v "u"), .nat 8]], .nat 8], .nat (2 ^ 64)])) }] }),
   ("below", on "x86_64" "below {a}, {t}"
      { params := [("a", .val, .named "Address" [] [] []), ("t", .val, word)]
        needs := [{ name := "h", ty := .ty (eq (intTy 64 false) (.field (v "a") "sum")
          (lowBits 64 (apps (c "Nat.add") [numOf 64 (v "t"), .nat (2 ^ 64 - 8)]) fittingAny)) }] }),
   ("addr", on "x86_64" "addr {a}" { params := [("a", .val, .named "Address" [] [] [])] }),
   ("like", on "x86_64" "like {a}" { params := [("a", .val, .named "Lookalike" [] [] [])] }),
   ("plainaddr", { params := [("a", .val, .named "Address" [] [] [])] }),
   ("jmpmem", { params := [("s", .shr, memTy word)], ret := .owned .never
                instruction := some { arch := "x86_64", text := "jmp {s}", jump := some "to" } }),
   ("plainread", { params := [("s", .val, word)] }),
   ("lend", { params := [("s", .mut, word)], ret := .places [(true, word)] }),
   ("nop", on "x86_64" "nop" {}),
   ("jfull", { params := [("d", .shr, anyReg)], typeParams := [{ name := "R" }], ret := .owned .bool
               gives := [("p", .ty (.pi (.isBool (v "result") true) (match full "d" with | .ty A => A | _ => c "False")))]
               instruction := some { arch := "x86_64", text := "jfull {d}, {to}", jump := some "to" } }),
   ("jmp", { ret := .owned .never, instruction := some { arch := "x86_64", text := "jmp {to}", jump := some "to" } }),
   ("nopa", on "aarch64" "nop" {}), ("plainfn", {}),
   -- `core.place.ptr.param`: `ptr s` and `ptr s.0`, and what is known of them
   ("whole", { params := [("s", .shr, word)], needs := [{ name := "q", ty := .ty (c "Ptr"), place := some ("s", []) }]
               gives := [("k", .ty (eq (c "Nat") (virtualOf (v "q")) (.nat 4096)))] }),
   ("first", { params := [("s", .mut, .tuple [word, word])]
               needs := [{ name := "q", ty := .ty (c "Ptr"), place := some ("s", ["0"]) }] })]

def asmCases : List TraitCase :=
  let nTy (r : String) : Ty := .named r [] [] []
  let one : Arg KTm KTy := .val (.const (wordVal 1))
  let call (g : String) (types : List Ty) (args : List (Arg KTm KTy)) (needs : List (LArg KTm KTy))
      (binds : List String) (rest : S) : S :=
    .assign (loc "unit") (.call { callee := .fn g, types } args needs binds []) (.clear (loc "unit") rest)
  let nop (rest : S) := call "nop" [] [] [] [] rest
  let reg_ (x r : String) (rest : S) : S := .var x (reg r) rest
  let full (r : String) : RVal KTm KTy := .variant (reg r) "Full" [.const (wordVal 1)] []
  -- the registers, which hold nothing yet, and a place for what a call returns
  let start (rest : S) : S := .var "unit" (.tuple []) (reg_ "rax" "Rax" (reg_ "rcx" "Rcx" (reg_ "cf" "Carry"
    (reg_ "x0" "X0" rest))))
  let done : S := .ret (.const (wordVal 1)) []
  -- a block of `rax`, `rcx` and the flag, which keeps nothing
  let open_ (rest : S) : S := .asm "x86_64" [] ["rax", "rcx", "cf"] rest
  let close (rest : S) : S := .endAsm ["rax", "rcx", "cf"] rest
  let block (body : S → S) : S := start (open_ (body (close done)))
  let payload (x : String) : Place KTm KTy := .field (.payload (loc x) "Full") "0"
  let readRax (h : String) : S := .select (loc "rax") "Full" (v h) "is" (.ret (.copy (payload "rax")) [])
  let set (x r : String) (h : String) (rest : S) : S :=
    call "set" [nTy r] [.mut (loc x), one] [] [h] rest
  let flip (x r : String) (h g : String) (rest : S) : S :=
    call "flip_reg" [nTy r] [.mut (loc x)] [.term (v h)] [g] rest
  let setA (h : String) (rest : S) : S := set "rax" "Rax" h rest
  let flipA (h g : String) (rest : S) : S := flip "rax" "Rax" h g rest
  let fullAt (x : String) : KTy := slotIs (intTy 64 false) (v x) "Full" "Reg"
  -- a label at the place `n`, where each local `x` listed holds `xn`
  let lab (name : String) (n : Nat) (listed : List String) (params : List (String × KTy)) (body : S) :
      LabelHead KTm KTy × S :=
    ({ name, order := n, listed := listed.map fun x => { place := x, var := x ++ toString n }, params }, body)
  let to (l : String) (hs : List String) : S := .jump l (hs.map fun h => .term (v h))
  let jfullCall (p : String) : RVal KTm KTy :=
    .call { callee := .fn "jfull", types := [nTy "Rax"] } [.shr (loc "rax")] [] [p] []
  let jfull (p h : String) (taken rest : S) : S := .branch (jfullCall p) h taken rest
  let jmp : RVal KTm KTy := .call { callee := .fn "jmp" } [] [] [] []
  let case_ (name : String) (body : S) (expect : String) : TraitCase :=
    { name, enums := [regDecl, memDecl], structs := registerDecls ++ addressDecls, sig := { ret := .owned word }, body, expect
      fns := [("pair_get", pairGetSig)] ++ asmFns, inductives := [formInductive] }
  -- a variable `n`, which may have a value, around a block; `main` gives its
  -- value back, and says that an operand in memory with it is `Full(1)`
  let n (value : Bool) (rest : S) : S :=
    start (.var "n" word (if value then .assign (loc "n") (.use (.const (wordVal 1))) rest else rest))
  let retN (p : KTm) : S := .ret (.copy (loc "n")) [.term p]
  let mem (m : Mode) (x : String) : Arg KTm KTy := .mem m (loc x)
  let store (d s : Arg KTm KTy) (h : String) (rest : S) : S := call "store" [] [d, s] [] [h] rest
  let isOne (body : S) (name expect : String) : TraitCase :=
    { case_ name body expect with
      sig := { ret := .owned word, gives := [("k", .ty (eq (.shapeTy (slotShape (intTy 64 false) "Mem"))
        (.variant (slotShape (intTy 64 false) "Mem") "Full" (.ofList [v "result"]))
        (.variant (slotShape (intTy 64 false) "Mem") "Full" (.ofList [intConst 1 64 false]))))] } }
  let isFull : KTm := refl (c "Bool") (c "Bool.true")
  let same : KTm := refl (.shapeTy (slotShape (intTy 64 false) "Mem"))
    (.variant (slotShape (intTy 64 false) "Mem") "Full" (.ofList [intConst 1 64 false]))
  let pair : Ty := .tuple [word, word]
  -- memory behind a borrow (`core.asm.mem.at`)
  let mod64 (t : KTm) : KTm := apps (c "Nat.mod") [t, .nat (2 ^ 64)]
  let nat := c "Nat"
  -- what `rax` holds, `x`, when it was set to the address of `q`
  let u64 := intTy 64 false
  let num (x : KTm) : KTm := apps (c "PSigma.fst" [1, 0]) [nat, c (fitsName 64 false), x]
  let holds (q x : KTm) : KTm :=
    let shape := slotShape u64 "Reg"
    eq (.shapeTy shape) (.variant shape "Full" (.ofList [.app (c "Ptr.virtual") q])) (.variant shape "Full" (.ofList [x]))
  -- it is that address, modulo 2^64
  let small : KTm := .pi (c "Ptr") (.pi u64 (.pi (holds (.bound 1) (.bound 0))
    (eq nat (mod64 (num (.bound 1))) (virtualOf (.bound 2)))))
  -- and with 8 added, the address of a pointer that is 8 bytes on
  let sum : KTm := .pi (c "Ptr") (.pi (c "Ptr") (.pi u64 (.pi (holds (.bound 2) (.bound 0)) (.pi
    (eq nat (virtualOf (.bound 2)) (apps (c "Nat.add") [virtualOf (.bound 3), .nat 8]))
    (eq nat (mod64 (apps (c "Nat.add") [num (.bound 2), .nat 8])) (virtualOf (.bound 3)))))))
  let lentSig (m : Mode) : Sig :=
    { params := [("p", m, word), ("s", m, word), ("xs", .shr, .array word (.lit 4))], ret := .owned word
      needs := [{ name := "small", ty := .ty small }, { name := "sum", ty := .ty sum }] }
  let behind (body : S) (name expect : String) : TraitCase :=
    { case_ name (start body) expect with sig := lentSig .mut }
  -- `rax` holds the address `q`, and goes into a block
  let setAddr (q : String) (rest : S) : S := .var "at" word (.assign (loc "at") (.addr q)
    (.assign (loc "rax") (.variant (reg "Rax") "Full" [.copy (loc "at")] []) rest))
  let inBlock (use : S → S) : S := .asm "x86_64" ["rax"] ["rcx", "cf"]
    (.select (loc "rax") "Full" isFull "is" (use (.endAsm ["rax", "rcx", "cf"] done)))
  let named (rest : S) : S := .address "q" "a" (.loc "p") (setAddr "q" rest)
  let u32 : Ty := .int 32 false false
  let ofType (T : Ty) (body : S) (name expect : String) : TraitCase :=
    { case_ name (start body) expect with
      sig := { lentSig .mut with params := [("p", .mut, T), ("s", .mut, word)] } }
  let callWhole (x q : String) (rest : S) : S := call "whole" [] [.shr (loc x)] [.term (v q)] ["k"] rest
  let callFirst (q : String) (rest : S) : S := call "first" [] [.mut (loc "p")] [.term (v q)] [] rest
  -- a function whose signature names the pointer `own`
  let pointerSig (m : Mode) (T : Ty) (x : String) (w : List String) (body : S) (name expect : String) : TraitCase :=
    { case_ name (start body) expect with
      sig := { params := [("p", m, T)], ret := .owned word
               needs := [{ name := "own", ty := .ty (c "Ptr"), place := some (x, w) }] } }
  -- a place that holds a pointer, or one or nothing
  let slot : Ty := .ptr word
  let maybe (T : Ty) : Ty := .named "Maybe" [T] [] []
  let someOrNone : Shape := .named "Maybe" (.ofList [c "Ptr"])
  let isAt (n : Nat) (q : KTm) : KTy := .ty (eq (c "Nat") (.nat n) (num (.app (c "Ptr.virtual") q)))
  -- pointers `p` and `q`, where `p` has the address 1
  let operand := slotShape u64 "Mem"
  let withSlots (ret : Ty) (body : S) (name expect : String) : TraitCase :=
    { case_ name body expect with
      enums := [regDecl, memDecl, { name := "Maybe", typeParams := [{ name := "T" }], plain := true, copy := true
                                    variants := [("None", []), ("Some", [.param "T"])] }]
      sig := { params := [("p", .val, slot), ("q", .val, slot)], ret := .owned ret
               needs := [{ name := "at", ty := isAt 1 (v "p") },
                 { name := "back", ty := .ty (eq u64 (.app (c "Ptr.virtual") (v "p")) (intConst 1 64 false)) },
                 { name := "lent", ty := .ty (eq (.shapeTy operand) (.variant operand "Full" (.ofList [.app (c "Ptr.virtual") (v "p")]))
                     (.variant operand "Full" (.ofList [intConst 1 64 false]))) }] } }
  -- an instruction that reads `x`, which is shown to hold `n`
  let same_ (f x : String) (m : Mode) (n : Int) (h : KTm) : S := start (open_ (call f [] [.mem m (loc x), .val (.const (wordVal n))] [.term h] []
    (close done)))
  let inMaybe (T : Ty) (value : RVal KTm KTy) (rest : S) : S := .var "m" (maybe T) (.assign (loc "m") value rest)
  -- the pointer of type `T` of what `n`, set to `value`, holds
  let pointer (T N : Ty) (value : Const) (q h : KTm) : S :=
    .var "n" N (.assign (loc "n") (.use (.const value)) (.var "r" T (.assign (loc "r") (.ptr T (loc "n") q h)
      (.ret (.copy (loc "r")) []))))
  let noPointer : KTm := .variant someOrNone "None" .nil
  let zero : KTm := refl u64 (intConst 0 64 false)
  let nowhere : KTm := refl (c "Nat") (.nat 0)
  -- the pointer `q` of type `T` of the address of what `x` holds
  let there (T : Ty) (x : String) (q h : KTm) : S :=
    .var "n" word (.assign (loc "n") (.addrOf (loc x)) (.var "r" T (.assign (loc "r") (.ptr T (loc "n") q h)
      (.ret (.copy (loc "r")) []))))
  let itself : KTm := refl (c "Nat") (num (.app (c "Ptr.virtual") (v "p")))
  let direct (q : String) : MemAddr KTm KTy :=
    { base := .copy (payload "rax"), proof := apps (v "small") [v q, v "is.0", v "is"] }
  let read (x q _h : String) : S := inBlock fun s =>
    call "read" [] [.memAt .shr (.loc x) (direct q)] [] [] s
  let store_ (x q _h : String) : S := inBlock fun s =>
    store (.memAt .mut (.loc x) (direct q)) one "h" s
  -- the first of the facts `b` of the pointer `r`, which speaks of `q`
  let firstOf (way : Option (List KTm)) : KTm :=
    match addressFactsAt (.nat 8) (.nat 8) (v "r") [(v "q", way)] [] with
    | some (.ty (.app (.app _ A) B)) => apps (c "And.left") [A, B, v "b"]
    | _ => .unrepresented "no facts"
  let same2 (rest : S) : S := .letE "e" (.ty (eq (c "Ptr") (v "r") (v "q"))) (firstOf none) rest
  let el (i : Nat) : Place KTm KTy := .elemAt (.loc "xs") (.nat i) (embed (numeralLe (i + 1) 4))
  let next : KTm := apps (v "sum") [v "q", v "r", v "is.0", v "is", firstOf (some [apps (c "Nat.mul") [.nat 1, .nat 8]])]
  let element (i : Nat) (_q : String) : S := setAddr "q" (inBlock fun s =>
    let at_ : MemAddr KTm KTy := { base := .copy (payload "rax"), disp := 8, proof := next }
    call "read" [] [.memAt .shr (el i) at_] [] [] s)
  -- parts of registers and addresses (`core.asm.part`, `core.asm.addr`):
  -- `rax` holds `is.0` and `rcx` holds `js.0`
  let held (use : S → S) : S := block fun s => set "rax" "Rax" "h" (set "rcx" "Rcx" "g"
    (.select (loc "rax") "Full" (v "h") "is" (.select (loc "rcx") "Full" (v "g") "js" (use s))))
  let whole (x : String) : Arg KTm KTy := .val (.copy (payload x))
  let part (T : Ty) (x : String) (h : Option KTm := none) : Arg KTm KTy := .part T (payload x) h
  let numRefl (t : KTm) : LArg KTm KTy := .term (refl nat t)
  let low : KTm := apps (c "Nat.mod") [num (v "is.0"), .nat (2 ^ 32)]
  -- every `u64` is less than `2^b`, which the function takes as given
  let fitsSig (b : Nat) : Sig :=
    { ret := .owned word, needs := [{ name := "small", ty := .ty (.pi u64 (natLt (num (.bound 0)) (.nat (2 ^ b)))) }] }
  let sumAt (b i : String) (k : Nat) (d : Int) : Arg KTm KTy :=
    .addr { base := .copy (payload b), index := some (.copy (payload i), k), disp := d }
  let sumIs : KTm := apps (c "Nat.mod") [apps (c "Nat.add") [apps (c "Nat.add") [num (v "is.0"),
    apps (c "Nat.mul") [num (v "js.0"), .nat 8]], .nat 8], .nat (2 ^ 64)]
  let sum_ (a : Arg KTm KTy) : S := held (call "sum" [] [a, whole "rax", whole "rcx"] [numRefl sumIs] [])
  let formed (f : String) (a : Arg KTm KTy) (t : KTm) (rest : S) : S := call f [] [a] [.term t] [] rest
  let register (n : Nat) : KTm := formOf "Register" (.nat n)
  let constant (n : Nat) : KTm := formOf "Constant" (.nat n)
  let truth : KTm := c "True.intro"
  let at_ (q : String) : KTm := formOf "Memory" (num (.app (c "Ptr.virtual") (v q)))
  let twoVars (use : S → S) : S := n true (.address "q" "a" (loc "n") (.var "m" word (.assign (loc "m") (.use (.const (wordVal 1)))
    (.address "r" "b" (loc "m") (open_ (use (close done)))))))
  let instr (s : Sig) : Sig := { s with instruction := some { arch := "x86_64", text := "formed {s}" } }
  let formDecl (name : String) (s : Sig) : TraitCase :=
    let case := case_ name (start done) "core.asm.form"
    { case with fns := case.fns ++ [("formed", s)] }
  [ case_ "the low half of a register" (held (call "low32" [] [part u32 "rax", whole "rax"] [numRefl low] [])) "ok",
    case_ "the low half of a register as its number"
      (held (call "num32" [] [part u32 "rax", whole "rax"] [numRefl (num (v "is.0"))] [])) "core.check.call",
    { case_ "a register whose number fits in half of it"
        (held (call "num32" [] [part u32 "rax" (some (.app (v "small") (v "is.0"))), whole "rax"]
          [numRefl (num (v "is.0"))] [])) "ok" with sig := fitsSig 32 },
    { case_ "a register shown to fit in more bits than are read"
        (held (call "num32" [] [part u32 "rax" (some (.app (v "small") (v "is.0"))), whole "rax"]
          [numRefl (num (v "is.0"))] [])) "core.asm.part" with sig := fitsSig 33 },
    { case_ "another register shown to fit"
        (held (call "num32" [] [part u32 "rax" (some (.app (v "small") (v "js.0"))), whole "rax"]
          [numRefl (num (v "is.0"))] [])) "core.asm.part" with sig := fitsSig 32 },
    case_ "the low byte of a register" (held (call "low8" [] [part (.int 8 false false) "rax"] [] [])) "ok",
    case_ "the low byte of a register for four bytes"
      (held (call "low32" [] [part (.int 8 false false) "rax", whole "rax"] [numRefl low] [])) "core.check.call",
    case_ "a part of a register that is signed"
      (held (call "signed" [] [part (.int 32 true false) "rax"] [] [])) "core.asm.part",
    case_ "a part of a register larger than it"
      (held (call "signed" [] [part (.int 128 false false) "rax"] [] [])) "core.asm.part",
    case_ "a register as a `usize`" (held (call "size" [] [part (.int 64 false true) "rax"] [] [])) "ok",
    { case_ "a whole register with a proof"
        (held (call "size" [] [part (.int 64 false true) "rax" (some (.app (v "small") (v "is.0")))] [] [])) "core.asm.part" with
      sig := fitsSig 64 },
    case_ "a part of a register into the register itself"
      (held (call "set32" [nTy "Rax"] [.mut (loc "rax"), part u32 "rax"] [] ["f"])) "ok",
    case_ "a part of a register that holds nothing"
      (block fun s => call "low8" [] [part (.int 8 false false) "rax"] [] [] s) "core.check.select",
    case_ "a part of a variable" (n true (open_ (call "low8" [] [.part (.int 8 false false) (loc "n") none] [] [] (close done))))
      "asm.operand",
    case_ "a jump that reads a part of a register"
      (held fun s => .labels [lab "end" 1 [] [] s]
        (.goto (.call { callee := .fn "jlow" } [part u32 "rax"] [] [] []) (.jump "end" []))) "ok",
    case_ "a part of a register for an ordinary function"
      (n true (call "plain32" [] [.part u32 (loc "n") none] [] [] done)) "core.asm.part",
    case_ "an address with an index and a constant" (sum_ (sumAt "rax" "rcx" 8 8)) "ok",
    case_ "an address with another scale" (sum_ (sumAt "rax" "rcx" 4 8)) "core.check.call",
    case_ "an address with another constant" (sum_ (sumAt "rax" "rcx" 8 16)) "core.check.call",
    case_ "an address with its registers swapped" (sum_ (sumAt "rcx" "rax" 8 8)) "core.check.call",
    case_ "an address with a negative constant"
      (held (call "below" [] [.addr { base := .copy (payload "rax"), disp := -8 }, whole "rax"]
        [.term (refl u64 (lowBits 64 (apps (c "Nat.add") [num (v "is.0"), .nat (2 ^ 64 - 8)]) fittingAny))] [])) "ok",
    case_ "an address with a scale of 3" (sum_ (sumAt "rax" "rcx" 3 8)) "core.asm.mem.at",
    case_ "an address with a constant of 33 bits" (sum_ (sumAt "rax" "rcx" 8 (2 ^ 31))) "core.asm.mem.at",
    case_ "an address of a register that holds nothing"
      (block fun s => call "addr" [] [.addr { base := .copy (payload "rax") }] [] [] s) "core.check.select",
    case_ "an address of a variable"
      (n true (open_ (call "addr" [] [.addr { base := .copy (loc "n") }] [] [] (close done)))) "asm.operand",
    case_ "an address for a struct like `Address`"
      (held (call "like" [] [.addr { base := .copy (payload "rax") }] [] [])) "core.asm.addr",
    case_ "an address for an ordinary function"
      (n true (call "plainaddr" [] [.addr { base := .copy (loc "n") }] [] [] done)) "core.asm.addr",
    isOne (n false (open_ (store (mem .mut "n") one "h" (close (retN (v "h"))))))
      "a variable that an instruction gives its first value" "ok",
    isOne (n true (open_ (nop (close (retN same))))) "a variable that no instruction writes" "ok",
    isOne (n true (open_ (call "bump" [] [mem .mut "n"] [.term isFull] [] (close (retN same)))))
      "what a variable held before an instruction wrote it" "core.check.join",
    case_ "a variable read in memory" (n true (open_ (call "set" [nTy "Rax"] [.mut (loc "rax"), mem .val "n"] [] ["h"]
      (call "read" [] [mem .shr "n"] [] [] (close done))))) "ok",
    case_ "a variable with no value read in memory"
      (n false (open_ (call "set" [nTy "Rax"] [.mut (loc "rax"), mem .val "n"] [] ["h"] (close done)))) "core.asm.mem",
    case_ "a variable with no value lent in memory to be read"
      (n false (open_ (call "read" [] [mem .shr "n"] [] [] (close done)))) "core.asm.mem",
    case_ "a variable with no value for an instruction that needs one"
      (n false (open_ (call "bump" [] [mem .mut "n"] [.term isFull] [] (close done)))) "core.check.call",
    case_ "a variable that nothing wrote, read after a block"
      (n false (open_ (nop (close (.ret (.copy (loc "n")) []))))) "core.check.copy",
    case_ "a variable stored to itself"
      (n true (open_ (store (mem .mut "n") (mem .val "n") "h" (close done)))) "ok",
    case_ "two variables written by one instruction" (n true (.var "m" word
      (open_ (call "store2" [] [mem .mut "n", mem .mut "m"] [] [] (close (.ret (.copy (loc "m")) [])))))) "ok",
    case_ "one variable written twice by one instruction"
      (n true (open_ (call "store2" [] [mem .mut "n", mem .mut "n"] [] [] (close done)))) "core.check.apart",
    case_ "a part of a variable written in memory" (start (.var "p" pair
      (.assign (loc "p") (.tuple [.const (wordVal 1), .const (wordVal 2)] none [])
        (open_ (store (.mem .mut (.field (loc "p") "1")) one "h" (close (.ret (.copy (.field (loc "p") "1")) []))))))) "ok",
    case_ "a place in memory of another size" (n true (open_ (call "storew" [] [mem .mut "n"] [] [] (close done))))
      "core.check.call",
    case_ "a place in memory for a register"
      (n true (open_ (call "set" [nTy "Rax"] [mem .mut "n", one] [] ["h"] (close done)))) "core.asm.mem",
    case_ "a register for a place in memory"
      (n true (open_ (store (.mut (loc "rax")) one "h" (close done)))) "core.check.call",
    case_ "a register of the block as a place in memory"
      (n true (open_ (call "read" [] [mem .shr "rax"] [] [] (close done)))) "asm.operand",
    case_ "a register that is none of the block's as a place in memory"
      (n true (open_ (call "storex" [] [mem .mut "x0"] [] [] (close done)))) "core.asm.mem",
    case_ "a jump with a place in memory" (n true (open_ (.labels
      [lab "end" 1 [] [] (close done)]
      (.goto (.call { callee := .fn "jmpmem" } [mem .shr "n"] [] [] []) (.jump "end" [])))))
      "asm.operand",
    withSlots word (same_ "same" "p" .val 1 (v "back")) "a pointer in memory read as its address" "ok",
    withSlots word (same_ "samemem" "p" .shr 1 (v "lent")) "a pointer in memory lent as its address" "ok",
    withSlots word (same_ "same" "q" .val 1 (v "back")) "a pointer in memory read as another's address" "core.check.call",
    withSlots word (inMaybe slot (.variant (maybe slot) "Some" [.copy (loc "p")] []) (same_ "same" "m" .val 1 (v "back")))
      "a pointer or nothing, read as the pointer's address" "ok",
    withSlots word (inMaybe slot (.variant (maybe slot) "None" [] []) (same_ "same" "m" .val 0 zero))
      "no pointer, read as 0" "ok",
    withSlots word (inMaybe slot (.variant (maybe slot) "None" [] []) (same_ "same" "m" .val 1 (v "back")))
      "no pointer, read as an address" "core.check.call",
    withSlots word (inMaybe word (.variant (maybe word) "None" [] []) (same_ "same" "m" .val 0 zero))
      "a number or nothing, read as an address" "core.check.call",
    withSlots word (inMaybe (maybe slot) (.variant (maybe (maybe slot)) "None" [] []) (same_ "same" "m" .val 0 zero))
      "a nested enum of a pointer, read as an address" "core.check.call",
    withSlots word (start (open_ (call "store" [] [.mem .mut (loc "p"), one] [] ["h"] (close done))))
      "a number written to a pointer" "core.check.call",
    withSlots word (start (open_ (call "low8" [] [.mem .val (loc "p")] [] [] (close done))))
      "a pointer in memory read as a `u8`" "core.check.call",
    ofType slot (named (read "p" "q" "a")) "a borrowed pointer read as its address" "ok",
    ofType slot (named (store_ "p" "q" "a")) "a number written to a borrowed pointer" "core.check.call",
    withSlots slot (pointer slot word (wordVal 1) (v "p") (v "at")) "a pointer from its address" "ok",
    withSlots slot (pointer slot word (wordVal 2) (v "p") (v "at")) "a pointer from another number" "core.rval.ptr",
    withSlots slot (pointer slot word (wordVal 1) (v "q") (v "at")) "a pointer from the address of another" "core.rval.ptr",
    withSlots word (pointer word word (wordVal 1) (intConst 1 64 false) (v "at")) "a number as a pointer from an address" "core.rval.ptr",
    withSlots slot (pointer slot (.int 32 false false) (.int 1 32 false false) (v "p") (v "at"))
      "a pointer from 32 bits" "core.rval.ptr",
    withSlots (maybe slot) (pointer (maybe slot) word (wordVal 0) noPointer nowhere) "no pointer from 0" "ok",
    withSlots slot (there slot "p" (v "p") itself) "a pointer from the address of its value" "ok",
    withSlots slot (there slot "q" (v "p") itself) "a pointer from the address of another value" "core.rval.ptr",
    withSlots slot (inMaybe slot (.variant (maybe slot) "Some" [.copy (loc "p")] []) (there slot "m" (v "p") itself))
      "a pointer from the address of a pointer or nothing" "ok",
    withSlots (maybe slot) (inMaybe slot (.variant (maybe slot) "None" [] []) (there (maybe slot) "m" noPointer nowhere))
      "no pointer from the address of nothing" "ok",
    withSlots slot (.var "w" word (.assign (loc "w") (.use (.const (wordVal 1))) (there slot "w" (v "p") (v "at"))))
      "the address of a number" "core.rval.addr",
    withSlots (maybe slot) (pointer (maybe slot) word (wordVal 1) noPointer (v "at")) "no pointer from 1" "core.rval.ptr",
    withSlots slot (pointer slot word (wordVal 1) noPointer nowhere) "nothing as a pointer" "core.rval.ptr",
    case_ "a place in memory for an ordinary function"
      (n true (call "plainread" [] [mem .val "n"] [] [] done)) "core.asm.mem",
    { case_ "a borrowed place in memory with no address"
        (start (open_ (call "read" [] [mem .shr "q"] [] [] (close done)))) "core.asm.mem" with
      sig := { params := [("q", .shr, word)], ret := .owned word } },
    case_ "a variable written in memory while it is held"
      (n true (.hold "r" true (loc "n") [] (open_ (store (mem .mut "n") one "h" (close (.release "r" [] done))))))
      "core.check.hold",
    behind (named (read "p" "q" "a")) "a borrowed place read by its address" "ok",
    behind (named (store_ "p" "q" "a")) "a borrowed place written by its address" "ok",
    { behind (named (store_ "p" "q" "a")) "a place behind & written by its address" "core.check.hold" with
      sig := lentSig .shr },
    ofType (.int 64 false true) (named (read "p" "q" "a")) "a borrowed `usize` read as a `u64`" "ok",
    ofType (.int 64 false true) (named (store_ "p" "q" "a")) "a borrowed `usize` written as a `u64`" "ok",
    ofType (.int 64 true false) (named (read "p" "q" "a")) "a borrowed `i64` read as a `u64`" "core.check.call",
    ofType (.int 64 true false) (named (store_ "p" "q" "a")) "a borrowed `i64` written as a `u64`" "core.check.call",
    ofType u32 (named (read "p" "q" "a")) "a borrowed `u32` read as a `u64`" "core.check.call",
    ofType .bool (named (read "p" "q" "a")) "a borrowed `bool` read as a `u64`" "core.check.call",
    behind (named (.address "r" "b" (.loc "s") (read "s" "q" "a")))
      "the address of one place for another" "core.asm.mem.at",
    behind (setAddr "p" (read "p" "q" "a")) "an address of a place with no pointer" "core.rval.addr",
    behind (.address "q" "a" (.loc "rax") done) "the address of a register" "core.place.ptr",
    behind (.address "q" "a" (.loc "p") done) "the address of a place" "ok",
    behind (.address "q" "a" (.loc "unit") done) "the address of a place with no bytes" "core.place.ptr",
    behind (.address "q" "q" (.loc "p") done) "one name for a pointer and its facts" "core.place.ptr",
    behind (.address "q" "a" (.loc "p") (.address "r" "b" (.loc "p") (same2 done)))
      "two pointers of one place" "ok",
    behind (.address "q" "a" (.loc "p") (.address "r" "b" (.loc "s") (same2 done)))
      "the pointers of two places as one" "core.syntax.terms",
    behind (.address "q" "a" (.loc "xs") (.address "r" "b" (el 1) (element 1 "r")))
      "an element by the address of its array" "ok",
    behind (.address "q" "a" (.loc "xs") (.address "r" "b" (el 2) (element 1 "r")))
      "the address of another element" "core.asm.mem.at",
    behind (.address "r" "b" (el 1) (setAddr "r" done))
      "the run-time address of a place with an index that is a term" "core.rval.addr",
    behind (.address "q" "a" (.loc "xs") (.address "r" "b" (el 4) done))
      "the address of an element out of bounds" "core.check.element",
    behind (.address "q" "a" (.loc "xs") (.var "i" word (.assign (loc "i") (.use (.copy (el 1))) done)))
      "an index that is a term in a place that is read" "core.place.ptr",
    behind (.var "m" word (.address "q" "a" (.loc "m") (.endE "m" (.var "m" word (setAddr "m" done)))))
      "the pointer of a variable that ended" "core.rval.addr",
    behind (.holdCall "y" { callee := .fn "lend" } [.mut (loc "p")] [] [] []
        (.address "q" "a" (.loc "y") (setAddr "q" (.release "y" [] done))))
      "the pointer of a place that an accessor lent" "ok",
    behind (.holdCall "y" { callee := .fn "lend" } [.mut (loc "p")] [] [] [] (.address "q" "a" (.loc "y")
        (.release "y" [] (.holdCall "y" { callee := .fn "lend" } [.mut (loc "s")] [] [] []
          (setAddr "q" (.release "y" [] done))))))
      "the pointer of a place that an accessor had lent" "core.rval.addr",
    -- the pointer of a parameter in a signature
    behind (.address "q" "a" (.loc "p") (callWhole "p" "q" done)) "a call with the pointer of the place it lends" "ok",
    behind (.address "q" "a" (.loc "p") (.address "r" "b" (.loc "p") (callWhole "p" "r" done)))
      "a call with the second pointer of the place it lends" "ok",
    behind (.address "q" "a" (.loc "p") (.address "r" "b" (.loc "s") (callWhole "p" "r" done)))
      "a call with the pointer of another place" "core.place.ptr.param",
    { behind (callWhole "p" "u" done) "a call with a pointer that is named for no place" "core.place.ptr.param" with
      sig := { lentSig .mut with params := (lentSig .mut).params ++ [("u", .val, slot)] } },
    behind (.address "q" "a" (.loc "xs") (callWhole "p" "q" done))
      "a call with the pointer of an array for a number" "core.place.ptr.param",
    ofType pair (.address "q" "a" (.field (.loc "p") "0") (callFirst "q" done))
      "a call with the pointer of the field it lends" "ok",
    ofType pair (.address "q" "a" (.field (.loc "p") "1") (callFirst "q" done))
      "a call with the pointer of another field" "core.place.ptr.param",
    { ofType pair (.address "q" "a" (.loc "s") (.assign (loc "unit")
        (.call { callee := .fn "first" } [.muts [.loc "s", .loc "p"]] [.term (v "q")] [] []) (.clear (loc "unit") done)))
      "a call with a pointer for a tuple of places" "core.place.ptr.param" with
      sig := { lentSig .mut with params := [("p", .mut, word), ("s", .mut, word)] } },
    pointerSig .shr word "p" [] (setAddr "own" done) "the address of a parameter whose pointer the signature names" "ok",
    pointerSig .shr word "p" [] (.address "q" "a" (.loc "p") (callWhole "p" "own" done))
      "the pointer that the signature names passed on" "ok",
    pointerSig .shr pair "p" ["1"] (setAddr "own" done) "the address of a field whose pointer the signature names" "ok",
    pointerSig .val word "p" [] done "a pointer in the signature for a parameter by value" "core.place.ptr.param",
    pointerSig .shr word "z" [] done "a pointer in the signature for no parameter" "core.place.ptr.param",
    pointerSig .shr word "p" ["0"] done "a pointer in the signature for a field that is none" "core.place.ptr.param",
    pointerSig .shr (.tuple []) "p" [] done "a pointer in the signature for a tuple that may be in parts" "core.place.ptr.param",
    { pointerSig .shr word "p" [] done "a pointer in the signature of another type" "core.place.ptr.param" with
      sig := { params := [("p", .shr, word)], ret := .owned word
               needs := [{ name := "own", ty := .ty (c "Nat"), place := some ("p", []) }] } },
    case_ "a register set, changed in a block and read after it"
      (start (open_ (set "rax" "Rax" "h" (flip "rax" "Rax" "h" "g" (.endAsm ["rcx", "cf"] (readRax "g")))))) "ok",
    case_ "a register that goes in with a value"
      (start (.assign (loc "rax") (full "Rax") (.asm "x86_64" ["rax"] []
        (nop (.endAsm [] done))))) "ok",
    case_ "what one register holds as the operand for another"
      (block fun s => set "rcx" "Rcx" "h" (.select (loc "rcx") "Full" (v "h") "is"
        (call "set" [nTy "Rax"] [.mut (loc "rax"), .val (.copy (payload "rcx"))] [] ["g"] s))) "ok",
    case_ "a register as the operand of an instruction that changes it"
      (block fun s => set "rcx" "Rcx" "h" (.select (loc "rcx") "Full" (v "h") "is"
        (call "set" [nTy "Rcx"] [.mut (loc "rcx"), .val (.copy (payload "rcx"))] [] ["g"] s))) "ok",
    case_ "one register changed twice by one instruction"
      (block fun s => call "set2" [nTy "Rax", nTy "Rax"] [.mut (loc "rax"), .mut (loc "rax")] [] [] s)
      "core.check.apart",
    case_ "a flag set and used in a block"
      (block fun s => set "cf" "Carry" "h" (nop (flip "cf" "Carry" "h" "g" s))) "ok",
    case_ "two blocks, one after the other" (block fun s => nop (close (open_ (nop s)))) "ok",
    case_ "an instruction that needs a value, on a register that holds none"
      (block fun s => set "rcx" "Rcx" "h" (flip "rax" "Rax" "h" "g" s)) "core.check.call",
    case_ "a register read with no value in it"
      (start (open_ (nop (.endAsm ["rcx", "cf"] (.ret (.copy (payload "rax")) []))))) "core.check.select",
    case_ "a register read after a block that does not keep it"
      (start (open_ (set "rax" "Rax" "h" (close (readRax "h"))))) "core.check.select",
    case_ "a fact about a register from one block used in the next"
      (block fun s => set "rax" "Rax" "h" (close (open_ (flip "rax" "Rax" "h" "g" s)))) "core.check.call",
    case_ "an input that holds nothing" (start (.asm "x86_64" ["rax"] [] (.endAsm [] done))) "asm.input",
    case_ "a register with a value that is no input" (start (.assign (loc "rax") (full "Rax")
      (.asm "x86_64" [] ["rax"] (.endAsm [] done)))) "asm.reg",
    case_ "a flag as an input" (start (.assign (loc "cf") (full "Carry")
      (.asm "x86_64" ["cf"] [] (.endAsm ["cf"] done)))) "asm.input",
    case_ "a flag kept after its block" (start (open_ (set "cf" "Carry" "h" (.endAsm ["rax", "rcx"] done)))) "asm.block",
    case_ "a block that ends a local that is not its register"
      (start (.asm "x86_64" [] ["rax"] (.endAsm ["rcx"] done))) "asm.block",
    case_ "a register's name declared again in its block"
      (block fun s => .endE "rax" (.var "rax" word (call "set" [nTy "Rcx"] [.mut (loc "rcx"), one] [] ["h"] s)))
      "asm.reg",
    case_ "an instruction outside a block" (start (nop done)) "asm.instr",
    case_ "an instruction after the end of its block" (block fun s => nop (close (nop (open_ s)))) "asm.instr",
    case_ "an instruction of another architecture" (block fun s => call "nopa" [] [] [] [] s) "asm.instr",
    case_ "the address of an instruction" (start (.var "p" (.fnPtr [] [] (.tuple []))
      (.assign (loc "p") (.use (.fnAddr "nop" [] [])) done))) "asm.instr",
    -- the forms of operands (`core.asm.form`)
    case_ "a register's number as its form" (held (formed "formval" (whole "rax") (register 0))) "ok",
    case_ "the number of another register as the form of one" (held (formed "formval" (whole "rcx") (register 0))) "core.asm.form",
    case_ "the number of what a register holds as its form"
      (held (formed "formval" (whole "rcx") (formOf "Register" (num (v "js.0"))))) "core.asm.form",
    case_ "a register's form as a constant" (held (formed "formval" (whole "rax") (constant 0))) "core.asm.form",
    case_ "a register that an instruction changes, by its number" (block fun s =>
      call "formreg" [nTy "Rcx"] [.mut (loc "rcx")] [.term (register 1)] [] s) "ok",
    case_ "a register that an instruction changes, by another number" (block fun s =>
      call "formreg" [nTy "Rcx"] [.mut (loc "rcx")] [.term (register 2)] [] s) "core.asm.form",
    case_ "a flag, which has no number" (block fun s =>
      call "formreg" [nTy "Carry"] [.mut (loc "cf")] [.term (register 0)] [] s) "core.asm.form",
    case_ "a part of a register, by the register's number" (held (formed "formu32" (part u32 "rcx") (register 1))) "ok",
    case_ "a constant as its form" (block (formed "formval" one (constant 1))) "ok",
    case_ "a constant's form with another value" (block (formed "formval" one (constant 2))) "core.asm.form",
    case_ "a constant's form as a register" (block (formed "formval" one (register 1))) "core.asm.form",
    case_ "a negative constant, by its bits" (block (formed "formi32" (.val (.const (.int (-1) 32 true false)))
      (constant (2 ^ 32 - 1)))) "ok",
    case_ "a negative constant, by the bits of a larger type" (block (formed "formi32"
      (.val (.const (.int (-1) 32 true false))) (constant (2 ^ 64 - 1)))) "core.asm.form",
    case_ "`true` as a constant" (block (formed "formbool" (.val (.const (.bool true))) (constant 1))) "ok",
    case_ "a register where no constant may stand" (held (call "noconst" [] [whole "rax"]
      [.term (register 0), .term truth] [])) "ok",
    case_ "a constant where none may stand" (block (call "noconst" [] [one] [.term (constant 1), .term truth] [])) "core.check.call",
    case_ "a constant where none may stand, called a register" (block (call "noconst" [] [one]
      [.term (register 0), .term truth] [])) "core.asm.form",
    -- `n` is a variable with the pointer `q`, and `m` one with `r`
    case_ "a variable's address as its form" (twoVars (formed "formmem" (mem .mut "n") (at_ "q"))) "ok",
    case_ "a contract on the address of a variable" (twoVars (call "ownaddr" [] [mem .mut "n"]
      [.term (at_ "q"), .term (apps (.const "Eq.refl" [1]) [c "Nat", num (.app (c "Ptr.virtual") (v "q"))])] [])) "ok",
    case_ "the address of another variable" (twoVars (formed "formmem" (mem .mut "n") (at_ "r"))) "core.asm.form",
    case_ "a pointer's value for its address" (twoVars (formed "formmem" (mem .mut "n") (formOf "Memory" (.nat 8)))) "core.asm.form",
    case_ "a variable's address where none is named for it" (n true (open_ (formed "formmem" (mem .mut "n")
      (formOf "Memory" (.nat 0)) (close done)))) "core.asm.form",
    case_ "one operand in memory and a register" (twoVars fun s => set "rax" "Rax" "h" (.select (loc "rax") "Full" (v "h") "is"
      (call "onemem" [] [mem .mut "n", whole "rax"] [.term (at_ "q"), .term (register 0), .term truth] [] s))) "ok",
    case_ "two operands in memory where one is allowed" (twoVars (call "onemem" [] [mem .mut "n", mem .val "m"]
      [.term (at_ "q"), .term (at_ "r"), .term truth] [])) "core.check.call",
    case_ "two operands in memory where one is allowed, the second called a register"
      (twoVars (call "onemem" [] [mem .mut "n", mem .val "m"] [.term (at_ "q"), .term (register 0), .term truth] []))
      "core.asm.form",
    behind (named (inBlock fun s => call "formmem" [] [.memAt .mut (.loc "p") (direct "q")]
        [.term (formOf "Memory" (mod64 (num (v "is.0"))))] [] s)) "the address that registers hold, as a form" "ok",
    behind (named (inBlock fun s => call "formmem" [] [.memAt .mut (.loc "p") (direct "q")]
        [.term (formOf "Memory" (.nat 1))] [] s)) "an address that registers do not hold, as a form" "core.asm.form",
    formDecl "an ordinary function that asks for a form" { params := [("s", .val, word)], needs := [formEntry "q" "s"] },
    formDecl "a form for no operand" (instr { params := [("s", .val, word)], needs := [formEntry "q" "t"] }),
    formDecl "two forms for one operand"
      (instr { params := [("s", .val, word)], needs := [formEntry "q" "s", formEntry "r" "s"] }),
    formDecl "a form of another type"
      (instr { params := [("s", .val, word)], needs := [{ name := "q", ty := .ty (c "Nat"), form := some "s" }] }),
    formDecl "a form for a number behind a borrow" (instr { params := [("s", .shr, word)], needs := [formEntry "q" "s"] }),
    case_ "an ordinary call in a block" (block fun s => call "plainfn" [] [] [] [] s) "asm.code",
    case_ "a value computed in a block" (block fun s => .var "b" word
      (.assign (loc "b") (.use (.const (wordVal 1))) s)) "asm.code",
    case_ "a register written with an assignment in a block" (block fun s => .clear (loc "rax")
      (.assign (loc "rax") (full "Rax") s)) "asm.code",
    case_ "a branch in a block" (block fun s => .case (.const (.bool true)) "h" [("true", none, s), ("false", none, s)])
      "asm.code",
    case_ "a return out of a block" (start (open_ (nop done))) "asm.block",
    case_ "a jump out of a block" (start (.join "J" [] [] done (open_ (nop (.jump "J" []))))) "asm.block",
    case_ "a block in a block" (block fun s => .asm "x86_64" [] [] (.endAsm [] s)) "asm.code",
    case_ "the end of a block with no start" (start (.endAsm [] done)) "asm.block",
    case_ "a register the block does not list"
      (start (.assign (loc "rax") (full "Rax") (.asm "x86_64" [] ["rcx"] (set "rax" "Rax" "h" (.endAsm ["rcx"] done)))))
      "asm.operand",
    case_ "a register of another architecture listed" (start (.asm "x86_64" [] ["x0"] (.endAsm [] done))) "asm.reg",
    case_ "a local that is no register listed" (start (.asm "x86_64" [] ["unit"] (.endAsm [] done))) "asm.reg",
    case_ "two locals for one register" (start (reg_ "again" "Rax"
      (.asm "x86_64" [] ["rax", "again"] (.endAsm [] done)))) "asm.reg",
    case_ "an ordinary local as an operand" (start (.var "b" word (.assign (loc "b") (.use (.const (wordVal 1)))
      (open_ (call "set" [nTy "Rax"] [.mut (loc "rax"), .val (.copy (loc "b"))] [] ["h"] (close done)))))) "asm.operand",
    case_ "a loop, whose label says what the register holds"
      (block fun s => setA "h" (.labels [lab "top" 1 ["rax"] [("k", fullAt "rax1")] (flipA "k" "g"
        (jfull "p" "j" (to "top" ["g"]) s))] (to "top" ["h"]))) "ok",
    case_ "labels that jump to each other"
      (block fun s => setA "h" (.labels
        [lab "even" 1 ["rax"] [("k", fullAt "rax1")] (flipA "k" "g" (jfull "p" "j" (to "done" ["g"]) (to "odd" ["g"]))),
         lab "odd" 2 ["rax"] [("m", fullAt "rax2")] (flipA "m" "n" (jfull "q" "i" (to "even" ["n"]) (to "done" ["n"]))),
         lab "done" 3 ["rax"] [("z", fullAt "rax3")] (flipA "z" "y" s)] (to "even" ["h"]))) "ok",
    case_ "what a jump says, used on the way into its label"
      (block fun s => .labels [lab "yes" 1 ["rax"] [("k", fullAt "rax1")] (flipA "k" "g" s)]
        (jfull "p" "j" (.jump "yes" [.term (.app (v "p") (v "j"))]) (setA "h" (to "yes" ["h"])))) "ok",
    case_ "what a jump says, used where it did not jump"
      (block fun s => .labels [lab "yes" 1 ["rax"] [("k", fullAt "rax1")] (flipA "k" "g" s)]
        (jfull "p" "j" (.jump "yes" [.term (.app (v "p") (v "j"))]) (.jump "yes" [.term (.app (v "p") (v "j"))])))
      "core.check.join",
    case_ "a label that comes before its branch point in the text"
      (block fun s => .labels [lab "back" 1 [] [] (.goto jmp (.jump "check" [])),
          lab "check" 2 [] [] (.labels [] (jfull "p" "j" (.jump "back" []) s))]
        (.goto jmp (.jump "check" []))) "ok",
    case_ "a block that never ends"
      (start (open_ (.labels [lab "top" 1 [] [] (nop (.goto jmp (.jump "top" [])))] (.jump "top" [])))) "ok",
    case_ "a fact about a register that no path to the label changes"
      (block fun s => setA "h" (.labels [lab "top" 1 [] [] (jfull "p" "j" (.jump "top" []) (flipA "h" "g" s))]
        (.jump "top" []))) "ok",
    case_ "a register changed on a path and not listed at the label"
      (block fun s => setA "h" (.labels [lab "top" 1 [] [] (flipA "h" "g" (jfull "p" "j" (.jump "top" []) s))]
        (.jump "top" []))) "core.check.join",
    case_ "a fact from before a label about a register that it lists"
      (block fun s => setA "h" (.labels [lab "top" 1 ["rax"] [] (flipA "h" "g" (jfull "p" "j" (.jump "top" []) s))]
        (.jump "top" []))) "core.check.call",
    case_ "a fact from one label used after another"
      (block fun s => .labels [lab "a" 1 ["rax"] [] (setA "h" (.jump "b" [])),
          lab "b" 2 ["rax"] [] (flipA "h" "g" s)] (jfull "p" "j" (.jump "b" []) (.jump "a" []))) "core.check.call",
    case_ "a label's need that the line above it does not prove"
      (block fun s => .labels [lab "top" 1 ["rax"] [("k", fullAt "rax1")] (flipA "k" "g" s)] (to "top" ["unit"]))
      "core.check.join",
    case_ "a jump with too few proofs"
      (block fun s => .labels [lab "top" 1 ["rax"] [("k", fullAt "rax1")] (flipA "k" "g" s)] (.jump "top" []))
      "core.check.join",
    case_ "a register that is gone at a label"
      (block fun s => .labels [{ lab "top" 1 [] [] (nop s) with fst := { name := "top", order := 1, gone := ["b"] } }]
        (.jump "top" [])) "core.check.join",
    case_ "a value that one way in ends" (start (.var "b" word (.assign (loc "b") (.use (.const (wordVal 1)))
      (open_ (.labels [({ name := "top", order := 1, gone := ["b"] }, nop (close done))]
        (jfull "p" "j" (.clear (loc "b") (.jump "top" [])) (.jump "top" []))))))) "ok",
    case_ "a value read after a label where one way in ended it"
      (start (.var "b" word (.assign (loc "b") (.use (.const (wordVal 1)))
      (open_ (.labels [({ name := "top", order := 1, gone := ["b"] }, nop (close (.ret (.copy (loc "b")) [])))]
        (jfull "p" "j" (.clear (loc "b") (.jump "top" [])) (.jump "top" []))))))) "core.check.copy",
    case_ "a value that one way in ends and the label does not say so"
      (start (.var "b" word (.assign (loc "b") (.use (.const (wordVal 1)))
      (open_ (.labels [lab "top" 1 [] [] (nop (close done))]
        (jfull "p" "j" (.clear (loc "b") (.jump "top" [])) (.jump "top" []))))))) "core.check.join",
    case_ "a jump to a label of a block that ended"
      (block fun s => .labels [lab "top" 1 [] [] (close (open_ (jfull "p" "j" (.jump "top" []) s)))] (.jump "top" []))
      "asm.block",
    case_ "a jump to a label from after its block"
      (start (open_ (.labels [lab "top" 1 [] [] (close (.jump "top" []))] (.jump "top" [])))) "asm.label",
    case_ "two labels of a block with one name"
      (block fun s => .labels [lab "top" 1 [] [] (.labels [lab "top" 2 [] [] s] (.jump "top" []))] (.jump "top" []))
      "asm.label",
    case_ "labels outside asm code" (start (.labels [lab "top" 1 [] [] done] (.jump "top" []))) "asm.label",
    case_ "an instruction on the way into a label"
      (block fun s => .labels [lab "top" 1 [] [] s] (jfull "p" "j" (nop (.jump "top" [])) (.jump "top" []))) "asm.jump",
    case_ "a jump out of a block with an instruction"
      (start (.join "J" [] [] done (open_ (.goto jmp (.jump "J" []))))) "asm.block",
    case_ "a jump whose result is stored" (block fun s => .var "b" .bool (.assign (loc "b") (jfullCall "p") s)) "asm.jump",
    case_ "an instruction that does not jump as a jump"
      (block fun s => .labels [lab "top" 1 [] [] s] (.goto (.call { callee := .fn "nop" } [] [] [] []) (.jump "top" [])))
      "asm.jump",
    case_ "a conditional jump that says it always jumps"
      (block fun s => .labels [lab "top" 1 [] [] s] (.goto (jfullCall "p") (.jump "top" []))) "asm.jump",
    case_ "a jump that always jumps with a next line"
      (block fun s => .labels [lab "top" 1 [] [] s] (.branch jmp "j" (.jump "top" []) (.jump "top" []))) "asm.jump",
    { case_ "an instruction with a body" done "asm.instr" with
      bodies := [("pair_get", pairGetBody), ("nop", retUnit [])] } ]

/-- Each case as a program of its own: its function is `main`, after the
declarations of `withDecls`. The base program needs `Shares.withWitnesses`
and `Shares.withCharters`. -/
def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  (cases ++ filledCases ++ arithCases ++ elemCases).map (fun t =>
    (s!"kernel proofs, {t.name}", { P with fns := P.fns ++ [("main", t.sig)], bodies := [("main", t.body)] })) ++
  traitCases.map (fun t => (s!"trait members, {t.name}", traitProgram P t)) ++
  staticCases.map (fun t => (s!"statics, {t.name}", traitProgram P t)) ++
  primCases.map (fun t => (s!"primitive operations, {t.name}", traitProgram P t)) ++
  joinCases.map (fun t => (s!"joins, {t.name}", traitProgram P t)) ++
  keepCases.map (fun t => (s!"joins keep, {t.name}", traitProgram P t)) ++
  dropCases.map (fun t => (s!"drops, {t.name}", traitProgram P t)) ++
  foreignCases.map (fun t => (s!"foreign entries, {t.name}", traitProgram P t)) ++
  foreignObjectCases.map (fun t => (s!"foreign objects, {t.name}", traitProgram P t)) ++
  foreignEnumCases.map (fun t => (s!"foreign enums, {t.name}", traitProgram P t)) ++
  scopeCases.map (fun t => (s!"scope pins, {t.name}", traitProgram P t)) ++
  signatureNameCases.map (fun t => (s!"signature names, {t.name}", traitProgram P t)) ++
  exclusiveScopeCases.map (fun t => (s!"exclusive scopes, {t.name}", traitProgram P t)) ++
  keyedScopeCases.map (fun t => (s!"keyed scopes, {t.name}", traitProgram P t)) ++
  clearCases.map (fun t => (s!"clears, {t.name}", traitProgram P t)) ++
  fieldNameCases.map (fun t => (s!"field names, {t.name}", traitProgram P t)) ++
  consumeCases.map (fun t => (s!"consuming arms, {t.name}", traitProgram P t)) ++
  copyCases.map (fun t => (s!"copies, {t.name}", traitProgram P t)) ++
  permStructCases.map (fun t => (s!"permission structs, {t.name}", traitProgram P t)) ++
  classCases.map (fun t => (s!"classes, {t.name}", traitProgram P t)) ++
  appliedCases.map (fun t => (s!"built types, {t.name}", traitProgram P t)) ++
  closedCases.map (fun t => (s!"closed, {t.name}", traitProgram P t)) ++
  transportCases.map (fun t => (s!"transports, {t.name}", traitProgram P t)) ++
  erasedPhantomCases.map (fun t => (s!"erased Phantom values, {t.name}", traitProgram P t)) ++
  bindCases.map (fun t => (s!"binds, {t.name}", traitProgram P t)) ++
  returnedResultCases.map (fun t => (s!"returned logical results, {t.name}", traitProgram P t)) ++
  depTupleCases.map (fun t => (s!"dependent tuples, {t.name}", traitProgram P t)) ++
  placeProofCases.map (fun t => (s!"tuples of places, {t.name}", traitProgram P t)) ++
  dropDefCases.map (fun t => (s!"drop definitions, {t.name}", traitProgram P t)) ++
  dropContractCases.map (fun t => (s!"the contract of Drop, {t.name}", traitProgram P t)) ++
  listCases.map (fun t => (s!"array contents, {t.name}", traitProgram P t)) ++
  arrayLengthCases.map (fun t => (s!"array lengths, {t.name}", traitProgram P t)) ++
  layoutCases.map (fun t => (s!"layout, {t.name}", traitProgram P t)) ++
  (exactCases P).map (fun t => (s!"exact types, {t.name}", traitProgram P t)) ++
  (logicFormCases P).map (fun t => (s!"forms, {t.name}", traitProgram P t)) ++
  (unknownCases P).map (fun t => (s!"unknown types, {t.name}", traitProgram P t)) ++
  sizeCases.map (fun t => (s!"size, {t.name}", traitProgram P t)) ++
  conditionCases.map (fun t => (s!"conditions, {t.name}", traitProgram P t)) ++
  lengthCases.map (fun t => (s!"size at a length, {t.name}", traitProgram P t)) ++
  machineCases.map (fun t => (s!"layout of a target, {t.name}", machineProgram P t)) ++
  alignCases.map (fun t => (s!"declared alignment, {t.name}", machineProgram P t)) ++
  openAlignCases.map (fun t => (s!"declared alignment, {t.name}", traitProgram P t)) ++
  extCases.map (fun t => (s!"memory prelude, {t.name}", traitProgram P t)) ++
  orderCases.map (fun t => (s!"admission order, {t.name}", traitProgram P t)) ++
  propCases.map (fun t => (s!"declared propositions, {t.name}", traitProgram P t)) ++
  boundCases.map (fun t => (s!"bound declarations, {t.name}", traitProgram P t)) ++
  seqCases.map (fun t => (s!"sequence contents, {t.name}", traitProgram P t)) ++
  replaceCases.map (fun t => (s!"replace, {t.name}", traitProgram P t)) ++
  unionCases.map (fun t => (s!"unions, {t.name}", traitProgram P t)) ++
  asmCases.map fun t => (s!"asm code, {t.name}", traitProgram P t)

/-! ## Erased calls (`fn.erase.body`: erased functions call no cycle) -/

/-- `erased fn worker<; s: Bool>() -> ()`, the signature both programs give
`worker` (and `relay`). -/
def erasedCallSig : Sig := { generic := [("s", .ty boolTy)], erased := true }

/-- `main` calls the erased `worker` at `Bool.true`. `worker` calls `relay`,
which returns; or, planted, `worker` calls itself, so the erased functions
call each other in a cycle. -/
def erasedCallProgram (base : Program) (cycle : Bool) : Program :=
  let call (g : String) (ix : KTm) (rest : S) : S :=
    .erasedCall [] { callee := .fn g, indices := [ix] } [] rest
  let worker := ("worker", erasedCallSig,
    some (call (if cycle then "worker" else "relay") (v "s") (retUnit [])))
  let relay := ("relay", erasedCallSig, some (retUnit []))
  let mainSig : Sig := { ret := .owned (.int 32 false false) }
  let mainBody : S := call "worker" (c "Bool.true") (.ret (.const (.int 42 32 false false)) [])
  { base with
    fns := base.fns ++ [("main", mainSig)], bodies := [("main", mainBody)]
    erasedFns := (if cycle then [] else [relay]) ++ [worker] }

/-- The two erased-call programs, the cycle rejected (`fn.erase.body`). -/
def erasedCallPrograms (base : Program) : List (String × Program) :=
  [("erased calls, forward", erasedCallProgram base false),
   ("erased calls, cycle", erasedCallProgram base true)]

/-- Each fill case as a program of its own, its function `main`. -/
def fillPrograms (base : Program) : List (String × Program) :=
  let P := withDecls base
  fillCases.map fun t =>
    (s!"holes, {t.name}", { P with fns := P.fns ++ [("main", t.sig)], bodies := [("main", t.body)] })

end Proverb.CoreSpec.Kernel.KernelLitmus
