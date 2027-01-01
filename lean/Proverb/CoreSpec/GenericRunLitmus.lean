import Proverb.CoreSpec.KernelLitmus

/-!
# Chapter 13 programs that run generic functions

Accepted programs whose `main` calls generic functions at several
instances: values of a type parameter moved in and out, generic structs
built and taken apart, a generic call at a compound type argument, a trait
member called through a bound, and a generic enum matched. They are written
to `litmus-chapter13/` by `Export.lean`, so `cargo xtask diff-run --core`
runs each by the model of chapter 13, by the model of its erased IR and on
every backend, and `cargo xtask lean-compare erase` compares their erasure.
They are the corpus for compiling generic functions through shared bodies
and witness tables (issues/witness-table-dictionaries.md).
-/
namespace Proverb.CoreSpec.Kernel.GenericRunLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus

abbrev Sg := FnSig KTm KTy

def T : Ty := .param "T"
def i32 : Ty := .int 32 true false
def i64 : Ty := .int 64 true false
def u32 : Ty := .int 32 false false
def u64 : Ty := .int 64 false false

def int (value : Int) (width : Nat) (signed : Bool) : Operand KTm KTy :=
  .const (.int value width signed false)

/-- `struct GPair<T> { a: T, b: T }` -/
def gpair (t : Ty) : Ty := .named "GPair" [t] [] []
def gpairDecl : StructDecl :=
  { name := "GPair", typeParams := [{ name := "T" }], fields := [("a", T), ("b", T)], plain := true }

/-- `enum GOpt<T> { None, Some(T) }` -/
def gopt (t : Ty) : Ty := .named "GOpt" [t] [] []
def goptDecl : EnumDecl :=
  { name := "GOpt", typeParams := [{ name := "T" }], variants := [("None", []), ("Some", [T])], plain := true }

/-- `trait Val { fn val(x: &Self) -> u32; }` -/
def valTrait : TraitDecl :=
  { name := "Val", interface := .lam (.sort 1) boolTy
    members := [("val", { params := [("x", .shr, .param "Self")], ret := .owned u32 })] }

/-- `fn <name>(x: &<t>) -> u32 { <n> }`, the implementation of `Val` for `t`. -/
def valFn (t : Ty) (n : Int) : Sg × S :=
  ({ params := [("x", .shr, t)], ret := .owned u32 }, .ret (int n 32 false) [])

def valImpl (t : Ty) (f : String) : Impl :=
  { name := s!"val_{f}", ty := t, trait := "Val", witness := star, members := [("val", f)] }

/-- The evidence elaboration writes for `t: Val` here
(`core.check.evidence`): the bound at a type parameter, else the
implementation for the type, `GPair<X>`'s with `X`'s evidence. -/
def valEv : Ty → Ev
  | .param a => .bound (.param a) 0 []
  | .named "GPair" [X] [] _ => .impl "val_pair" [X] [] [valEv X]
  | .int 8 false false => .impl "val_u8_val" [] [] []
  | _ => .impl "val_u64_val" [] [] []

/-- The evidence for `t: Big`: the bound at a type parameter, else the
implementation for `u8` or for `u64`. -/
def bigEv : Ty → Ev
  | .param a => .bound (.param a) 0 []
  | .int 8 false false => .impl "big_u8" [] [] []
  | _ => .impl "big_u64" [] [] []

/-- The evidence for `t: Pass`, implemented for `u8` alone. -/
def passEv : Ty → Ev
  | .param a => .bound (.param a) 0 []
  | _ => .impl "pass_u8" [] [] []

/-- The evidence that a tuple built from `u8`, or `u8`, is a `Scope`
(`gen.scope.tuple`). -/
def scopeEv : Ty → Ev
  | .tuple ts _ => .impl (tupleScopeImplName ts.length) ts [] (ts.map scopeEv)
  | _ => .impl "scope_u8" [] [] []

/-- The evidence for the bounds of the generic functions below at `types`,
as elaboration writes it. -/
def callEv (f : String) (types : List Ty) : List Ev :=
  match f, types with
  | "sum", [t] | "gval", [t] | "pair_sum", [t] | "vhold_dropper", [t] => [valEv t]
  | "both", [t] => [bigEv t]
  | "pass_dyn", t :: _ | "pass_u32", t :: _ | "keep_dyn", t :: _ => [passEv t]
  | "by_byte", [_] => [.impl "mix_u32_mix8" [] [] []]
  | "within", [t] => [scopeEv t]
  | "both_within", _ => [.impl "during_u8" [] [] []]
  | "by_half", [_] => [.impl "mix_u32_mix16" [] [] []]
  | _, _ => []

def call (f : String) (types : List Ty) (args : List (Arg KTm KTy)) : RVal KTm KTy :=
  .call { callee := .fn f, types, evidence := callEv f types } args [] [] []

/-- `drop<T>(move p)` (`core.ctx.drop`). -/
def dropSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("x", .val, T)], ret := .owned (.tuple [])
    intrinsic := some .drop }

/-- `fn id<T>(x: T) -> T { x }` -/
def idSig : Sg := { typeParams := [{ name := "T" }], params := [("x", .val, T)], ret := .owned T }
def idBody : S := .ret (.move (loc "x")) []

/-- `fn mk<T>(x: T, y: T) -> GPair<T> { GPair { a: x, b: y } }` -/
def mkSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("x", .val, T), ("y", .val, T)], ret := .owned (gpair T) }
def mkBody : S :=
  .var "p" (gpair T) (.assign (loc "p")
    (.struct (gpair T) [("a", .move (loc "x")), ("b", .move (loc "y"))] [])
    (.ret (.move (loc "p")) []))

/-- `fn swap<T>(p: GPair<T>) -> GPair<T> { GPair { a: p.b, b: p.a } }` -/
def swapSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("p", .val, gpair T)], ret := .owned (gpair T) }
def swapBody : S :=
  .unpack (loc "p") (.var "q" (gpair T) (.assign (loc "q")
    (.struct (gpair T) [("a", .move (.field (loc "p") "b")), ("b", .move (.field (loc "p") "a"))] [])
    (.ret (.move (loc "q")) [])))

/-- `fn nest<T>(x: T, y: T) -> GPair<T> { id::<GPair<T>>(mk(x, y)) }`: a
generic call at a compound type argument. -/
def nestSig : Sg := mkSig
def nestBody : S :=
  .var "p" (gpair T) (.assign (loc "p") (call "mk" [T] [.val (.move (loc "x")), .val (.move (loc "y"))])
    (.var "q" (gpair T) (.assign (loc "q") (call "id" [gpair T] [.val (.move (loc "p"))])
      (.ret (.move (loc "q")) []))))

/-- `fn gfirst<T>(p: &GPair<T>) -> &T { p.a }`: a generic accessor. -/
def gfirstSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("p", .shr, gpair T)], ret := .places [(false, T)] }
def gfirstBody : S := .retPlaces [.field (loc "p") "a"] []

/-- `fn gget_or<T>(o: &GOpt<T>, d: &T) -> &T`: the payload of `Some`, read
through `o@Some.0`, else `d`. -/
def ggetOrSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("o", .shr, gopt T), ("d", .shr, T)]
    ret := .places [(false, T)] }
def ggetOrBody : S :=
  .casePlace false (loc "o") "h"
    [("None", .retPlaces [loc "d"] []), ("Some", .retPlaces [.field (.payload (loc "o") "Some") "0"] [])]

/-- `fn gval<T: Val>(p: &GPair<T>) -> u32 { let h = gfirst::<T>(p); Val::val(&h) }`:
a generic body holding a place a generic accessor yields. -/
def gvalSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["Val"] }], params := [("p", .shr, gpair T)], ret := .owned u32 }
def gvalBody : S :=
  .holdCall "h" { callee := .fn "gfirst", types := [T] } [.shr (loc "p")] [] [] [] <|
  .var "r" u32 <| .assign (loc "r") (.call { callee := .member "Val" [T] "val", evidence := [valEv T] } [.shr (loc "h")] [] [] []) <|
  .release "h" [] <| .ret (.copy (loc "r")) []

/-- `fn sum<T: Val>(x: &T, y: &T) -> u32 { Val::val(x) + Val::val(y) }` -/
def sumSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["Val"] }], params := [("x", .shr, T), ("y", .shr, T)]
    ret := .owned u32 }
def addSig : Sg :=
  { params := [("a0", .val, u32), ("a1", .val, u32)], ret := .owned u32
    intrinsic := some (.arith .add .wrapping) }
def sumBody : S :=
  let val (x : String) : RVal KTm KTy :=
    .call { callee := .member "Val" [T] "val", evidence := [valEv T] } [.shr (loc x)] [] [] []
  .var "a" u32 (.assign (loc "a") (val "x")
    (.var "b" u32 (.assign (loc "b") (val "y")
      (.var "r" u32 (.assign (loc "r") (call "add" [] [.val (.copy (loc "a")), .val (.copy (loc "b"))])
        (.ret (.copy (loc "r")) []))))))

/-- `fn get_or<T>(o: GOpt<T>, d: T) -> T { match o { Some(x) => x, None() => d } }`.
The arm that keeps `x` drops `d`; `None()` moves `o` (RFC 0034), so the
arm ends it. -/
def getOrSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("o", .val, gopt T), ("d", .val, T)], ret := .owned T }
def getOrBody : S :=
  .case (.move (loc "o")) "h"
    [("None", some [], .ret (.move (loc "d")) []),
     ("Some", some ["x"], .var "u" (.tuple []) (.assign (loc "u") (call "drop" [T] [.val (.move (loc "d"))])
        (.ret (.move (loc "x")) [])))]

/-- `trait Big: Val { fn big(x: &Self) -> u32 { Val::val(x) } }`: a member
with a default body, of a trait with a supertrait. -/
def bigTrait : TraitDecl :=
  { name := "Big", interface := .lam (.sort 1) boolTy, supers := ["Val"]
    members := [("big", { params := [("x", .shr, .param "Self")], ret := .owned u32 })]
    defaults := [("big", "big_default")] }

/-- The default body of `big`, which takes `Self: Big` first. -/
def bigDefaultSig : Sg :=
  { typeParams := [{ name := "Self", bounds := ["Big"], maybeLinear := true }], params := [("x", .shr, .param "Self")]
    ret := .owned u32 }
def bigDefaultBody : S :=
  .var "a" u32 (.assign (loc "a")
    (.call { callee := .member "Val" [.param "Self"] "val", evidence := [.bound (.param "Self") 0 [0]] }
      [.shr (loc "x")] [] [] [])
    (.ret (.copy (loc "a")) []))

/-- `impl Big for u8 { fn big(x: &u8) -> u32 { 100 } }`, and `impl Big
for u64 {}`, which uses the default. -/
def bigImpls : List Impl :=
  [{ name := "big_u8", ty := .int 8 false false, trait := "Big", witness := star, members := [("big", "u8_big")]
     supers := [valEv (.int 8 false false)] },
   { name := "big_u64", ty := u64, trait := "Big", witness := star, supers := [valEv u64] }]

/-- `impl<T: Val> Val for GPair<T> { fn val(x: &GPair<T>) -> u32 { 30 } }`:
its function takes the implementation's parameter first. -/
def pairValImpl : Impl :=
  { name := "val_pair", typeParams := [{ name := "T", bounds := ["Val"] }], ty := gpair T, trait := "Val", witness := star
    members := [("val", "pair_val")] }
def pairValSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["Val"] }], params := [("x", .shr, gpair T)]
    ret := .owned u32 }

/-- `fn both<T: Big>(x: &T) -> u32 { Big::big(x) + Val::val(x) }`: a member
of the bound and one of its supertrait. -/
def bothSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["Big"] }], params := [("x", .shr, T)], ret := .owned u32 }
def bothBody : S :=
  let m (I f : String) (via : List Nat) : RVal KTm KTy :=
    .call { callee := .member I [T] f, evidence := [.bound T 0 via] } [.shr (loc "x")] [] [] []
  .var "a" u32 (.assign (loc "a") (m "Big" "big" [])
    (.var "b" u32 (.assign (loc "b") (m "Val" "val" [0])
      (.var "r" u32 (.assign (loc "r") (call "add" [] [.val (.copy (loc "a")), .val (.copy (loc "b"))])
        (.ret (.copy (loc "r")) []))))))

/-- `struct Guard { n: u32 }` with a `Drop` implementation whose `drop`
does nothing, and `struct Outer { g: Guard, x: u32 }`, which has none but
holds a field that does: a value of either has cleanup (`core.ctx.drop`). -/
def guard : Ty := .named "Guard" [] [] []
def outer : Ty := .named "Outer" [] [] []
def guardDecl : StructDecl := { name := "Guard", fields := [("n", u32)], drop := some "guard_drop" }
def outerDecl : StructDecl := { name := "Outer", fields := [("g", guard), ("x", u32)], plain := true }
def guardDropSig : Sg :=
  { params := [("self", .mut, guard)], ret := .owned (.tuple []), dropDef := true }

/-- `struct Holder<T> { v: T }` with `impl<T> Drop for Holder<T>`, whose
`drop` does nothing. -/
def holder (t : Ty) : Ty := .named "Holder" [t] [] []
def holderDecl : StructDecl :=
  { name := "Holder", typeParams := [{ name := "T" }], fields := [("v", T)], drop := some "holder_drop" }
def holderDropSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("self", .mut, holder T)], ret := .owned (.tuple [])
    dropDef := true }

/-- `struct VHold<T: Val> { v: T }` with `impl<T: Val> Drop for
VHold<T>`, whose `drop` calls a member of the bound:
`fn drop(&mut self) { let n = Val::val(&self.v); }`. A `VHold<t>` carries
the evidence for `t: Val` (`core.check.evidence`). -/
def vhold (t : Ty) : Ty := .named "VHold" [t] [] [valEv t]
def valT : TyParam := { name := "T", bounds := ["Val"] }
def vholdDecl : StructDecl :=
  { name := "VHold", typeParams := [valT], fields := [("v", T)], drop := some "vhold_drop" }
def vholdDropSig : Sg :=
  { typeParams := [valT], params := [("self", .mut, vhold T)], ret := .owned (.tuple []), dropDef := true }
def vholdDropBody : S :=
  .var "n" u32 (.assign (loc "n")
    (.call { callee := .member "Val" [T] "val", evidence := [valEv T] } [.shr (.field (loc "self") "v")] [] [] [])
    (.ret (.const .unit) []))

/-- `drop(x); n` -/
def dropThen (t : Ty) (x : String) (n : Int) : S :=
  .var "u" (.tuple []) (.assign (loc "u") (call "drop" [t] [.val (.move (loc x))])
    (.ret (int n 32 false) []))

/-- `fn <name><T>(x: T) -> u32 { drop(<built from x>); n }`: a value of a
type that mentions `T`, dropped in the generic body. -/
def dropperSig : Sg := { typeParams := [{ name := "T" }], params := [("x", .val, T)], ret := .owned u32 }
def dropper (t : Ty) (v : RVal KTm KTy) (n : Int) : S :=
  .var "v" t (.assign (loc "v") v (dropThen t "v" n))

/-- `fn pair_drop<T>(x: T, y: T) -> u32 { drop(GPair { a: x, b: y }); 2 }` -/
def pairDropSig : Sg :=
  { typeParams := [{ name := "T" }], params := [("x", .val, T), ("y", .val, T)], ret := .owned u32 }
def pairDropBody : S :=
  dropper (gpair T) (.struct (gpair T) [("a", .move (loc "x")), ("b", .move (loc "y"))] []) 2

/-- The generic functions that drop values of a type that mentions `T`:
`consume` drops `x`; `opt_drop`, `tup_drop` and `holder_drop` drop
`GOpt::Some(x)`, `(x, 5)` and `Holder { v: x }`. -/
def droppers : List (String × Sg × S) :=
  [("consume", dropperSig, dropThen T "x" 1), ("pair_drop", pairDropSig, pairDropBody),
   ("opt_drop", dropperSig, dropper (gopt T) (.variant (gopt T) "Some" [.move (loc "x")] []) 3),
   ("tup_drop", dropperSig, dropper (.tuple [T, u32]) (.tuple [.move (loc "x"), int 5 32 false]) 4),
   ("hold_drop", dropperSig, dropper (holder T) (.struct (holder T) [("v", .move (loc "x"))] []) 5),
   ("holder_drop", holderDropSig, .ret (.const .unit) []),
   ("vhold_drop", vholdDropSig, vholdDropBody),
   ("vhold_dropper", { dropperSig with typeParams := [valT] },
     dropper (vhold T) (.struct (vhold T) [("v", .move (loc "x"))] []) 6)]

/-- `fn second<A, B>(x: A, y: B) -> B { drop(x); y }` and
`fn mixed<T>(x: T) -> u32 { second::<T, u32>(x, 5) }`: a shared call at
type arguments of which only some are dynamic. -/
def secondSig : Sg :=
  { typeParams := [{ name := "A" }, { name := "B" }], params := [("x", .val, .param "A"), ("y", .val, .param "B")]
    ret := .owned (.param "B") }
def secondBody : S :=
  .var "u" (.tuple []) (.assign (loc "u") (call "drop" [.param "A"] [.val (.move (loc "x"))])
    (.ret (.move (loc "y")) []))
def mixedBody : S :=
  .var "r" u32 (.assign (loc "r") (call "second" [T, u32] [.val (.move (loc "x")), .val (int 5 32 false)])
    (.ret (.copy (loc "r")) []))

/-- `trait Pass { fn pass<U>(x: &Self, y: U) -> U; fn keep<U>(x: &Self, y:
U, n: u32) -> u32; }`, generic members, implemented for `u8` by
`u8_pass` (`y`) and `u8_keep` (`drop(y); n`). -/
def U : Ty := .param "U"
def V : Ty := .param "V"
def passSig : Sg := { typeParams := [{ name := "U" }], params := [("x", .shr, .param "Self"), ("y", .val, U)], ret := .owned U }
def keepSig : Sg :=
  { typeParams := [{ name := "U" }], params := [("x", .shr, .param "Self"), ("y", .val, U), ("n", .val, u32)]
    ret := .owned u32 }
def passTrait : TraitDecl :=
  { name := "Pass", interface := .lam (.sort 1) boolTy, members := [("pass", passSig), ("keep", keepSig)] }
def passImpl : Impl :=
  { name := "pass_u8", ty := .int 8 false false, trait := "Pass", witness := star,
    members := [("pass", "u8_pass"), ("keep", "u8_keep")] }
def u8PassSig : Sg :=
  { typeParams := [{ name := "U" }], params := [("x", .shr, .int 8 false false), ("y", .val, U)], ret := .owned U }
def u8KeepSig : Sg :=
  { typeParams := [{ name := "U" }], params := [("x", .shr, .int 8 false false), ("y", .val, U), ("n", .val, u32)]
    ret := .owned u32 }
def u8KeepBody : S :=
  .var "u" (.tuple []) (.assign (loc "u") (call "drop" [U] [.val (.move (loc "y"))]) (.ret (.copy (loc "n")) []))
def memberCall (m : String) (types : List Ty) (args : List (Arg KTm KTy)) : RVal KTm KTy :=
  .call { callee := .member "Pass" [T] m, types, evidence := [passEv T] } args [] [] []
/-- `fn pass_dyn<T: Pass, V>(s: &T, v: V) -> V { Pass::pass::<V>(s, v) }`,
`fn pass_u32<T: Pass>(s: &T) -> u32 { Pass::pass::<u32>(s, 6) }` and
`fn keep_dyn<T: Pass, V>(s: &T, v: V) -> u32 { Pass::keep::<V>(s, v, 4) }`. -/
def passT : TyParam := { name := "T", bounds := ["Pass"] }
def passDynSig : Sg := { typeParams := [passT, { name := "V" }], params := [("s", .shr, T), ("v", .val, V)], ret := .owned V }
def passDynBody : S :=
  .var "r" V (.assign (loc "r") (memberCall "pass" [V] [.shr (loc "s"), .val (.move (loc "v"))])
    (.ret (.move (loc "r")) []))
def passU32Sig : Sg := { typeParams := [passT], params := [("s", .shr, T)], ret := .owned u32 }
def passU32Body : S :=
  .var "r" u32 (.assign (loc "r") (memberCall "pass" [u32] [.shr (loc "s"), .val (int 6 32 false)])
    (.ret (.copy (loc "r")) []))
def keepDynSig : Sg := { typeParams := [passT, { name := "V" }], params := [("s", .shr, T), ("v", .val, V)], ret := .owned u32 }
def keepDynBody : S :=
  .var "r" u32 (.assign (loc "r") (memberCall "keep" [V] [.shr (loc "s"), .val (.move (loc "v")), .val (int 4 32 false)])
    (.ret (.copy (loc "r")) []))

/-- `trait Mix<R> { fn mix(x: &Self, r: R) -> u32; }`, implemented for `u32`
at `u8` (`10`) and at `u16` (`20`): one type with two member tables, one
per argument of the trait. -/
def u8 : Ty := .int 8 false false
def u16 : Ty := .int 16 false false
def mixTrait : TraitDecl :=
  { name := "Mix", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["R"]
    members := [("mix", { params := [("x", .shr, .param "Self"), ("r", .val, .param "R")], ret := .owned u32 })] }
def mixImpl (R : Ty) (f : String) : Impl :=
  { name := s!"mix_{f}", ty := u32, trait := "Mix", witness := star, args := [R], members := [("mix", f)] }
def mixFn (R : Ty) : Sg := { params := [("x", .shr, u32), ("r", .val, R)], ret := .owned u32 }
/-- `fn mix_at<T: Mix<R>>(x: &T) -> u32 { Mix::<R>::mix(x, 1) }`, at `R`
`u8` (`by_byte`) and `u16` (`by_half`). -/
def mixAtSig (R : Ty) : Sg :=
  { typeParams := [{ name := "T", bounds := [{ trait := "Mix", args := [R] }] }], params := [("x", .shr, T)]
    ret := .owned u32 }
def mixAtBody (R : Ty) (w : Nat) : S :=
  .var "r" u32 (.assign (loc "r")
    (.call { callee := .member "Mix" [T, R] "mix", evidence := [.bound T 0 []] } [.shr (loc "x"), .val (int 1 w false)] [] [] [])
    (.ret (.copy (loc "r")) []))

/-- `fn pair_sum<T: Val>(p: &GPair<T>) -> u32 { sum::<GPair<T>>(p, p) }`: a
call that needs the member table of `GPair<T>: Val` at its unknown `T`,
which a shared body cannot make, so `pair_sum` is compiled once per
argument whatever the policy. -/
def pairSumSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["Val"] }], params := [("p", .shr, gpair T)], ret := .owned u32 }
def pairSumBody : S :=
  .var "r" u32 (.assign (loc "r") (call "sum" [gpair T] [.shr (loc "p"), .shr (loc "p")])
    (.ret (.copy (loc "r")) []))

/-! A scope entered through a bound (`core.check.enter`): `enter` gives a
logical key, a value of an associated type and a permission that `exit` takes. The
trait and its implementation for `u8`, whose inside is a `u32`:

    trait Scope {
        type Inside;
        type Held;
        fn enter(&self) -> (k: Nat; (Self::Inside, Self::Held));
        fn exit(&self, p: Self::Held);
    }
-/
def pinTy : Ty := .named "Pin" [] [] []
def pinDecl : StructDecl := { name := "Pin", fields := [("_seal", .tuple [])], plain := true, phantom := true }
def enterSig (recv inside held : Ty) : Sg :=
  { params := [("x", .shr, recv)], ret := .owned (.tuple [inside, held]), gives := [("k", .ty (c "Nat"))]
    results := 1 }
def exitSig (recv held : Ty) : Sg :=
  { params := [("x", .shr, recv), ("p", .val, held)], generic := [("k", .ty (c "Nat"))], ret := .owned (.tuple []) }
def scopeTrait : TraitDecl :=
  { name := "Scope", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)), assocs := ["Inside", "Held"]
    members := [("enter", enterSig (.param "Self") (.assoc "Scope" "Inside" [.param "Self"] [] [])
        (.assoc "Scope" "Held" [.param "Self"] [] [])),
      ("exit", exitSig (.param "Self") (.assoc "Scope" "Held" [.param "Self"] [] []))] }
def scopeImpl : Impl :=
  { name := "scope_u8", ty := u8, trait := "Scope", witness := star, assocTys := [("Inside", u32), ("Held", pinTy)]
    members := [("enter", "u8_enter"), ("exit", "u8_exit")] }
def enterBody : S :=
  .var "p" pinTy <| .assign (loc "p") (.struct pinTy [("_seal", .const .unit)] []) <|
  .var "r" (.tuple [u32, pinTy]) <| .assign (loc "r") (.tuple [int 40 32 false, .move (loc "p")]) <|
  .ret (.move (loc "r")) [.term (.nat 0)]

/-- `fn within<T: Scope>(x: &T, n: u32) -> u32 { using x as _ { n } }` -/
def withinSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["Scope"] }], params := [("x", .shr, T), ("n", .val, u32)]
    ret := .owned u32 }
def withinBody : S :=
  .hold "held" false (loc "x") [] <|
  .enter "in" { callee := .member "Scope" [T] "enter", evidence := [.bound T 0 []] } "held" [] ["key"] <| .unpack (loc "in") <|
  .var "out" (.tuple []) <|
  .assign (loc "out") (.call { callee := .member "Scope" [T] "exit", indices := [.var "key"], evidence := [.bound T 0 []] }
    [.shr (loc "held"), .val (.move (.field (loc "in") "1"))] [] [] []) <|
  .var "u" (.tuple []) <| .assign (loc "u") (call "drop" [.assoc "Scope" "Inside" [T] [] [.bound T 0 []]] [.val (.move (.field (loc "in") "0"))]) <|
  .release "held" [] <| .ret (.copy (loc "n")) []

/-- The generic functions every program declares. -/
def generics : List (String × Sg × S) :=
  [("id", idSig, idBody), ("mk", mkSig, mkBody), ("swap", swapSig, swapBody), ("nest", nestSig, nestBody),
   ("sum", sumSig, sumBody), ("get_or", getOrSig, getOrBody), ("big_default", bigDefaultSig, bigDefaultBody),
   ("pair_val", pairValSig, .ret (int 30 32 false) []), ("both", bothSig, bothBody),
   ("second", secondSig, secondBody), ("mixed", dropperSig, mixedBody),
   ("u8_pass", u8PassSig, .ret (.move (loc "y")) []), ("u8_keep", u8KeepSig, u8KeepBody),
   ("pass_dyn", passDynSig, passDynBody), ("pass_u32", passU32Sig, passU32Body),
   ("keep_dyn", keepDynSig, keepDynBody),
   ("by_byte", mixAtSig u8, mixAtBody u8 8), ("by_half", mixAtSig u16, mixAtBody u16 16),
   ("gfirst", gfirstSig, gfirstBody), ("gget_or", ggetOrSig, ggetOrBody), ("gval", gvalSig, gvalBody),
   ("pair_sum", pairSumSig, pairSumBody)]
  ++ droppers

def withGenerics (P : Program) : Program :=
  let (u8Sig, u8Body) := valFn (.int 8 false false) 10
  let (u64Sig, u64Body) := valFn u64 20
  { P with
    structs := P.structs ++ [gpairDecl, guardDecl, outerDecl, holderDecl, vholdDecl]
    enums := P.enums ++ [goptDecl]
    traits := P.traits ++ [valTrait, bigTrait, passTrait, mixTrait]
    impls := P.impls ++ [valImpl (.int 8 false false) "u8_val", valImpl u64 "u64_val", pairValImpl, passImpl,
      mixImpl u8 "u32_mix8", mixImpl u16 "u32_mix16"] ++ bigImpls
    fns := P.fns ++ [("drop", dropSig), ("add", addSig), ("u8_val", u8Sig), ("u64_val", u64Sig),
      ("u32_mix8", mixFn u8), ("u32_mix16", mixFn u16),
      ("u8_big", (valFn (.int 8 false false) 100).1), ("guard_drop", guardDropSig)]
      ++ generics.map (fun (n, s, _) => (n, s))
    bodies := P.bodies ++ [("u8_val", u8Body), ("u64_val", u64Body), ("u8_big", (valFn (.int 8 false false) 100).2),
      ("guard_drop", .ret (.const .unit) []), ("u32_mix8", .ret (int 10 32 false) []),
      ("u32_mix16", .ret (int 20 32 false) [])]
      ++ generics.map (fun (n, _, b) => (n, b)) }

/-- A program whose `main` returns `R` and runs `body`. -/
def program (P : Program) (R : Ty) (body : S) : Program :=
  let P := withGenerics P
  { P with fns := P.fns ++ [("main", { params := [], ret := .owned R })], bodies := P.bodies ++ [("main", body)] }

/-- `let g = Guard { n }; <rest>` -/
def withGuard (g : String) (n : Int) (rest : S) : S :=
  .var g guard (.assign (loc g) (.struct guard [("n", int n 32 false)] []) rest)

/-- `let a = f::<t>(args); let b = ..; a + b`, for two calls. -/
def addCalls (a b : String × List Ty × List (Arg KTm KTy)) : S :=
  .var "a" u32 (.assign (loc "a") (call a.1 a.2.1 a.2.2)
    (.var "b" u32 (.assign (loc "b") (call b.1 b.2.1 b.2.2)
      (.var "r" u32 (.assign (loc "r") (call "add" [] [.val (.copy (loc "a")), .val (.copy (loc "b"))])
        (.ret (.copy (loc "r")) []))))))

/-- `let a = [g0, g1]; let b = [g2, g3]; drop(a); consume::<[Guard; 2]>(b)`:
an array whose elements have cleanup, ended here and in a generic body. -/
def guardArrays : S :=
  let A : Ty := .array guard (.lit 2)
  let arr (a : String) (x y : String) (rest : S) : S :=
    .var a A (.assign (loc a) (.array guard [.move (loc x), .move (loc y)]) rest)
  let rest : S :=
    .var "u" (.tuple []) (.assign (loc "u") (call "drop" [A] [.val (.move (loc "a"))])
      (.var "r" u32 (.assign (loc "r") (call "consume" [A] [.val (.move (loc "b"))])
        (.ret (.copy (loc "r")) []))))
  withGuard "g0" 1 (withGuard "g1" 2 (withGuard "g2" 3 (withGuard "g3" 4
    (arr "a" "g0" "g1" (arr "b" "g2" "g3" rest)))))

/-- `let k = 1u8; pass_dyn::<u8, u32>(&k, 10) + pass_u32::<u8>(&k) +
keep_dyn::<u8, Guard>(&k, Guard { n: 2 })`. -/
def genericMembers : S :=
  let k : Ty := .int 8 false false
  .var "k" k (.assign (loc "k") (.use (int 1 8 false))
    (withGuard "g" 2
      (.var "a" u32 (.assign (loc "a") (call "pass_dyn" [k, u32] [.shr (loc "k"), .val (int 10 32 false)])
        (.var "b" u32 (.assign (loc "b") (call "pass_u32" [k] [.shr (loc "k")])
          (.var "c" u32 (.assign (loc "c") (call "keep_dyn" [k, guard] [.shr (loc "k"), .val (.move (loc "g"))])
            (.var "d" u32 (.assign (loc "d") (call "add" [] [.val (.copy (loc "a")), .val (.copy (loc "b"))])
              (.var "r" u32 (.assign (loc "r") (call "add" [] [.val (.copy (loc "d")), .val (.copy (loc "c"))])
                (.ret (.copy (loc "r")) [])))))))))))))

def cases : List (String × Ty × S) := [
  ("one type's member tables of one trait at two arguments, through bounds", u32,
    .var "x" u32 (.assign (loc "x") (.use (int 3 32 false))
      (addCalls ("by_byte", [u32], [.shr (loc "x")]) ("by_half", [u32], [.shr (loc "x")])))),
  ("generic trait members called through a bound", u32, genericMembers),
  ("a value of a type parameter dropped in a generic body", u32,
    withGuard "g" 1 (addCalls ("consume", [guard], [.val (.move (loc "g"))])
      ("consume", [u32], [.val (int 9 32 false)]))),
  ("a generic struct holding a type that implements Drop, dropped in a generic body", u32,
    withGuard "g" 1 (withGuard "h" 2 (addCalls
      ("pair_drop", [guard], [.val (.move (loc "g")), .val (.move (loc "h"))])
      ("pair_drop", [u64], [.val (int 1 64 false), .val (int 2 64 false)])))),
  ("a generic enum and a tuple holding a type that implements Drop, dropped in a generic body", u32,
    withGuard "g" 1 (withGuard "h" 2 (addCalls ("opt_drop", [guard], [.val (.move (loc "g"))])
      ("tup_drop", [guard], [.val (.move (loc "h"))])))),
  ("a generic struct that implements Drop, dropped in a generic body", u32,
    withGuard "g" 1 (addCalls ("hold_drop", [guard], [.val (.move (loc "g"))])
      ("hold_drop", [u32], [.val (int 7 32 false)]))),
  ("a generic struct whose Drop implementation is bounded, dropped in a generic body", u32,
    addCalls ("vhold_dropper", [.int 8 false false], [.val (int 1 8 false)])
      ("vhold_dropper", [u64], [.val (int 2 64 false)])),
  ("an array of a type that implements Drop, dropped here and in a generic body", u32, guardArrays),
  ("a shared call at type arguments only some of which are dynamic", u32,
    withGuard "g" 1 (addCalls ("mixed", [guard], [.val (.move (loc "g"))]) ("mixed", [u64], [.val (int 3 64 false)]))),
  ("an identity at two instances", i32,
    .var "a" i32 (.assign (loc "a") (call "id" [i32] [.val (int 5 32 true)])
      (.var "b" (.int 8 false false) (.assign (loc "b") (call "id" [.int 8 false false] [.val (int 7 8 false)])
        (.ret (.copy (loc "a")) []))))),
  ("a generic pair taken apart and rebuilt", u64,
    .var "p" (gpair u64) (.assign (loc "p") (call "mk" [u64] [.val (int 1 64 false), .val (int 2 64 false)])
      (.var "q" (gpair u64) (.assign (loc "q") (call "swap" [u64] [.val (.move (loc "p"))])
        (.ret (.copy (.field (loc "q") "a")) []))))),
  ("a generic call at a compound type argument", i64,
    .var "q" (gpair i64) (.assign (loc "q") (call "nest" [i64] [.val (int 3 64 true), .val (int 4 64 true)])
      (.ret (.copy (.field (loc "q") "b")) []))),
  ("a member called through a bound at two instances", u32,
    .var "a" (.int 8 false false) (.assign (loc "a") (.use (int 1 8 false))
      (.var "b" u64 (.assign (loc "b") (.use (int 2 64 false))
        (.var "x" u32 (.assign (loc "x") (call "sum" [.int 8 false false] [.shr (loc "a"), .shr (loc "a")])
          (.var "y" u32 (.assign (loc "y") (call "sum" [u64] [.shr (loc "b"), .shr (loc "b")])
            (.var "r" u32 (.assign (loc "r") (call "add" [] [.val (.copy (loc "x")), .val (.copy (loc "y"))])
              (.ret (.copy (loc "r")) []))))))))))),
  ("a member of a bound and of its supertrait, one implementation using the default", u32,
    .var "a" (.int 8 false false) (.assign (loc "a") (.use (int 1 8 false))
      (.var "b" u64 (.assign (loc "b") (.use (int 2 64 false))
        (.var "x" u32 (.assign (loc "x") (call "both" [.int 8 false false] [.shr (loc "a")])
          (.var "y" u32 (.assign (loc "y") (call "both" [u64] [.shr (loc "b")])
            (.var "r" u32 (.assign (loc "r") (call "add" [] [.val (.copy (loc "x")), .val (.copy (loc "y"))])
              (.ret (.copy (loc "r")) []))))))))))),
  ("a member called through a bound at an instance of a generic implementation", u32,
    .var "p" (gpair u64) (.assign (loc "p") (call "mk" [u64] [.val (int 1 64 false), .val (int 2 64 false)])
      (.var "x" u32 (.assign (loc "x") (call "sum" [gpair u64] [.shr (loc "p"), .shr (loc "p")])
        (.ret (.copy (loc "x")) []))))),
  ("a generic body calling a function bounded at a compound type of its own parameter", u32,
    .var "p" (gpair u64) (.assign (loc "p") (call "mk" [u64] [.val (int 1 64 false), .val (int 2 64 false)])
      (.var "x" u32 (.assign (loc "x") (call "pair_sum" [u64] [.shr (loc "p")])
        (.ret (.copy (loc "x")) []))))),
  ("a struct whose field's type implements Drop, dropped", u32,
    .var "g" guard (.assign (loc "g") (.struct guard [("n", int 3 32 false)] [])
      (.var "o" outer (.assign (loc "o") (.struct outer [("g", .move (loc "g")), ("x", int 5 32 false)] [])
        (.var "r" u32 (.assign (loc "r") (.use (.copy (.field (loc "o") "x")))
          (.var "u" (.tuple []) (.assign (loc "u") (call "drop" [outer] [.val (.move (loc "o"))])
            (.ret (.copy (loc "r")) []))))))))),
  ("an enum whose payload's type implements Drop, dropped", u32,
    .var "g" guard (.assign (loc "g") (.struct guard [("n", int 4 32 false)] [])
      (.var "o" (gopt guard) (.assign (loc "o") (.variant (gopt guard) "Some" [.move (loc "g")] [])
        (.var "u" (.tuple []) (.assign (loc "u") (call "drop" [gopt guard] [.val (.move (loc "o"))])
          (.ret (int 7 32 false) []))))))),
  ("a generic accessor at a concrete type, the place read and released", u64,
    .var "o" (gopt u64) <| .assign (loc "o") (.variant (gopt u64) "Some" [int 9 64 false] []) <|
    .var "d" u64 <| .assign (loc "d") (.use (int 1 64 false)) <|
    .holdCall "h" { callee := .fn "gget_or", types := [u64] } [.shr (loc "o"), .shr (loc "d")] [] [] [] <|
    .var "r" u64 <| .assign (loc "r") (.use (.copy (loc "h"))) <|
    .release "h" [] <| .ret (.copy (loc "r")) []),
  ("a generic body holding a place a generic accessor yields", u32,
    .var "p" (gpair (.int 8 false false)) <|
    .assign (loc "p") (call "mk" [.int 8 false false] [.val (int 1 8 false), .val (int 2 8 false)]) <|
    .var "x" u32 <| .assign (loc "x") (call "gval" [.int 8 false false] [.shr (loc "p")]) <|
    .ret (.copy (loc "x")) []),
  ("a generic enum with a payload", i64,
    .var "o" (gopt i64) (.assign (loc "o") (.variant (gopt i64) "Some" [int 9 64 true] [])
      (.var "r" i64 (.assign (loc "r") (call "get_or" [i64] [.val (.move (loc "o")), .val (int 1 64 true)])
        (.ret (.copy (loc "r")) []))))),
  ("a generic enum with no payload gives the default", i64,
    .var "o" (gopt i64) (.assign (loc "o") (.variant (gopt i64) "None" [] [])
      (.var "r" i64 (.assign (loc "r") (call "get_or" [i64] [.val (.move (loc "o")), .val (int 1 64 true)])
        (.ret (.copy (loc "r")) [])))))]

/-- `fn relay<const N: usize>(o: GOpt<[u32; N]>) -> GOpt<[u32; N]> { o }`: the
length is in the layout of a type that only holds the array. -/
def relaySig : Sg :=
  let t := gopt (.array u32 (.param "N"))
  { typeParams := [{ name := "N", const := true }], params := [("o", .val, t)], ret := .owned t }

/-- `last(relay::<2>(Some([5, 6]))) + last(relay::<3>(Some([7, 8, 9])))`,
`last` the last element of the payload. -/
def lengthsProgram (base : Program) : Program :=
  let last (r : String) (xs : List Int) (rest : S) : S :=
    let n := xs.length
    let A : Ty := .array u32 (.lit n)
    let elems := .array u32 (xs.map (int · 32 false))
    .var (r ++ "a") A <| .assign (loc (r ++ "a")) elems <|
    .var (r ++ "o") (gopt A) <|
    .assign (loc (r ++ "o")) (.variant (gopt A) "Some" [.copy (loc (r ++ "a"))] []) <|
    .var (r ++ "p") (gopt A) <|
    .assign (loc (r ++ "p"))
      (.call { callee := .fn "relay", types := [.const (.lit n)] } [.val (.move (loc (r ++ "o")))] [] [] []) <|
    .var (r ++ "b") A <|
    .assign (loc (r ++ "b")) (call "get_or" [A] [.val (.move (loc (r ++ "p"))), .val (.copy (loc (r ++ "a")))]) <|
    .var r u32 <|
    .assign (loc r) (.use (.copy (.elem (loc (r ++ "b")) (ixc (n - 1)) (embed (numeralLe n n))))) rest
  let P := program base u32 <|
    last "x" [5, 6] <| last "y" [7, 8, 9] <|
    .var "r" u32 <| .assign (loc "r") (call "add" [] [.val (.copy (loc "x")), .val (.copy (loc "y"))]) <|
    .ret (.copy (loc "r")) []
  { P with fns := ("relay", relaySig) :: P.fns, bodies := ("relay", .ret (.move (loc "o")) []) :: P.bodies }

/-! Two places entered for one key through a bound
(`core.check.enter.key`): `enter` borrows the key's permission, an erased
argument, and `exit` needs what the key's end proves.

    trait During {
        type Inside;
        fn enter<k: Nat>(&self, p: &Alive<k>) -> Self::Inside;
        fn exit<k: Nat>(&self) needs(over: @(k === k));
    }
-/
def aliveTy (k : KTm) : Ty := .named "Alive" [] [k] []
def aliveDecl : StructDecl :=
  { name := "Alive", indices := [("i", .ty (c "Nat"))], fields := [("_seal", .tuple [])], plain := true, phantom := true }
def overTy : KTy := .ty (apps (c "Eq" [1]) [c "Nat", .var "k", .var "k"])
def overProof (k : KTm) : KTm := apps (c "Eq.refl" [1]) [c "Nat", k]
def duringEnterSig (recv inside : Ty) : Sg :=
  { params := [("x", .shr, recv), ("p", .shr, aliveTy (.var "k"))], generic := [("k", .ty (c "Nat"))]
    ret := .owned inside }
def duringExitSig (recv : Ty) : Sg :=
  { params := [("x", .shr, recv)], needs := [{ name := "over", ty := overTy }]
    generic := [("k", .ty (c "Nat"))], ret := .owned (.tuple []) }
def duringTrait : TraitDecl :=
  { name := "During", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Inside"]
    members := [("enter", duringEnterSig (.param "Self") (.assoc "During" "Inside" [.param "Self"] [] [])),
      ("exit", duringExitSig (.param "Self"))] }
def duringImpl : Impl :=
  { name := "during_u8", ty := u8, trait := "During", witness := star, assocTys := [("Inside", u32)]
    members := [("enter", "u8_during_enter"), ("exit", "u8_during_exit")] }
def beginSig : Sg :=
  { ret := .owned (aliveTy (.var "k")), gives := [("k", .ty (c "Nat"))], results := 1 }
def beginBody : S :=
  .var "p" (aliveTy (.nat 0)) <| .assign (loc "p") (.struct (aliveTy (.nat 0)) [("_seal", .const .unit)] []) <|
  .ret (.move (loc "p")) [.term (.nat 0)]
def endSig : Sg :=
  { params := [("p", .val, aliveTy (.var "k"))], generic := [("k", .ty (c "Nat"))], ret := .owned (.tuple [])
    gives := [("over", overTy)] }

/-- `fn both_within<T: During>(x: &T, y: &T, n: u32) -> u32 { using (x, y) as _ { n } }` -/
def bothWithinSig : Sg :=
  { typeParams := [{ name := "T", bounds := ["During"] }], params := [("x", .shr, T), ("y", .shr, T), ("n", .val, u32)]
    ret := .owned u32 }
def bothWithinBody : S :=
  let enter (r held : String) (rest : S) : S :=
    .enter r { callee := .member "During" [T] "enter", indices := [.var "k"], evidence := [.bound T 0 []] } held
      [.shr (loc "alive")] [] rest
  let exit (held : String) (rest : S) : S :=
    .var (held ++ "_out") (.tuple []) <| .assign (loc (held ++ "_out"))
      (.call { callee := .member "During" [T] "exit", indices := [.var "k"], evidence := [.bound T 0 []] }
        [.shr (loc held)] [.term (.var "dead")] [] []) rest
  let drop (r : String) (rest : S) : S :=
    .var (r ++ "_drop") (.tuple []) <| .assign (loc (r ++ "_drop"))
      (call "drop" [.assoc "During" "Inside" [T] [] [.bound T 0 []]] [.val (.move (loc r))]) rest
  .var "alive" (aliveTy (.var "k")) <| .assign (loc "alive") (.call { callee := .fn "alive_begin" } [] [] ["k"] []) <|
  .hold "held" false (loc "x") [] <| .hold "held2" false (loc "y") [] <| enter "in" "held" <| enter "in2" "held2" <|
  drop "in2" <| drop "in" <|
  .var "u" (.tuple []) <| .assign (loc "u")
    (.call { callee := .fn "alive_end", indices := [.var "k"] } [.val (.move (loc "alive"))] [] ["dead"] []) <|
  exit "held2" <| exit "held" <| .release "held2" [] <| .release "held" [] <| .ret (.copy (loc "n")) []

/-- A program whose `main` calls `both_within` on a `u8`. -/
def duringProgram (P : Program) : Program :=
  let P := { P with
    structs := P.structs ++ [aliveDecl]
    traits := P.traits ++ [duringTrait]
    impls := P.impls ++ [duringImpl]
    duringTrait? := some "During"
    fns := P.fns ++ [("u8_during_enter", duringEnterSig u8 u32), ("u8_during_exit", duringExitSig u8),
      ("alive_begin", beginSig), ("alive_end", endSig), ("both_within", bothWithinSig)]
    bodies := P.bodies ++ [("u8_during_enter", .ret (int 40 32 false) []), ("u8_during_exit", .ret (.const .unit) []),
      ("alive_begin", beginBody), ("alive_end", .ret (.const .unit) [.term (overProof (.var "k"))]),
      ("both_within", bothWithinBody)] }
  let call_ (n : Int) := ("both_within", [u8], [.shr (loc "x"), .shr (loc "x"), .val (int n 32 false)])
  program P u32 <| .var "x" u8 <| .assign (loc "x") (.use (int 3 8 false)) <|
    addCalls (call_ 2) (call_ 5)

/-- A program whose `main` calls `within` on a `u8`, which it enters through
its bound: in a shared body no implementation is chosen until run time. A
tuple of scopes has the built-in implementation, which enters each
(`core.check.enter.tuple`). -/
def scopeProgram (P : Program) (tuple := false) : Program :=
  let P := { P with
    structs := P.structs ++ [pinDecl]
    traits := P.traits ++ [scopeTrait]
    impls := P.impls ++ [scopeImpl]
    scopeTrait := some "Scope"
    fns := P.fns ++ [("u8_enter", enterSig u8 u32 pinTy), ("u8_exit", exitSig u8 pinTy), ("within", withinSig)]
    bodies := P.bodies ++ [("u8_enter", enterBody), ("u8_exit", .ret (.const .unit) []),
      ("within", withinBody)] }
  let calls (T : Ty) := addCalls ("within", [T], [.shr (loc "x"), .val (int 2 32 false)])
    ("within", [T], [.shr (loc "x"), .val (int 5 32 false)])
  let three := .const (.int 3 8 false false)
  if tuple then
    let pair : Ty := .tuple [u8, u8]
    program P u32 <| .var "x" (.tuple [pair, u8]) <| .var "y" pair <|
      .assign (loc "y") (.tuple [three, three]) <|
      .assign (loc "x") (.tuple [.copy (loc "y"), three]) <| calls (.tuple [pair, u8])
  else
    program P u32 <| .var "x" u8 <| .assign (loc "x") (.use (int 3 8 false)) <| calls u8

/-- A program whose `main` calls `within_lent` on a tuple of scopes that list
what they borrow (`ops.using.needs`), here a number each:

    trait Scope { type Inside; type Held; type Lent;
        fn enter<k: Nat>(&self, by: &mut Self::Lent) -> (Self::Inside, Self::Held);
        fn exit<k: Nat>(&self, p: Self::Held, by: &mut Self::Lent); }

For `u8`, `enter` adds 10 to the number and `exit` doubles it. A tuple's
members lend each component its own part, so 1, 2 and 3 become 22, 24 and
26, whose sum `main` returns. -/
def lentScopeProgram (P : Program) : Program :=
  let assoc (N : String) (self : Ty) (ev : List Ev) : Ty := .assoc "Scope" N [self] [] ev
  let self : Ty := .param "Self"
  let lend (t : Ty) (sig : Sg) : Sg := { sig with params := sig.params ++ [("by", .mut, t)] }
  let trait_ : TraitDecl :=
    { name := "Scope", interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)))
      assocs := ["Inside", "Held", "Lent"]
      members := [("enter", lend (assoc "Lent" self []) (enterSig self (assoc "Inside" self []) (assoc "Held" self []))),
        ("exit", lend (assoc "Lent" self []) (exitSig self (assoc "Held" self [])))] }
  let becomes (r : RVal KTm KTy) (rest : S) : S :=
    .var "n" u32 <| .assign (loc "n") r <| .clear (loc "by") <| .assign (loc "by") (.use (.copy (loc "n"))) rest
  let bound : List Ev := [.bound T 0 []]
  let member (m : String) : Target KTm KTy := { callee := .member "Scope" [T] m, evidence := bound }
  let body : S :=
    .hold "held" false (loc "x") [] <|
    .enter "in" (member "enter") "held" [.mut (loc "by")] ["key"] <| .unpack (loc "in") <|
    .var "u" (.tuple []) <| .assign (loc "u") (call "drop" [assoc "Inside" T bound] [.val (.move (.field (loc "in") "0"))]) <|
    .var "out" (.tuple []) <|
    .assign (loc "out") (.call { member "exit" with indices := [.var "key"] }
      [.shr (loc "held"), .val (.move (.field (loc "in") "1")), .mut (loc "by")] [] [] []) <|
    .release "held" [] <| .ret (.const .unit) []
  let sig : Sg :=
    { typeParams := [{ name := "T", bounds := ["Scope"] }]
      params := [("x", .shr, T), ("by", .mut, assoc "Lent" T bound)], ret := .owned (.tuple []) }
  let P := { P with
    structs := P.structs ++ [pinDecl]
    traits := P.traits ++ [trait_]
    impls := P.impls ++ [{ scopeImpl with assocTys := scopeImpl.assocTys ++ [("Lent", u32)] }]
    scopeTrait := some "Scope"
    fns := P.fns ++ [("u8_enter", lend u32 (enterSig u8 u32 pinTy)), ("u8_exit", lend u32 (exitSig u8 pinTy)),
      ("within_lent", sig)]
    bodies := P.bodies ++ [
      ("u8_enter", becomes (call "add" [] [.val (.copy (loc "by")), .val (int 10 32 false)]) enterBody),
      ("u8_exit", becomes (call "add" [] [.val (.copy (loc "by")), .val (.copy (loc "by"))]) (.ret (.const .unit) [])),
      ("within_lent", body)] }
  let three := .const (.int 3 8 false false)
  let n (k : Int) : Operand KTm KTy := .const (.int k 32 false false)
  let sum (out : String) (a b : Operand KTm KTy) (rest : S) : S :=
    .var out u32 <| .assign (loc out) (call "add" [] [.val a, .val b]) rest
  let part (i j : Nat) : Operand KTm KTy := .copy (.field (.field (loc "n") (toString i)) (toString j))
  let scopes : Ty := .tuple [.tuple [u8, u8], u8]
  program P u32 <|
    .var "y" (.tuple [u8, u8]) <| .assign (loc "y") (.tuple [three, three]) <|
    .var "x" scopes <| .assign (loc "x") (.tuple [.copy (loc "y"), three]) <|
    .var "m" (.tuple [u32, u32]) <| .assign (loc "m") (.tuple [n 1, n 2]) <|
    .var "n" (.tuple [.tuple [u32, u32], u32]) <| .assign (loc "n") (.tuple [.copy (loc "m"), n 3]) <|
    .var "u" (.tuple []) <|
    .assign (loc "u") (.call { callee := .fn "within_lent", types := [scopes], evidence := [scopeEv scopes] }
      [.shr (loc "x"), .mut (loc "n")] [] [] []) <|
    sum "a" (part 0 0) (part 0 1) <| sum "b" (.copy (loc "a")) (.copy (.field (loc "n") "1")) <|
    .ret (.copy (loc "b")) []

/-! Nested tuples lent by `&mut` (`values.place.tuple`): the parts may lie
apart at every depth, and each function writes them where they are. -/
def inner : Ty := .tuple [u32, u64]
def nest : Ty := .tuple [u32, inner]

/-- `trait Bump { fn bump(x: &mut Self) -> u32; }`, implemented for `nest`. -/
def bumpTrait : TraitDecl :=
  { name := "Bump", interface := .lam (.sort 1) boolTy
    members := [("bump", { params := [("x", .mut, .param "Self")], ret := .owned u32 })] }
def bumpImpl : Impl :=
  { name := "bump_nest", ty := nest, trait := "Bump", witness := star, members := [("bump", "nest_bump")] }

/-- `let r = f::<types>(args); r`, the body of a function that passes on. -/
def passOn (r : RVal KTm KTy) : S := .var "r" u32 <| .assign (loc "r") r <| .ret (.copy (loc "r")) []

/-- `p = r`, the old value of `p` ended first. -/
def store (p : Place KTm KTy) (r : RVal KTm KTy) (rest : S) : S := .clear p <| .assign p r rest

def nestedPlaces : List (String × Sg × S) :=
  let x := loc "x"
  let x1 := Place.field x "1"
  let whole (n m : Int) (k : Int) (rest : S) : S :=
    .var "i" inner <| .assign (loc "i") (.tuple [int m 32 false, int k 64 false]) <|
    .var "v" nest <| .assign (loc "v") (.tuple [int n 32 false, .copy (loc "i")]) rest
  let onNest : Sg := { params := [("x", .mut, nest)], ret := .owned u32 }
  [ -- each part on its own
    ("set_parts", onNest, .unpack x <| .unpack x1 <| store (.field x "0") (.use (int 1 32 false)) <|
      store (.field x1 "0") (.use (int 2 32 false)) <|
      store (.field x1 "1") (.use (int 3 64 false)) <|
      .pack x1 [] <| .pack x [] <| .ret (.copy (.field x1 "0")) []),
    -- the whole, and an inner tuple, at once
    ("set_whole", onNest, whole 40 50 60 <| store x (.use (.copy (loc "v"))) <| .ret (.copy (.field x "0")) []),
    ("set_inner", { params := [("x", .mut, inner)], ret := .owned u32 },
      store x (.tuple [int 7 32 false, int 8 64 false]) <| .ret (.copy (.field x "0")) []),
    -- read by value, and exchanged
    ("swap_out", onNest, whole 100 200 300 <| .var "old" nest <|
      .assign (loc "old") (.replace x (.copy (loc "v"))) <| .var "seen" nest <| .assign (loc "seen") (.use (.copy x)) <|
      passOn (call "add" [] [.val (.copy (.field (.field (loc "old") "1") "0")), .val (.copy (.field (loc "seen") "0"))])),
    -- passed on, whole, in part, and as parts of the parameter again
    ("pass_whole", onNest, passOn (call "set_whole" [] [.mut x])),
    ("pass_inner", onNest, passOn (call "set_inner" [] [.mut x1])),
    ("pass_parts", onNest, passOn (call "set_parts" [] [.muts [.field x "0", x1]])),
    ("pass_leaves", onNest,
      passOn (call "set_parts" [] [.muts [.field x "0", .field x1 "0", .field x1 "1"] (joins [0, 0, 0, 2, 2])])),
    -- a part of generic type, of which a caller writes back what changed
    ("set_second", { typeParams := [{ name := "T" }], params := [("x", .mut, .tuple [u32, T]), ("v", .val, T)], ret := .owned T },
      .var "old" T <| .assign (loc "old") (.replace x1 (.move (loc "v"))) <| .ret (.move (loc "old")) []),
    ("second_of", onNest, whole 0 70 80 <| .var "old" inner <|
      .assign (loc "old") (call "set_second" [inner] [.mut x, .val (.copy (.field (loc "v") "1"))]) <|
      .ret (.copy (.field (loc "old") "0")) []),
    -- through a bound
    ("nest_bump", onNest, passOn (call "set_parts" [] [.mut x])),
    ("bump_it", { typeParams := [{ name := "T", bounds := ["Bump"] }], params := [("x", .mut, T)], ret := .owned u32 },
      passOn (.call { callee := .member "Bump" [T] "bump", evidence := [.bound T 0 []] } [.mut x] [] [] [])),
    ("bump_of", onNest,
      passOn (.call { callee := .fn "bump_it", types := [nest], evidence := [.impl "bump_nest" [] [] []] } [.mut x] [] [] [])) ]

/-- `main` lends `f` a variable and a tuple, as one place, and returns the
sum of what `f` returned and what the two variables then hold. -/
def nestedPlacesProgram (P : Program) (f : String) : Program :=
  let P := { P with
    traits := P.traits ++ [bumpTrait]
    impls := P.impls ++ [bumpImpl]
    fns := P.fns ++ nestedPlaces.map (fun (n, s, _) => (n, s))
    bodies := P.bodies ++ nestedPlaces.map (fun (n, _, b) => (n, b)) }
  let b := loc "b"
  program P u32 <| .var "a" u32 <| .assign (loc "a") (.use (int 10 32 false)) <|
    .var "b" inner <| .assign b (.tuple [int 20 32 false, int 30 64 false]) <|
    .var "r" u32 <| .assign (loc "r") (call f [] [.muts [loc "a", b]]) <|
    .var "s" u32 <| .assign (loc "s") (call "add" [] [.val (.copy (loc "a")), .val (.copy (.field b "0"))]) <|
    .var "t" u32 <| .assign (loc "t") (call "add" [] [.val (.copy (loc "r")), .val (.copy (loc "s"))]) <|
    .ret (.copy (loc "t")) []

def nestedPlacesCases : List (String × String) :=
  [ ("written part by part", "set_parts"), ("written at once", "set_whole"), ("read and exchanged", "swap_out"),
    ("passed on", "pass_whole"), ("its inner tuple passed on", "pass_inner"), ("passed on as places", "pass_parts"),
    ("passed on as nested places", "pass_leaves"),
    ("with a part of generic type", "second_of"), ("passed through a bound", "bump_of") ]

/-! ### Types with no value at run time

`North` and `South` have none, and still choose the function a generic one
runs, alone and as the type argument of a struct that does have one. The end
of the struct runs its choice too. -/

def north : Ty := .named "North" [] [] []
def south : Ty := .named "South" [] [] []
def saysNorth : Ev := .impl "says_north" [] [] []
def saysSouth : Ev := .impl "says_south" [] [] []
def says (t : Ty) : Ev := if t == north then saysNorth else if t == south then saysSouth else .bound t 0 []
/-- `Held<t>`, a struct whose parameter must say. -/
def heldBy (t : Ty) : Ty := .named "Held" [t] [] [says t]
def saysHeld (t : Ty) : Ev := .impl "says_held" [t] [] [says t]

def sayBound : List TyParam := [{ name := "T", bounds := ["Say"] }]
def saySig : Sg := { params := [], ret := .owned u32 }
def askSig : Sg := { saySig with typeParams := sayBound }
/-- `T::say()` -/
def sayT : S := passOn (.call { callee := .member "Say" [T] "say", evidence := [.bound T 0 []] } [] [] [] [])
/-- `fn wrap<T: Say>(n: u32) -> u32 { let h = Held::<T> { n }; ask::<Held<T>>() + h.n }` -/
def wrapBody : S :=
  .var "h" (heldBy T) <| .assign (loc "h") (.struct (heldBy T) [("n", .copy (loc "n"))] []) <|
  .var "s" u32 <| .assign (loc "s") (.call { callee := .fn "ask", types := [heldBy T], evidence := [saysHeld T] } [] [] [] []) <|
  .var "r" u32 <| .assign (loc "r") (call "add" [] [.val (.copy (loc "s")), .val (.copy (.field (loc "h") "n"))]) <|
  .var "u" (.tuple []) <| .assign (loc "u") (call "drop" [heldBy T] [.val (.move (loc "h"))]) <|
  .ret (.copy (loc "r")) []

/-- `ask::<North>() + ask::<South>() + wrap::<North>(3) + wrap::<South>(4)` -/
def chosenProgram (P : Program) : Program :=
  let none (n : String) : StructDecl := { name := n, fields := [("_seal", .tuple [])], plain := true, phantom := true }
  let P := { P with
    structs := P.structs ++ [none "North", none "South", { name := "Held", typeParams := sayBound, fields := [("n", u32)], drop := some "held_drop" }]
    traits := P.traits ++ [{ name := "Say", interface := .lam (.sort 1) boolTy, members := [("say", saySig)] }]
    impls := P.impls ++ [
      { name := "says_north", ty := north, trait := "Say", witness := star, members := [("say", "north_say")] },
      { name := "says_south", ty := south, trait := "Say", witness := star, members := [("say", "south_say")] },
      { name := "says_held", typeParams := sayBound, ty := heldBy T, trait := "Say", witness := star, members := [("say", "held_say")] }]
    fns := P.fns ++ [("held_drop", { typeParams := sayBound, params := [("self", .mut, heldBy T)], ret := .owned (.tuple []), dropDef := true }),
      ("north_say", saySig), ("south_say", saySig), ("held_say", askSig), ("ask", askSig),
      ("wrap", { askSig with params := [("n", .val, u32)] })]
    bodies := P.bodies ++ [("held_drop", .var "s" u32 <| .assign (loc "s")
        (.call { callee := .fn "ask", types := [T], evidence := [.bound T 0 []] } [] [] [] []) <| .ret (.const .unit) []),
      ("north_say", .ret (int 1 32 false) []), ("south_say", .ret (int 20 32 false) []),
      ("held_say", sayT), ("ask", sayT), ("wrap", wrapBody)] }
  let ask (t : Ty) : RVal KTm KTy := .call { callee := .fn "ask", types := [t], evidence := [says t] } [] [] [] []
  let wrap (t : Ty) (n : Int) : RVal KTm KTy :=
    .call { callee := .fn "wrap", types := [t], evidence := [says t] } [.val (int n 32 false)] [] [] []
  let set (x : String) (r : RVal KTm KTy) (rest : S) : S := .var x u32 (.assign (loc x) r rest)
  let sum (a b : String) : RVal KTm KTy := call "add" [] [.val (.copy (loc a)), .val (.copy (loc b))]
  program P u32 <| set "a" (ask north) <| set "b" (ask south) <| set "c" (wrap north 3) <| set "d" (wrap south 4) <|
    set "e" (sum "a" "b") <| set "f" (sum "c" "d") <| set "g" (sum "e" "f") <| .ret (.copy (loc "g")) []

/-- Types that look the same at run time choose what runs: pointers to `North`,
to `South` and to `()` are one address, and a trait value does not keep all that
its bounds say. Each has an implementation of its own, for a digit of 54321:

    fn ask<T: Say>() -> u32 { T::say() } -/
def alikeProgram (P : Program) : Program :=
  let none (n : String) : StructDecl := { name := n, fields := [("_seal", .tuple [])], plain := true, phantom := true }
  let pack (maybeLinear : Bool) : Ty := .ptr (.any [([("Say", [], [])], maybeLinear)] [] (.ptr (.param (anyBinder 0 0))))
  let types : List (String × Ty × Int) := [("north", .ptr north, 1), ("south", .ptr south, 20), ("unit", .ptr (.tuple []), 300),
    ("pack", pack false, 4000), ("linear_pack", pack true, 50000)]
  let P := { P with
    structs := P.structs ++ [none "North", none "South"]
    traits := P.traits ++ [{ name := "Say", interface := .lam (.sort 1) boolTy, members := [("say", saySig)] }]
    impls := P.impls ++ types.map fun (n, t, _) =>
      { name := "says_" ++ n, ty := t, trait := "Say", witness := star, members := [("say", n ++ "_say")] }
    fns := P.fns ++ ("ask", askSig) :: types.map fun (n, _) => (n ++ "_say", saySig)
    bodies := P.bodies ++ ("ask", sayT) :: types.map fun (n, _, k) => (n ++ "_say", .ret (int k 32 false) []) }
  let set (x : String) (r : RVal KTm KTy) (rest : S) : S := .var x u32 (.assign (loc x) r rest)
  let sums := types.map fun (n, t, _) (sum : Operand KTm KTy) (rest : Operand KTm KTy → S) =>
    set n (.call { callee := .fn "ask", types := [t], evidence := [.impl ("says_" ++ n) [] [] []] } [] [] [] []) <|
    set ("to_" ++ n) (call "add" [] [.val sum, .val (.copy (loc n))]) <| rest (.copy (loc ("to_" ++ n)))
  program P u32 <| sums.foldr (fun add rest sum => add sum rest) (.ret · []) (int 0 32 false)

/-- Functions called through their addresses, of the C ABI or of Proverb's. One
takes a tuple whose parts lie apart at a call, and a generic function calls a
pointer whose type names its type parameter:

    fn keep(ctx: &mut (u32, u32), n: &u32) -> u32 { ctx.1 = *n; ctx.0 }
    fn same(ctx: &mut T, n: &u32) -> u32 { *n }      // `T` is u64, then ()
    fn through<T>(ctx: &mut T, n: &u32, f: fn(&mut T, &u32) -> u32) -> u32 { f(ctx, n) }

In the C form each is an `extern fn`, and the tuple is taken by one address. -/
def pointerCallProgram (base : Program) (cAbi : Bool) : Program :=
  let pair : Ty := .tuple [u32, u32]
  let params (t : Ty) : List (String × Mode × Ty) := [("ctx", .mut, t), ("n", .shr, u32)]
  let f (t : Ty) : Ty := if cAbi then .externFn [.mut, .shr] [t, u32] u32 else .fnPtr [.mut, .shr] [t, u32] u32
  let address (g : String) (t : Ty) (rest : S) : S :=
    .var g (f t) <| .assign (loc g) (.use (.fnAddr g [] [])) rest
  let into (x : String) (v : RVal KTm KTy) (rest : S) : S := .var x u32 <| .assign (loc x) v rest
  let through (r g : String) (t : Ty) (ctx : String) : S → S :=
    into r (call "through" [t] [.mut (loc ctx), .shr (loc "n"), .val (.copy (loc g))])
  let sum (r a b : String) : S → S :=
    into r (call "add" [] [.val (.copy (loc a)), .val (.copy (loc b))])
  let P := program base u32 <|
    into "n" (.use (int 7 32 false)) <|
    .var "whole" pair <| .assign (loc "whole") (.tuple [int 100 32 false, int 0 32 false]) <|
    into "x" (.use (int 1000 32 false)) <| into "y" (.use (int 0 32 false)) <|
    .var "wide" u64 <| .assign (loc "wide") (.use (int 5 64 false)) <|
    .var "none" (.tuple []) <| .assign (loc "none") (.use (.const .unit)) <|
    address "keep" pair <| address "same" u64 <| address "same_unit" (.tuple []) <|
    -- 100, and then 1000, which leaves 7 in `y`
    into "a" (.callPtr (.copy (loc "keep")) [.mut (loc "whole"), .shr (loc "n")]) <|
    into "b" (.callPtr (.copy (loc "keep")) [.muts [loc "x", loc "y"], .shr (loc "n")]) <|
    through "c" "keep" pair "whole" <| through "d" "same" u64 "wide" <|
    through "e" "same_unit" (.tuple []) "none" <|
    sum "s1" "a" "b" <| sum "s2" "s1" "c" <| sum "s3" "s2" "d" <| sum "s4" "s3" "e" <|
    into "left" (.use (.copy (.field (loc "whole") "1"))) <|
    sum "s5" "s4" "left" <| sum "s6" "s5" "y" <| .ret (.copy (loc "s6")) []
  let c (t : Ty) : Sg := { params := params t, ret := .owned u32, cAbi }
  { P with
    fns := [("keep", c pair), ("same", c u64), ("same_unit", c (.tuple [])),
      ("through", { typeParams := [{ name := "T" }], params := params T ++ [("f", .val, f T)], ret := .owned u32 })]
      ++ P.fns
    bodies := [("keep", .unpack (loc "ctx") <| .clear (.field (loc "ctx") "1") <|
        .assign (.field (loc "ctx") "1") (.use (.copy (loc "n"))) <| .pack (loc "ctx") [] <|
        .ret (.copy (.field (loc "ctx") "0")) []),
      ("same", .ret (.copy (loc "n")) []), ("same_unit", .ret (.copy (loc "n")) []),
      ("through", into "r" (.callPtr (.copy (loc "f")) [.mut (loc "ctx"), .shr (loc "n")]) <|
        .ret (.copy (loc "r")) [])] ++ P.bodies }

/-! ### `Merged` places (`core.check.merged`)

At run time a `Merged` is the pair of its sides, which may be one place. -/

def mergedDecl : StructDecl :=
  { name := "Merged", merged := true
    typeParams := [{ name := "A", maybeLinear := true }, { name := "B", maybeLinear := true }]
    fields := [(leftSide, .param "A"), (rightSide, .param "B")] }

def mergedInner : Ty := .named "Merged" [inner, u32] [] []

def mergedFns : List (String × Sg × S) :=
  let onMerged : Sg := { params := [("m", .mut, mergedInner)], ret := .owned u32 }
  let m := loc "m"
  let l := Place.field (.field m leftSide) "0"
  let r := Place.field m rightSide
  let put (x : String) (p : Place KTm KTy) (o : Operand KTm KTy) (rest : S) : S :=
    .var x u32 <| .assign (loc x) (.replace p o) rest
  [ -- the right side is written, then the left, and the right is read again
    ("write_sides", onMerged, put "old" r (int 7 32 false) <|
      .var "s" u32 <| .assign (loc "s") (call "add" [] [.val (.copy l), .val (int 1 32 false)]) <|
      put "was" l (.copy (loc "s")) <| .ret (.copy r) []),
    ("pass_merged", onMerged, passOn (call "write_sides" [] [.mut m])),
    ("pass_sides", onMerged,
      passOn (call "write_sides" [] [.muts [.field m leftSide, r] [.place, .place, .merged]])),
    ("read_sides", { onMerged with params := [("m", .shr, mergedInner)] },
      passOn (call "add" [] [.val (.copy l), .val (.copy r)])),
    ("lend_shared", onMerged, .var "w" u32 <| .assign (loc "w") (call "write_sides" [] [.mut m]) <|
      passOn (call "read_sides" [] [.shr m])) ]

/-- `main` lends `f` a tuple and `right`, one place for the tuple's first
part when `right` is that part, and returns the sum of the result and of what
the places then hold. -/
def mergedProgram (P : Program) (f : String) (right : Place KTm KTy) : Program :=
  let P := { P with
    structs := P.structs ++ [mergedDecl]
    fns := P.fns ++ mergedFns.map (fun (n, s, _) => (n, s))
    bodies := P.bodies ++ mergedFns.map (fun (n, _, b) => (n, b)) }
  let b := loc "b"
  program P u32 <| .var "a" u32 <| .assign (loc "a") (.use (int 10 32 false)) <|
    .var "b" inner <| .assign b (.tuple [int 20 32 false, int 30 64 false]) <|
    .var "r" u32 <| .assign (loc "r") (call f [] [.muts [b, right] [.place, .place, .merged]]) <|
    .var "s" u32 <| .assign (loc "s") (call "add" [] [.val (.copy (loc "a")), .val (.copy (.field b "0"))]) <|
    .var "t" u32 <| .assign (loc "t") (call "add" [] [.val (.copy (loc "r")), .val (.copy (loc "s"))]) <|
    .ret (.copy (loc "t")) []

def mergedRuns (base : Program) : List (String × Program) :=
  ["write_sides", "pass_merged", "pass_sides", "lend_shared"].flatMap fun f =>
    [(s!"merged places, {f}, one place for both sides", mergedProgram base f (.field (loc "b") "0")),
      (s!"merged places, {f}, a place for each side", mergedProgram base f (loc "a"))]

/-! ### The contract of `Drop` (`core.check.drop-def`)

A drop is a call that takes the value and borrows what its `drop` needs:
```
struct Entry { n: u32 }
impl Drop for Entry {
  type Needs = (); type NeedsMut = u32; type Gives = u32;
  fn drop(&mut self, r: &(), w: &mut u32) -> u32 { let old = *w; *w = old + self.n; old }
}
struct Plain { n: u32 }                    // meets `Drop` as every `Discard` type does
fn finish<T: ?Discard + Drop>(x: T, r: &T::Needs, w: &mut T::NeedsMut) -> T::Gives { x.drop(r, w) }
```
-/

/-- `main` ends one `Entry` in a generic body and one by its own `drop`, and
a `Plain` and an `Ender`, whose drop asks for nothing, in the generic one
(`Ender`, not a second `Guard`, so that no name is declared twice):
`1`, `6` and at last `11` are in the total. -/
def dropContractProgram (P : Program) : Program :=
  let named (n : String) : Ty := .named n [] [] []
  let unitT : Ty := .tuple []
  let entry := named "Entry"
  let ender := named "Ender"
  let out (N : String) (t : Ty) : Ty := .assoc "Drop" N [t] [] []
  let sig (ps : List TyParam) (m : Mode) (self r w g : Ty) : Sg :=
    { typeParams := ps, params := [("self", m, self), ("r", .shr, r), ("w", .mut, w)], ret := .owned g
      dropDef := m == .mut }
  let self : Ty := .param "Self"
  let impl (name : String) (ty w g : Ty) (f : String) : Impl :=
    { name, ty, trait := "Drop", witness := star, members := [("drop", f)]
      assocTys := [("Needs", unitT), ("NeedsMut", w), ("Gives", g)] }
  let set (x : String) (t : Ty) (r : RVal KTm KTy) (rest : S) : S := .var x t (.assign (loc x) r rest)
  let n : Place KTm KTy := .field (loc "self") "n"
  let dropTrait : TraitDecl :=
    { name := "Drop", assocs := ["Needs", "NeedsMut", "Gives"]
      interface := .lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) (.lam (.sort 1) boolTy)))
      members := [("drop", sig [] .mut self (out "Needs" self) (out "NeedsMut" self) (out "Gives" self))] }
  let P := { P with
    structs := P.structs ++
      [{ name := "Ender", fields := [("n", u32)], drop := some "guard_ends" },
        { name := "Entry", fields := [("n", u32)], drop := some "entry_drop" },
        { name := "Plain", fields := [("n", u32)] }]
    traits := P.traits ++ [dropTrait]
    impls := P.impls ++ [impl "drop_entry" entry u32 u32 "entry_drop", impl "drop_guard" ender unitT unitT "guard_ends"]
    fns := P.fns ++ [("entry_drop", sig [] .mut entry unitT u32 u32), ("guard_ends", sig [] .mut ender unitT unitT unitT),
      ("finish", sig [{ name := "T", maybeLinear := true, bounds := ["Drop"] }] .val T (out "Needs" T) (out "NeedsMut" T)
        (out "Gives" T))]
    bodies := P.bodies ++ [
      ("entry_drop", set "s" u32 (call "add" [] [.val (.copy (loc "w")), .val (.copy n)]) <|
        set "old" u32 (.replace (loc "w") (.copy (loc "s"))) <| .ret (.copy (loc "old")) []),
      ("guard_ends", .ret (.const .unit) []),
      ("finish", set "g" (out "Gives" T)
        (.call { callee := .member "Drop" [T] "drop", evidence := [.bound T 0 []] }
          [.val (.move (loc "self")), .shr (loc "r"), .mut (loc "w")] [] [] []) <| .ret (.move (loc "g")) [])] }
  let new (x : String) (t : Ty) (k : Int) : S → S := set x t (.struct t [("n", int k 32 false)] [])
  let ends (x : String) (t : Ty) (ev : Ev) (w : String) : RVal KTm KTy :=
    .call { callee := .fn "finish", types := [t], evidence := [ev] }
      [.val (.move (loc x)), .shr (loc "unit"), .mut (loc w)] [] [] []
  let sum (a b : String) : RVal KTm KTy := call "add" [] [.val (.copy (loc a)), .val (.copy (loc b))]
  program P u32 <| set "total" u32 (.use (int 1 32 false)) <| set "unit" unitT (.use (.const .unit)) <|
    set "none" unitT (.use (.const .unit)) <| new "a" entry 5 <| new "b" entry 5 <| new "c" (named "Plain") 7 <| new "d" ender 8 <|
    set "x" u32 (ends "a" entry (.impl "drop_entry" [] [] []) "total") <|
    set "y" u32 (call "entry_drop" [] [.val (.move (loc "b")), .shr (loc "unit"), .mut (loc "total")]) <|
    set "u" unitT (ends "c" (named "Plain") (.impl discardImplName [named "Plain"] [] []) "none") <|
    set "v" unitT (ends "d" ender (.impl "drop_guard" [] [] []) "none") <|
    set "s" u32 (sum "x" "y") <| set "t" u32 (sum "s" "total") <| .ret (.copy (loc "t")) []

def programs (base : Program) : List (String × Program) :=
  (cases.map fun (name, R, body) => (s!"generic runs, {name}", program base R body))
    ++ [("generic runs, a function called at two lengths of an array inside an enum", lengthsProgram base),
      ("generic runs, calls through the addresses of functions of the C ABI", pointerCallProgram base true),
      ("generic runs, calls through the addresses of functions", pointerCallProgram base false),
      ("generic runs, a scope entered through a bound", scopeProgram base),
      ("generic runs, a tuple of scopes entered through a bound", scopeProgram base true),
      ("generic runs, a tuple of scopes that borrow a number each", lentScopeProgram base),
      ("generic runs, two scopes entered for one key through a bound", duringProgram base),
      ("generic runs, types with no value at run time choose what runs", chosenProgram base),
      ("generic runs, types that look the same at run time choose what runs", alikeProgram base),
      ("generic runs, values end by drops that borrow and give", dropContractProgram base)]
    ++ (nestedPlacesCases.map fun (name, f) =>
      (s!"generic runs, a nested tuple of places lent by &mut, {name}", nestedPlacesProgram base f))
    ++ mergedRuns base

end Proverb.CoreSpec.Kernel.GenericRunLitmus
