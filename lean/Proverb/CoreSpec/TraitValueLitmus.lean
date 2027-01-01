import Proverb.CoreSpec.GenericRunLitmus
import Proverb.CoreSpec.Run

/-!
# Trait values in the core (chapter 25)

Programs that build trait values and open them (`core.any.*`), each with
the rule that rejects it or `"ok"`, and for an accepted one the value its
`main` returns when run (`core.any.dyn`). The hidden types are chosen at
run time by the witness each construction stores, so one `open` runs the
member of whichever implementation the value was built with.

`TraitValueTests.lean` checks each by the executable checker and runs the
accepted ones. They are exported to `litmus-chapter13/` with the other
chapter 13 programs, where the compiler's checker is compared on them.
-/
namespace Proverb.CoreSpec.Kernel.TraitValueLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open Proverb.CoreSpec.Kernel.KernelLitmus (S loc)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (u8 u32 u64 int call withGenerics guard)

abbrev Sg := FnSig KTm KTy

/-- `trait Named { fn id() -> u32; }`: a member with no receiver, so only
the type witness says which implementation runs. -/
def namedTrait : TraitDecl :=
  { name := "Named", interface := .lam (.sort 1) boolTy
    members := [("id", { params := [], ret := .owned u32 })] }

/-- `trait Other { fn other() -> u32; }`, declared after `Named`. -/
def otherTrait : TraitDecl :=
  { name := "Other", interface := .lam (.sort 1) boolTy
    members := [("other", { params := [], ret := .owned u32 })] }

def constFn (n : Int) : Sg × S := ({ params := [], ret := .owned u32 }, .ret (int n 32 false) [])

/-- `impl Named for u8 { fn id() -> u32 { 10 } }`, `impl Named for u64
{ .. 20 }`, `impl Other for u8 { .. 30 }`. -/
def impls : List Impl :=
  [{ name := "named_u8", ty := u8, trait := "Named", witness := KernelLitmus.star, members := [("id", "u8_id")] },
   { name := "named_u64", ty := u64, trait := "Named", witness := KernelLitmus.star, members := [("id", "u64_id")] },
   { name := "other_u8", ty := u8, trait := "Other", witness := KernelLitmus.star, members := [("other", "u8_other")] }]

/-- The evidence for `t: Named` (`core.check.evidence`): the first bound at
a type parameter, opened ones included, else the implementation for `u8`
or for `u64`. -/
def namedEv : Ty → Ev
  | .param a => .bound (.param a) 0 []
  | .int 8 false false => .impl "named_u8" [] [] []
  | _ => .impl "named_u64" [] [] []

/-- `f::<t>()` for a function bounded `T: Named`, with its evidence. -/
def callNamed (f : String) (t : Ty) : RVal KTm KTy :=
  .call { callee := .fn f, types := [t], evidence := [namedEv t] } [] [] [] []

/-- `#[derive(Phantom)] struct Token { _seal: () }`, declared `!Discard`,
and the plain Phantom `Coin`: values with no run-time representation, as
permissions are under RFC 0080. -/
def tokenDecl : StructDecl :=
  { name := "Token", fields := [("_seal", .tuple [])], linear := true, phantom := true }
def coinDecl : StructDecl :=
  { name := "Coin", fields := [("_seal", .tuple [])], plain := true, phantom := true }
def token : Ty := .named "Token" [] [] []
def coin : Ty := .named "Coin" [] [] []

def withTraitValues (P : Program) : Program :=
  let P := withGenerics P
  { P with
    structs := P.structs ++ [tokenDecl, coinDecl]
    traits := P.traits ++ [namedTrait, otherTrait]
    impls := P.impls ++ impls
    fns := P.fns ++ [("u8_id", (constFn 10).1), ("u64_id", (constFn 20).1), ("u8_other", (constFn 30).1)]
    bodies := P.bodies ++ [("u8_id", (constFn 10).2), ("u64_id", (constFn 20).2), ("u8_other", (constFn 30).2)] }

/-- The type binder `i` of the innermost trait value type. -/
def B (i : Nat) : Ty := .param (anyBinder 0 i)

/-- `Any<|S: <bounds>| <body>>` with one type binder. -/
def any1 (bounds : List String) (body : Ty) : Ty := .any [(bounds.map (·, [], []), false)] [] body

/-- `Any<|S: Named| u32>` -/
def named : Ty := any1 ["Named"] u32

/-- The evidence elaboration writes for a witness `C` of a bound on `I`:
the bound at an opened name, else the implementation for `C`. -/
def witnessEv (I : String) (C : Ty) : Ev :=
  match I, C with
  | "Named", C => namedEv C
  | _, .param a => .bound (.param a) 0 []
  | _, _ => .impl "other_u8" [] [] []

/-- The evidence for the one witness `C` of a trait value type with one
binder: one piece for each bound of the binder. -/
def anyEv (T : Ty) (C : Ty) : List Ev :=
  match T with
  | .any [(bs, _)] _ _ => bs.map fun b => witnessEv b.1 C
  | _ => []

/-- `T[C](o)`, with the witness's evidence. -/
def mk (T : Ty) (C : Ty) (o : Operand KTm KTy) : RVal KTm KTy := .anyMk T [C] [] (anyEv T C) o

/-- `var x: T; x := T[C](n);` -/
def build (x : String) (T : Ty) (C : Ty) (n : Int) (rest : S) : S :=
  .var x T (.assign (loc x) (mk T C (int n 32 false)) rest)

/-- `var a: u32; a := I::m<S>();` -/
def member (a I m : String) (recv : Ty) (rest : S) : S :=
  .var a u32 (.assign (loc a) (.call { callee := .member I [recv] m, evidence := [.bound recv 0 []] } [] [] [] []) rest)

/-- `var r: u32; r := add(a, b);` -/
def add (r a b : String) (rest : S) : S :=
  .var r u32 (.assign (loc r) (call "add" [] [.val (.copy (loc a)), .val (.copy (loc b))]) rest)

def ret (x : String) : S := .ret (.copy (loc x)) []

/-- `drop(x);` for a trait value. -/
def dropV (x : String) (T : Ty) (rest : S) : S :=
  .var (x ++ "_d") (.tuple []) (.assign (loc (x ++ "_d")) (call "drop" [T] [.val (.move (loc x))]) rest)

structure Case where
  name : String
  body : S
  /-- The rule that rejects it, or `"ok"`. -/
  expect : String
  /-- What `main` returns when run, for an accepted case. -/
  result : Option Int := none
  /-- Functions the case declares beside `main`. -/
  fns : List (String × Sg × S) := []

/-- `Any<|S: Named| Guard>`: its body has cleanup, so it does too. -/
def guarded : Ty := any1 ["Named"] guard

/-- `Any<|S: Named| Any<|R: Named| u32>>`, a trait value holding one. -/
def nested : Ty := any1 ["Named"] named

/-- `fn wrap<T: Named + Closed>() -> Any<|S: Named| u32> { Any(1) }` with
`T` the witness, and the same function without `Closed`. -/
def wrapSig (closed : Bool) : Sg :=
  { typeParams := [{ name := "T", bounds := ["Named"] }], ret := .owned named
    closed := if closed then ["T"] else [] }
def wrapBody : S := build "v" named (.param "T") 1 <| ret "v"

/-- `fn outer<T: Named>() -> Any<|S: Named| u32> { wrap::<T>() }` -/
def outerBody : S :=
  .var "v" named <| .assign (loc "v") (callNamed "wrap" (.param "T")) <| ret "v"

/-- The kernel's type of `Any<|S: Named| u32>` (`core.any.kernel`): the
constant of its skeleton at `u32`'s snapshot type. -/
def namedK : KTm :=
  match anySkeleton named with
  | some (skeleton, _) => .app (c (anyConst skeleton) [1]) (intTy 32 false)
  | none => unitTy

/-- `fn same(v: Any<|S: Named| u32>) -> (Any<..>; pf: @(result = <rhs>))`
returning `v` with the proof given. -/
def sameSig (rhs : KTm) : Sg :=
  { params := [("v", .val, named)], ret := .owned named
    gives := [("pf", .ty (eq namedK (.var "result") rhs))] }
def sameBody (proof : KTm) : S := .ret (.copy (loc "v")) [.term proof]

/-- `Any<|S: Named| Token>`, a Phantom trait value whose body is the linear
`Token` (RFC 0080: a held trait value is a Phantom trait value). -/
def heldTok : Ty := any1 ["Named"] token

/-- `fn hide(k: <T>) -> Any<|S: Named| Token>`, or with the result `()`. -/
def hideSig (T : Ty := token) (keep := true) : Sg :=
  { params := [("k", .val, T)], ret := .owned (if keep then heldTok else .tuple []) }
/-- `x := Any<|S: Named| Token>[u8](move k)` -/
def hideIn (rest : S) : S :=
  .var "x" heldTok (.assign (loc "x") (mk heldTok (u8) (.move (loc "k"))) rest)
/-- `fn reveal(w: Any<|S: Named| Token>) -> Token`, or with the result `()`. -/
def revealSig (keep := true) : Sg :=
  { params := [("w", .val, heldTok)], ret := .owned (if keep then token else .tuple []) }
def unit : S := .ret (.const .unit) []

/-- `fn peek(x: &Any<|S: Named| u32>) -> &u32` and `fn slot(x: &mut ..) ->
&mut u32`: an accessor that opens its argument and returns the payload,
leaving the trait value open under the returned borrow (`core.any.exit`). -/
def peekSig (ex : Bool) : Sg :=
  { params := [("x", if ex then .mut else .shr, named)], ret := .places [(ex, u32)] }
def peekBody : S :=
  .openAny (loc "x") named ["S"] [] <| .retPlaces [.anyPayload (loc "x")] []

/-- `Any<|S: Named| *S>`, whose payload's type mentions the hidden type. -/
def pointed : Ty := any1 ["Named"] (.ptr (B 0))

def cases : List Case := [
  { name := "an accessor returns a borrow into the payload"
    fns := [("peek", peekSig false, peekBody)]
    body :=
      build "v" named u8 7 <|
      .holdCall "h" { callee := .fn "peek" } [.shr (loc "v")] [] [] [] <|
      .var "n" u32 <| .assign (loc "n") (.use (.copy (loc "h"))) <|
      .release "h" [] <| ret "n"
    expect := "ok", result := some 7 },
  { name := "an accessor returns a &mut borrow into the payload"
    fns := [("slot", peekSig true, peekBody)]
    body :=
      build "v" named u8 7 <|
      .holdCall "h" { callee := .fn "slot" } [.mut (loc "v")] [] [] [] <|
      .clear (loc "h") <| .assign (loc "h") (.use (int 9 32 false)) <|
      .release "h" [] <|
      .openAny (loc "v") named ["S"] [] <|
        .var "n" u32 <| .assign (loc "n") (.use (.copy (.anyPayload (loc "v")))) <|
        .pack (loc "v") [] <| ret "n"
    expect := "ok", result := some 9 },
  { name := "a returned borrow whose type mentions the opened type"
    fns := [("leak",
      { params := [("x", .shr, pointed)], ret := .places [(false, .ptr (.param "S"))] },
      .openAny (loc "x") pointed ["S"] [] <| .retPlaces [.anyPayload (loc "x")] [])]
    body := .ret (int 0 32 false) []
    expect := "core.syntax.functions" },
  { name := "an owned trait value left open at a return of places"
    fns := [("stale",
      { params := [("x", .shr, u32)], ret := .places [(false, u32)] },
      build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <| .retPlaces [loc "x"] [])]
    body := .ret (int 0 32 false) []
    expect := "core.any.exit" },
  { name := "a plain return while a parameter's trait value is open"
    fns := [("count",
      { params := [("x", .shr, named)], ret := .owned u32 },
      .openAny (loc "x") named ["S"] [] <| .ret (.copy (.anyPayload (loc "x"))) [])]
    body := .ret (int 0 32 false) []
    expect := "core.any.exit" },
  { name := "a linear Phantom value hidden in a trait value"
    fns := [("hide", hideSig, hideIn (.ret (.move (loc "x")) []))]
    body := .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "a Phantom trait value opened and its payload moved out"
    fns := [("reveal", revealSig,
      .openAny (loc "w") heldTok ["S"] [] <|
        .var "k2" token <| .assign (loc "k2") (.use (.move (.anyPayload (loc "w")))) <|
        .ret (.move (loc "k2")) [])]
    body := .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "a linear Phantom trait value dropped at a return"
    fns := [("hide", hideSig (keep := false), hideIn unit)]
    body := .ret (int 0 32 false) []
    expect := "core.check.return" },
  { name := "a Phantom trait value left open with its payload at a return"
    fns := [("reveal", revealSig (keep := false), .openAny (loc "w") heldTok ["S"] [] <| unit)]
    body := .ret (int 0 32 false) []
    expect := "core.any.exit" },
  { name := "a Phantom value of another type hidden where the body is Token"
    fns := [("hide", hideSig coin, hideIn (.ret (.move (loc "x")) []))]
    body := .ret (int 0 32 false) []
    expect := "core.any.construct" },
  { name := "a trait value's snapshot is a value of the kernel's opaque type, equal to itself"
    fns := [("same", sameSig (.var "v"), sameBody (refl namedK (.var "v")))]
    body := .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "nothing is known of a trait value's snapshot: it is not the unit value"
    fns := [("same", sameSig (c "PUnit.unit" [1]), sameBody (refl unitTy (c "PUnit.unit" [1])))]
    body := .ret (int 0 32 false) []
    expect := "core.check.join" },
  { name := "a Closed type parameter hidden as a witness, the function called at a closed type"
    fns := [("wrap", wrapSig true, wrapBody)]
    body :=
      .var "v" named <| .assign (loc "v") (callNamed "wrap" (u64)) <|
      .openAny (loc "v") named ["S"] [] <|
        member "a" "Named" "id" (.param "S") <|
        .pack (loc "v") [] <| ret "a"
    expect := "ok", result := some 20 },
  { name := "a type parameter that is not Closed hidden as a witness"
    fns := [("wrap", wrapSig false, wrapBody)]
    body := .ret (int 0 32 false) []
    expect := "core.any.witness" },
  { name := "an opened type given for a Closed parameter"
    fns := [("wrap", wrapSig true, wrapBody)]
    body :=
      build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <|
        .var "w" named <| .assign (loc "w") (callNamed "wrap" (.param "S")) <|
        .pack (loc "v") [] <| .ret (int 0 32 false) []
    expect := "core.any.witness" },
  { name := "a type parameter that is not Closed given for a Closed parameter"
    fns := [("wrap", wrapSig true, wrapBody), ("outer", wrapSig false, outerBody)]
    body := .ret (int 0 32 false) []
    expect := "core.any.witness" },
  { name := "a Closed type parameter given for a Closed parameter"
    fns := [("wrap", wrapSig true, wrapBody), ("outer", wrapSig true, outerBody)]
    body :=
      .var "v" named <| .assign (loc "v") (callNamed "outer" (u8)) <|
      .openAny (loc "v") named ["S"] [] <|
        member "a" "Named" "id" (.param "S") <|
        .pack (loc "v") [] <| ret "a"
    expect := "ok", result := some 10 },
  { name := "two trait values built at u8 and u64, each opened, each calls its own implementation"
    body :=
      build "v" named u8 1 <| build "w" named u64 2 <|
      .openAny (loc "v") named ["S"] [] <|
        member "a" "Named" "id" (.param "S") <|
        .var "n" u32 <| .assign (loc "n") (.use (.copy (.anyPayload (loc "v")))) <|
        .pack (loc "v") [] <|
      .openAny (loc "w") named ["R"] [] <|
        member "b" "Named" "id" (.param "R") <|
        .pack (loc "w") [] <|
      add "c" "a" "b" <| add "r" "c" "n" <|
      ret "r"
    expect := "ok", result := some 31 },
  { name := "a trait value whose body is Copy is Copy, and is opened where it is copied"
    body :=
      build "v" named u64 4 <|
      .var "w" named <| .assign (loc "w") (.use (.copy (loc "v"))) <|
      .openAny (loc "w") named ["S"] [] <|
        member "a" "Named" "id" (.param "S") <|
        .pack (loc "w") [] <|
      ret "a"
    expect := "ok", result := some 20 },
  { name := "an opened type hidden again under its own bound"
    body :=
      build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <|
        .var "w" named <| .assign (loc "w") (mk named (.param "S") (int 5 32 false)) <|
        .pack (loc "v") [] <|
      .openAny (loc "w") named ["R"] [] <|
        member "a" "Named" "id" (.param "R") <|
        .pack (loc "w") [] <|
      ret "a"
    expect := "ok", result := some 10 },
  { name := "a trait value whose body has cleanup, dropped"
    body :=
      .var "g" guard <| .assign (loc "g") (.struct guard [("n", int 3 32 false)] []) <|
      .var "v" guarded <| .assign (loc "v") (mk guarded (u64) (.move (loc "g"))) <|
      .openAny (loc "v") guarded ["S"] [] <|
        member "a" "Named" "id" (.param "S") <|
        .pack (loc "v") [] <|
      dropV "v" guarded <| ret "a"
    expect := "ok", result := some 20 },
  { name := "a trait value whose body has cleanup, left at a return"
    body :=
      .var "g" guard <| .assign (loc "g") (.struct guard [("n", int 3 32 false)] []) <|
      .var "v" guarded <| .assign (loc "v") (mk guarded (u64) (.move (loc "g"))) <|
      .ret (int 0 32 false) []
    expect := "core.check.return" },
  { name := "a trait value inside another, both opened"
    body :=
      build "i" named u64 7 <|
      .var "v" nested <| .assign (loc "v") (mk nested (u8) (.copy (loc "i"))) <|
      .openAny (loc "v") nested ["S"] [] <|
        .openAny (.anyPayload (loc "v")) named ["R"] [] <|
          member "a" "Named" "id" (.param "S") <|
          member "b" "Named" "id" (.param "R") <|
          .var "n" u32 <| .assign (loc "n") (.use (.copy (.anyPayload (.anyPayload (loc "v"))))) <|
          .pack (.anyPayload (loc "v")) [] <|
        .pack (loc "v") [] <|
      add "c" "a" "b" <| add "r" "c" "n" <| ret "r"
    expect := "ok", result := some 37 },
  { name := "a pack of the outer trait value while the inner one is open"
    body :=
      build "i" named u64 7 <|
      .var "v" nested <| .assign (loc "v") (mk nested (u8) (.copy (loc "i"))) <|
      .openAny (loc "v") nested ["S"] [] <|
        .openAny (.anyPayload (loc "v")) named ["R"] [] <|
          .pack (loc "v") [] <| .ret (int 0 32 false) []
    expect := "core.any.close" },
  { name := "an opened type hidden again under a trait its bound does not give"
    body :=
      build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <|
        .var "w" (any1 ["Other"] u32) <|
        .assign (loc "w") (mk (any1 ["Other"] u32) (.param "S") (int 5 32 false)) <|
        .pack (loc "v") [] <| ret "w"
    expect := "core.check.evidence" },
  { name := "a witness that does not implement the bound"
    body := build "v" named .bool 1 <| .ret (int 0 32 false) []
    expect := "core.check.evidence" },
  { name := "a trait value with no evidence for its witness"
    body := .var "v" named <| .assign (loc "v") (.anyMk named [u8] [] [] (int 1 32 false)) <|
      .ret (int 0 32 false) []
    expect := "core.check.evidence" },
  { name := "a trait value whose evidence proves another trait"
    body := .var "v" named <| .assign (loc "v") (.anyMk named [u8] [] [.impl "other_u8" [] [] []] (int 1 32 false)) <|
      .ret (int 0 32 false) []
    expect := "core.check.evidence" },
  { name := "a payload of the wrong type"
    body := .var "v" named <| .assign (loc "v") (mk named (u8) (.const (.bool true))) <|
      .ret (int 0 32 false) []
    expect := "core.any.construct" },
  { name := "a binder that names a trait twice"
    body := build "v" (any1 ["Named", "Named"] u32) u8 1 <| .ret (int 0 32 false) []
    expect := "core.any.type" },
  { name := "a binder whose bounds are out of declaration order"
    body := build "v" (any1 ["Other", "Named"] u32) u8 1 <| .ret (int 0 32 false) []
    expect := "core.any.type" },
  { name := "a body that holds the hidden type inline"
    body := .var "v" (any1 ["Named"] (B 0)) <|
      .assign (loc "v") (mk (any1 ["Named"] (B 0)) (u8) (int 1 8 false)) <|
      .ret (int 0 32 false) []
    expect := "core.any.type" },
  { name := "a return while a trait value is open"
    body := build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <| member "a" "Named" "id" (.param "S") <| ret "a"
    expect := "core.any.exit" },
  { name := "a member of a trait the opened bound does not give"
    body := build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <| member "a" "Other" "other" (.param "S") <|
        .pack (loc "v") [] <| ret "a"
    expect := "core.check.evidence" }]

/-- Each case as a program whose `main` returns `u32`. -/
def program (P : Program) (t : Case) : Program :=
  let P := withTraitValues P
  { P with
    fns := P.fns ++ t.fns.map (fun f => (f.1, f.2.1)) ++ [("main", { params := [], ret := .owned u32 })]
    bodies := P.bodies ++ t.fns.map (fun f => (f.1, f.2.2)) ++ [("main", t.body)] }

def programs (base : Program) : List (String × Program) :=
  cases.map fun t => (s!"trait values, {t.name}", program base t)

end Proverb.CoreSpec.Kernel.TraitValueLitmus
