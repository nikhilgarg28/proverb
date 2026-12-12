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

/-- `trait Within<; n: Nat> { }`, an indexed trait, and `impl Within<; 1>
for u8`. -/
def withinTrait : TraitDecl :=
  { name := "Within", interface := .lam (.sort 1) boolTy, indices := [("n", .ty (c "Nat"))] }

def constFn (n : Int) : Sg × S := ({ params := [], ret := .owned u32 }, .ret (int n 32 false) [])

/-- `impl Named for u8 { fn id() -> u32 { 10 } }`, `impl Named for u64
{ .. 20 }`, `impl Other for u8 { .. 30 }`. -/
def impls : List Impl :=
  [{ ty := u8, trait := "Named", witness := KernelLitmus.star, members := [("id", "u8_id")] },
   { ty := u64, trait := "Named", witness := KernelLitmus.star, members := [("id", "u64_id")] },
   { ty := u8, trait := "Other", witness := KernelLitmus.star, members := [("other", "u8_other")] },
   { ty := u8, trait := "Within", witness := KernelLitmus.star, traitIndices := [.nat 1] }]

def withTraitValues (P : Program) : Program :=
  let P := withGenerics P
  { P with
    traits := P.traits ++ [namedTrait, otherTrait, withinTrait]
    impls := P.impls ++ impls
    fns := P.fns ++ [("u8_id", (constFn 10).1), ("u64_id", (constFn 20).1), ("u8_other", (constFn 30).1)]
    bodies := P.bodies ++ [("u8_id", (constFn 10).2), ("u64_id", (constFn 20).2), ("u8_other", (constFn 30).2)] }

/-- The type binder `i` of the innermost trait value type. -/
def B (i : Nat) : Ty := .param (anyBinder 0 i)

/-- `Any<|S: <bounds>| <body>>` with one type binder. -/
def any1 (bounds : List String) (body : Ty) (copy := false) : Ty :=
  .any [(bounds.map (·, [], []), false, copy)] [] body

/-- `Any<|S: Named| u32>` -/
def named : Ty := any1 ["Named"] u32

/-- `var x: T; x := T[C](n);` -/
def build (x : String) (T : Ty) (C : Ty) (n : Int) (rest : S) : S :=
  .var x T (.assign (loc x) (.anyMk T [C] [] (int n 32 false)) rest)

/-- `var a: u32; a := I::m<S>();` -/
def member (a I m : String) (recv : Ty) (rest : S) : S :=
  .var a u32 (.assign (loc a) (.call { callee := .member I [recv] m } [] [] [] []) rest)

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
  .var "v" named <| .assign (loc "v") (call "wrap" [.param "T"] []) <| ret "v"

/-- The kernel's type of `Any<|S: Named| u32>` (`core.any.kernel`): the
constant of its skeleton at `u32`'s snapshot type. -/
def namedK : KTm :=
  match anySkeleton named with
  | some (skeleton, _) => .app (c (anyConst skeleton)) (intTy 32 false)
  | none => unitTy

/-- `fn same(v: Any<|S: Named| u32>) -> (Any<..>; pf: @(result = <rhs>))`
returning `v` with the proof given. -/
def sameSig (rhs : KTm) : Sg :=
  { params := [("v", .val, named)], ret := .owned named
    gives := [("pf", .ty (eq namedK (.var "result") rhs))] }
def sameBody (proof : KTm) : S := .ret (.copy (loc "v")) [.term proof]

/-- `Any<|S: Named| Token>`, a logical trait value type whose body is the
linear permission `Token`, and its type as a variable of `L`
(`core.any.held`). -/
def token : KTy := .perm "Token" .nil
def heldTok : Ty := any1 ["Named"] (.logical token)
def heldTokL : KTy := (anyLT (fun _ => unitTy) heldTok).getD .none

/-- `Any<|S: Within<; n>| Token>`: a logical trait value type whose bound
has a logical index, which its type as a variable of `L` depends on. -/
def withinTok (n : Nat) : Ty := .any [([("Within", [], [.nat n])], false, false)] [] (.logical token)
def withinTokL (n : Nat) : KTy := (anyLT (fun _ => unitTy) (withinTok n)).getD .none

/-- `fn hide(; k: Token) -> ((); w: Any<|S: Named| Token>)` -/
def hideSig : Sg :=
  { needs := [{ name := "k", ty := token, perm := true }], gives := [("w", heldTokL)] }
/-- `fn reveal(; w: Any<|S: Named| Token>) -> ((); k: Token)` -/
def revealSig : Sg :=
  { needs := [{ name := "w", ty := heldTokL, perm := true }], gives := [("k", token)] }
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

/-- `Any<|S: Named| fn() -> S>`: a payload whose type mentions the hidden
type, held by no pointer the program must make. -/
def maker : Ty := any1 ["Named"] (.fnPtr [] [] (B 0))
def mkFn : String × Sg × S := ("mk8", { params := [], ret := .owned u8 }, .ret (int 3 8 false) [])

/-- `Any<|S: Named| Holder<fn() -> S>>`: a body with cleanup whose type
mentions the hidden type, so its drop runs at the witness in the cell. -/
def holderOf (t : Ty) : Ty := .named "Holder" [t] []
def heldMaker : Ty := any1 ["Named"] (holderOf (.fnPtr [] [] (B 0)))

/-- `fn copyIdOf<T: Named + Copy>() -> u32 { Named<T>::id() }`. -/
def copyIdOf : String × Sg × S :=
  ("copyIdOf", { typeParams := [{ name := "T", bounds := ["Named"], copy := true }], ret := .owned u32 },
    member "a" "Named" "id" (.param "T") <| ret "a")

/-- `fn idOf<T: Named>() -> u32 { Named<T>::id() }`, called at an opened
type: through its shared body, whatever the policy. -/
def idOf : String × Sg × S :=
  ("idOf", { typeParams := [{ name := "T", bounds := ["Named"] }], ret := .owned u32 },
    member "a" "Named" "id" (.param "T") <| ret "a")

def cases : List Case := [
  { name := "a trait value opened in a loop, its payload copied out and hidden again"
    fns := [mkFn]
    body :=
      .var "v" maker <| .assign (loc "v") (.anyMk maker [u8] [] (.fnAddr "mk8" [] [])) <|
      .var "n" u32 <| .assign (loc "n") (.use (int 0 32 false)) <|
      .var "go" .bool <| .assign (loc "go") (.use (.const (.bool true))) <|
      .loop "l" [("n", "vn"), ("go", "vg"), ("v", "vv")] [] [] [("n", "wn")] [] (
        .openAny (loc "v") maker ["S"] [] <|
          .var "f" (.fnPtr [] [] (.param "S")) <|
          .assign (loc "f") (.use (.copy (.anyPayload (loc "v")))) <|
          .pack (loc "v") [] <|
          .var "w" maker <| .assign (loc "w") (.anyMk maker [.param "S"] [] (.copy (loc "f"))) <|
          .openAny (loc "w") maker ["R"] [] <|
            member "a" "Named" "id" (.param "R") <|
            .pack (loc "w") [] <|
            add "m" "n" "a" <| .clear (loc "n") <| .assign (loc "n") (.use (.copy (loc "m"))) <|
            .endE "m" <| .endE "a" <| .endE "w" <| .endE "f" <|
            .case (.copy (loc "go")) "h"
              [("true", none, .clear (loc "go") <| .assign (loc "go") (.use (.const (.bool false))) <| .continue "l" []),
               ("false", none, .break "l" [])])
        (ret "n")
    expect := "ok", result := some 20 },
  { name := "a return from inside an open in a loop"
    fns := [mkFn]
    body :=
      .var "v" maker <| .assign (loc "v") (.anyMk maker [u8] [] (.fnAddr "mk8" [] [])) <|
      .var "n" u32 <| .assign (loc "n") (.use (int 0 32 false)) <|
      .var "go" .bool <| .assign (loc "go") (.use (.const (.bool true))) <|
      .loop "l" [("n", "vn"), ("go", "vg"), ("v", "vv")] [] [] [("n", "wn")] [] (
        .openAny (loc "v") maker ["S"] [] <|
          .var "f" (.fnPtr [] [] (.param "S")) <|
          .assign (loc "f") (.use (.copy (.anyPayload (loc "v")))) <|
          .var "w" maker <| .assign (loc "w") (.anyMk maker [.param "S"] [] (.copy (loc "f"))) <|
          .openAny (loc "w") maker ["R"] [] <|
            member "a" "Named" "id" (.param "R") <|
            .pack (loc "w") [] <|
            add "m" "n" "a" <| .clear (loc "n") <| .assign (loc "n") (.use (.copy (loc "m"))) <|
            .endE "a" <| .endE "w" <| .endE "f" <|
            .case (.copy (loc "go")) "h"
              [("true", none, .endE "m" <| .pack (loc "v") [] <| .clear (loc "go") <|
                  .assign (loc "go") (.use (.const (.bool false))) <| .continue "l" []),
               ("false", none, .pack (loc "v") [] <| ret "m")])
        (ret "n")
    expect := "ok", result := some 20 },
  { name := "a generic function called at an opened type"
    fns := [idOf]
    body :=
      build "v" named u64 1 <|
      .openAny (loc "v") named ["S"] [] <|
        .var "a" u32 <| .assign (loc "a") (call "idOf" [.param "S"] []) <|
        .pack (loc "v") [] <| ret "a"
    expect := "ok", result := some 20 },
  { name := "a trait value whose body has cleanup at the hidden type, dropped"
    fns := [mkFn]
    body :=
      .var "h" (holderOf (.fnPtr [] [] u8)) <|
      .assign (loc "h") (.struct (holderOf (.fnPtr [] [] u8)) [("v", .fnAddr "mk8" [] [])] []) <|
      .var "v" heldMaker <| .assign (loc "v") (.anyMk heldMaker [u8] [] (.move (loc "h"))) <|
      dropV "v" heldMaker <| .ret (int 4 32 false) []
    expect := "ok", result := some 4 },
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
    expect := "core.any.exit" },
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
  { name := "a permission hidden in a logical trait value by a step"
    fns := [("hide", hideSig, .anyHold "x" heldTok [u8] [] "k" (.ret (.const .unit) [.perm "x" .val]))]
    body := .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "a logical trait value put in a place, opened, and its payload taken"
    fns := [("reveal", revealSig,
      .var "p" heldTok <| .put (loc "p") "w" <|
      .openAny (loc "p") heldTok ["S"] [] <|
        .take "k2" (.anyPayload (loc "p")) <| .ret (.const .unit) [.perm "k2" .val])]
    body := .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "a logical trait value left in L at a return"
    fns := [("hide", { hideSig with gives := [] }, .anyHold "x" heldTok [u8] [] "k" unit)]
    body := .ret (int 0 32 false) []
    expect := "core.check.return" },
  { name := "a logical trait value's place left open with its payload at a return"
    fns := [("reveal", { revealSig with gives := [] },
      .var "p" heldTok <| .put (loc "p") "w" <| .openAny (loc "p") heldTok ["S"] [] <| unit)]
    body := .ret (int 0 32 false) []
    expect := "core.any.exit" },
  { name := "a logical trait value moved as a value"
    fns := [("reveal", { revealSig with gives := [("k", heldTokL)] },
      .var "p" heldTok <| .put (loc "p") "w" <|
      .var "q" heldTok <| .assign (loc "q") (.use (.move (loc "p"))) <|
      .take "k2" (loc "q") <| .ret (.const .unit) [.perm "k2" .val])]
    body := .ret (int 0 32 false) []
    expect := "core.check.put" },
  { name := "a permission of another type hidden where the body is Token"
    fns := [("hide", { hideSig with needs := [{ name := "k", ty := .perm "Other" .nil, perm := true }] },
      .anyHold "x" heldTok [u8] [] "k" (.ret (.const .unit) [.perm "x" .val]))]
    body := .ret (int 0 32 false) []
    expect := "core.any.construct" },
  { name := "a permission hidden in a logical trait value whose bound has a logical index"
    fns := [("hide", { hideSig with gives := [("w", withinTokL 1)] },
      .anyHold "x" (withinTok 1) [u8] [] "k" (.ret (.const .unit) [.perm "x" .val]))]
    body := .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "a hidden type whose implementation is at another index than the bound's"
    fns := [("hide", { hideSig with gives := [("w", withinTokL 2)] },
      .anyHold "x" (withinTok 2) [u8] [] "k" (.ret (.const .unit) [.perm "x" .val]))]
    body := .ret (int 0 32 false) []
    expect := "core.any.construct" },
  { name := "a logical trait value given where its bound is at another index"
    fns := [("hide", { hideSig with gives := [("w", withinTokL 2)] },
      .anyHold "x" (withinTok 1) [u8] [] "k" (.ret (.const .unit) [.perm "x" .val]))]
    body := .ret (int 0 32 false) []
    expect := "core.check.call" },
  { name := "a trait value whose binder is bounded Copy, copied"
    body := build "v" (any1 ["Named"] u32 true) u8 1 <|
      .var "w" (any1 ["Named"] u32 true) <| .assign (loc "w") (.use (.copy (loc "v"))) <|
      .ret (int 0 32 false) []
    expect := "ok", result := some 0 },
  { name := "a generic function needing Copy called at a type opened from a Copy binder"
    fns := [copyIdOf]
    body :=
      build "v" (any1 ["Named"] u32 true) u64 1 <|
      .openAny (loc "v") (any1 ["Named"] u32 true) ["S"] [] <|
        .var "a" u32 <| .assign (loc "a") (call "copyIdOf" [.param "S"] []) <|
        .pack (loc "v") [] <| ret "a"
    expect := "ok", result := some 20 },
  { name := "a trait value whose binder is bounded Copy is not one whose binder is not"
    body := build "v" (any1 ["Named"] u32 true) u8 1 <|
      .var "w" named <| .assign (loc "w") (.use (.copy (loc "v"))) <|
      .ret (int 0 32 false) []
    expect := "core.check.assign" },
  { name := "a binder both ?Discard and Copy"
    body := build "v" (.any [(["Named"].map (·, [], []), true, true)] [] u32) u8 1 <|
      .ret (int 0 32 false) []
    expect := "core.any.type" },
  { name := "a witness that is not Copy for a binder bounded Copy"
    body := .var "v" (any1 ["Named"] u32 true) <|
      .assign (loc "v") (.anyMk (any1 ["Named"] u32 true) [guard] [] (int 1 32 false)) <|
      .ret (int 0 32 false) []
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
      .var "v" named <| .assign (loc "v") (call "wrap" [u64] []) <|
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
        .var "w" named <| .assign (loc "w") (call "wrap" [.param "S"] []) <|
        .pack (loc "v") [] <| .ret (int 0 32 false) []
    expect := "core.any.witness" },
  { name := "a type parameter that is not Closed given for a Closed parameter"
    fns := [("wrap", wrapSig true, wrapBody), ("outer", wrapSig false, outerBody)]
    body := .ret (int 0 32 false) []
    expect := "core.any.witness" },
  { name := "a Closed type parameter given for a Closed parameter"
    fns := [("wrap", wrapSig true, wrapBody), ("outer", wrapSig true, outerBody)]
    body :=
      .var "v" named <| .assign (loc "v") (call "outer" [u8] []) <|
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
        .var "w" named <| .assign (loc "w") (.anyMk named [.param "S"] [] (int 5 32 false)) <|
        .pack (loc "v") [] <|
      .openAny (loc "w") named ["R"] [] <|
        member "a" "Named" "id" (.param "R") <|
        .pack (loc "w") [] <|
      ret "a"
    expect := "ok", result := some 10 },
  { name := "a trait value whose body has cleanup, dropped"
    body :=
      .var "g" guard <| .assign (loc "g") (.struct guard [("n", int 3 32 false)] []) <|
      .var "v" guarded <| .assign (loc "v") (.anyMk guarded [u64] [] (.move (loc "g"))) <|
      .openAny (loc "v") guarded ["S"] [] <|
        member "a" "Named" "id" (.param "S") <|
        .pack (loc "v") [] <|
      dropV "v" guarded <| ret "a"
    expect := "ok", result := some 20 },
  { name := "a jump out of an open whose payload is moved out leaves the place moved-out"
    body :=
      .var "g" guard <| .assign (loc "g") (.struct guard [("n", int 3 32 false)] []) <|
      .var "v" guarded <| .assign (loc "v") (.anyMk guarded [u64] [] (.move (loc "g"))) <|
      .var "a" u32 <|
      .join "j" [("a", "va")] [] (ret "a") <|
      .openAny (loc "v") guarded ["S"] [] <|
        .assign (loc "a") (.call { callee := .member "Named" [.param "S"] "id" } [] [] [] []) <|
        .var "h" guard <| .assign (loc "h") (.use (.move (.anyPayload (loc "v")))) <|
        dropV "h" guard <| .endE "h_d" <| .endE "h" <| .jump "j" []
    expect := "ok", result := some 20 },
  { name := "a jump out of an open whose payload has cleanup, left open"
    body :=
      .var "g" guard <| .assign (loc "g") (.struct guard [("n", int 3 32 false)] []) <|
      .var "v" guarded <| .assign (loc "v") (.anyMk guarded [u64] [] (.move (loc "g"))) <|
      .var "a" u32 <|
      .join "j" [("a", "va")] [] (dropV "v" guarded <| ret "a") <|
      .openAny (loc "v") guarded ["S"] [] <|
        .assign (loc "a") (.call { callee := .member "Named" [.param "S"] "id" } [] [] [] []) <|
        .jump "j" []
    expect := "core.check.join" },
  { name := "a trait value whose body has cleanup, left at a return"
    body :=
      .var "g" guard <| .assign (loc "g") (.struct guard [("n", int 3 32 false)] []) <|
      .var "v" guarded <| .assign (loc "v") (.anyMk guarded [u64] [] (.move (loc "g"))) <|
      .ret (int 0 32 false) []
    expect := "core.check.return" },
  { name := "a trait value inside another, both opened"
    body :=
      build "i" named u64 7 <|
      .var "v" nested <| .assign (loc "v") (.anyMk nested [u8] [] (.copy (loc "i"))) <|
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
      .var "v" nested <| .assign (loc "v") (.anyMk nested [u8] [] (.copy (loc "i"))) <|
      .openAny (loc "v") nested ["S"] [] <|
        .openAny (.anyPayload (loc "v")) named ["R"] [] <|
          .pack (loc "v") [] <| .ret (int 0 32 false) []
    expect := "core.any.close" },
  { name := "an opened type hidden again under a trait its bound does not give"
    body :=
      build "v" named u8 1 <|
      .openAny (loc "v") named ["S"] [] <|
        .var "w" (any1 ["Other"] u32) <|
        .assign (loc "w") (.anyMk (any1 ["Other"] u32) [.param "S"] [] (int 5 32 false)) <|
        .pack (loc "v") [] <| ret "w"
    expect := "core.any.construct" },
  { name := "a witness that does not implement the bound"
    body := build "v" named .bool 1 <| .ret (int 0 32 false) []
    expect := "core.any.construct" },
  { name := "a payload of the wrong type"
    body := .var "v" named <| .assign (loc "v") (.anyMk named [u8] [] (.const (.bool true))) <|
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
      .assign (loc "v") (.anyMk (any1 ["Named"] (B 0)) [u8] [] (int 1 8 false)) <|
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
    expect := "core.check.trait" }]

/-- Each case as a program whose `main` returns `u32`. -/
def program (P : Program) (t : Case) : Program :=
  let P := withTraitValues P
  { P with
    fns := P.fns ++ t.fns.map (fun f => (f.1, f.2.1)) ++ [("main", { params := [], ret := .owned u32 })]
    bodies := P.bodies ++ t.fns.map (fun f => (f.1, f.2.2)) ++ [("main", t.body)] }

def programs (base : Program) : List (String × Program) :=
  cases.map fun t => (s!"trait values, {t.name}", program base t)

end Proverb.CoreSpec.Kernel.TraitValueLitmus
