import Proverb.CoreSpec.Instances
import Proverb.CoreSpec.TraitValueLitmus

/-!
# The instances a program needs (`gen.recursion`, `mem.block.uninit`)

Programs that the checker of chapter 13 accepts, each with whether the whole
program is accepted or what an instance needs is refused
(`CoreSpec.Instances`). Most functions here take type parameters alone, since
only their types matter.

They are exported to `litmus-chapter13/` with the other chapter 13 programs,
where the compiler's check is compared on them. What the source language can
already express has its examples in `litmus/gen-recursion/`; the programs here
add what trait values pass, which it can't.
-/
namespace Proverb.CoreSpec.Kernel.InstanceLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel
open Proverb.CoreSpec.Kernel.KernelLitmus (S loc star)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (T u8 u32 int)
open Proverb.CoreSpec.Kernel.TraitValueLitmus (B any1)

abbrev Sg := FnSig KTm KTy

def K : Ty := .param "K"

/-- `struct Wrap<T> { v: T }`, and `n` of them around `t`. -/
def wrap (t : Ty) : Ty := .named "Wrap" [t] [] []
def wrapDecl : StructDecl :=
  { name := "Wrap", typeParams := [{ name := "T" }], fields := [("v", T)], plain := true }
def wraps (n : Nat) (t : Ty) : Ty := n.repeat wrap t

/-- `struct Keep<T> { v: Wrap<Ptr<T>> }`, which implements `Drop`: each
program says what `keep_drop<T>` does. -/
def keep (t : Ty) : Ty := .named "Keep" [t] [] []
def keepDecl : StructDecl :=
  { name := "Keep", typeParams := [{ name := "T" }], fields := [("v", wrap (.ptr T))], drop := some "keep_drop" }

/-- `trait Walk { fn walk<K>() -> u32; }`, implemented for `u8`, whose member
needs nothing, and for `Wrap<T>` where `T: Walk`, whose member each program
writes. -/
def walkTrait : TraitDecl :=
  { name := "Walk", interface := .lam (.sort 1) boolTy
    members := [("walk", { typeParams := [{ name := "K" }], params := [], ret := .owned u32 })] }
def walker : TyParam := { name := "T", bounds := ["Walk"] }
def walkImpls : List Impl :=
  [{ name := "walk_u8", ty := u8, trait := "Walk", witness := star, members := [("walk", "u8_walk")] },
   { name := "walk_wrap", typeParams := [walker], ty := wrap T, trait := "Walk", witness := star
     members := [("walk", "wrap_walk")] }]

/-- The evidence for `t: Walk`. -/
def walkEv : Ty → Ev
  | .named "Wrap" [t] _ _ => .impl "walk_wrap" [t] [] [walkEv t]
  | .param a => .bound (.param a) 0 []
  | _ => .impl "walk_u8" [] [] []

/-- `trait Next { type Out: Next; }`, implemented for `Wrap<T>`, whose `Out`
is one `Wrap` larger, and for `u8`, whose `Out` is `u8`. -/
def nextTrait : TraitDecl :=
  { name := "Next", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Out"]
    assocBounds := [("Out", "Next")] }
def nexter : TyParam := { name := "T", bounds := ["Next"] }
def nextOut (t : Ty) (e : Ev) : Ty := .assoc "Next" "Out" [t] [] [e]
def nextWrap (t : Ty) : Ev := .impl "next_wrap" [t] [] []
def nextImpls : List Impl :=
  [{ name := "next_u8", ty := u8, trait := "Next", witness := star, assocTys := [("Out", u8)]
     assocEvidence := [("Out", [.impl "next_u8" [] [] []])] },
   { name := "next_wrap", typeParams := [{ name := "T" }], ty := wrap T, trait := "Next", witness := star
     assocTys := [("Out", wrap (wrap T))], assocEvidence := [("Out", [nextWrap (wrap T)])] }]

/-! ## Bodies -/

/-- `0` -/
def zero : S := .ret (int 0 32 false) []
/-- `f` as the result. -/
def tail (f : Target KTm KTy) (args : List (Arg KTm KTy) := []) : S :=
  .var "r" u32 (.assign (loc "r") (.call f args [] [] []) (.ret (.copy (loc "r")) []))
/-- `g::<types>()` as the result. -/
def go (g : String) (types : List Ty) (evidence : List Ev := []) : S := tail { callee := .fn g, types, evidence }
/-- `<t as Walk>::walk::<k>()` as the result. -/
def walk (t k : Ty) : S := tail { callee := .member "Walk" [t] "walk", types := [k], evidence := [walkEv t] }
/-- `drop(x);` -/
def ends (x : String) (t : Ty) (rest : S) : S :=
  .var (x ++ "_d") (.tuple []) (.assign (loc (x ++ "_d"))
    (.call { callee := .fn "drop", types := [t] } [.val (.move (loc x))] [] [] []) rest)
/-- `let x: Any<..> = Any[t](1);` -/
def hide (x : String) (A : Ty) (t : Ty) (evidence : List Ev) (rest : S) : S :=
  .var x A (.assign (loc x) (.anyMk A [t] [] evidence (int 1 32 false)) rest)

/-- `fn <name><ps>() -> u32 { body }` -/
def fn (name : String) (ps : List TyParam) (body : S) : String × Sg × S :=
  (name, { typeParams := ps, params := [], ret := .owned u32 }, body)
/-- The same function with each type parameter `Closed`, so that a trait value
can hide it. -/
def closedFn (name : String) (ps : List TyParam) (body : S) : String × Sg × S :=
  (name, { typeParams := ps, params := [], ret := .owned u32, closed := ps.map (·.name) }, body)
def tyParam (name : String) : TyParam := { name }
/-- `fn wrap_walk<T: Walk, K>() -> u32 { body }`, the member of `Walk` for
`Wrap<T>`. -/
def wrapWalk (body : S) : String × Sg × S := fn "wrap_walk" [walker, tyParam "K"] body
/-- The same member where `T` is `Closed`. -/
def closedWalk (body : S) : String × Sg × S :=
  let (f, sig, s) := wrapWalk body
  (f, { sig with closed := ["T"] }, s)
/-- `impl<T> Drop for Keep<T> { fn drop(&mut self) { let n = <f>; } }` -/
def keepDrop (g : String) (types : List Ty) : String × Sg × S :=
  ("keep_drop",
   { typeParams := [{ name := "T" }], params := [("self", .mut, keep T)], ret := .owned (.tuple []), dropDef := true },
   .var "n" u32 (.assign (loc "n") (.call { callee := .fn g, types } [] [] [] []) (.ret (.const .unit) [])))
/-- The same where `T` is `Closed`. -/
def closedDrop (g : String) (types : List Ty) : String × Sg × S :=
  let (f, sig, s) := keepDrop g types
  (f, { sig with closed := ["T"] }, s)
/-- `fn end_keep<T>(k: <t>) -> u32 { drop(k); 0 }` -/
def endKeep (t : Ty) : String × Sg × S :=
  ("end_keep", { typeParams := [{ name := "T" }], params := [("k", .val, t)], ret := .owned u32 }, ends "k" t zero)

/-! ## Deep types

A type is made deep over some functions, each of which adds up to 4 parts. The
rest of Core sees a function's types as written, and takes longer with each
part by a factor: it reads the inner type again wherever a part names it. The
exported programs are JSON, too, and a reader may limit how deep that nests. -/

/-- How many `Wrap`s each of the functions adds. -/
def steps : Nat → List Nat
  | 0 => []
  | n + 1 => min 4 (n + 1) :: steps (n + 1 - 4)
termination_by n => n

/-- `deep_0<T: Walk, K>`, whose body is `last`, and the functions that lead to
it from `main`, where `T` and `K` are `t` and `k` `Wrap`s around `u8`. -/
def deepFns (t k : Nat) (last : S) : List (String × Sg × S) :=
  let ts := steps t
  let ks := steps k
  closedFn "deep_0" [walker, tyParam "K"] last ::
    (List.range (max ts.length ks.length)).map fun i =>
      let T' := wraps (ts.getD i 0) T
      closedFn s!"deep_{i + 1}" [walker, tyParam "K"] (go s!"deep_{i}" [T', wraps (ks.getD i 0) K] [walkEv T'])

structure Case where
  name : String
  /-- How many `Wrap`s `T` and `K` are in `last`, the body of `deep_0`. -/
  deep : Option (Nat × Nat × S) := none
  /-- The functions beside `main`. -/
  fns : List (String × Sg × S)
  main : S := zero
  /-- Whether the program is accepted, or the function with the need that is
  refused. -/
  refused : Option String := none
  /-- Whether erasure can lower the program, if it is accepted. It cannot yet
  lower every use of a trait value. -/
  lowered : Bool := true
  structs : List StructDecl := []
  traits : List TraitDecl := []
  impls : List Impl := []
  /-- Functions with no body, which the core knows. -/
  prims : List (String × Sg) := []

/-! ## Mem blocks (`mem.block.uninit`) -/

/-- `struct Block<const N: usize, const A: usize> { b: u8 }`, and
`fn bytes<const N: usize, const A: usize>(p: Ptr<Block<N, A>>) -> (Ptr<u8>,)`,
the step that hands out a block's bytes. The claim it takes and gives in the
library has no run-time part. -/
def block (n a : Ty) : Ty := .named "Block" [n, a] [] []
def constParam (name : String) : TyParam := { name, const := true }
def N : Ty := .const (.param "N")
def lit (n : Nat) : Ty := .const (.lit n)
def blockDecl : StructDecl :=
  { name := "Block", typeParams := [constParam "N", constParam "A"], fields := [("b", u8)], copy := true, plain := true }
def blockStep : String × Sg :=
  ("bytes", { typeParams := [constParam "N", constParam "A"], params := [("p", .val, .ptr (block N (.const (.param "A"))))]
              ret := .owned (.tuple [.ptr u8]), intrinsic := some (.mem .inlineBytes) })

/-- `fn <name><ps>(p: Ptr<Block<n, a>>) -> u32 { let r = <g>::<types>(p); 0 }` -/
def onBlock (name : String) (ps : List TyParam) (n a : Ty) (g : String) (types : List Ty)
    (ret : Ty := u32) : String × Sg × S :=
  (name, { typeParams := ps, params := [("p", .val, .ptr (block n a))], ret := .owned u32 },
    .var "r" ret (.assign (loc "r") (.call { callee := .fn g, types } [.val (.copy (loc "p"))] [] [] []) zero))
/-- The same where the body hands out the block's bytes. -/
def lends (name : String) (ps : List TyParam) (n a : Ty) : String × Sg × S :=
  onBlock name ps n a "bytes" [n, a] (.tuple [.ptr u8])
def lendAny : String × Sg × S := lends "lend" [constParam "N"] N (lit 16)

/-- `Any<|S: Walk| u32>` and `Any<|S| u32>`. -/
def walking : Ty := any1 ["Walk"] u32
def anything : Ty := any1 [] u32

/-- `Any<|S| Any<|R| (Keep<(S, R)>, Keep<(S, S)>)>>` -/
def nested : Ty :=
  let outer : Ty := .param (anyBinder 1 0)
  .any [([], false)] [] (any1 [] (.tuple [keep (.tuple [outer, B 0]), keep (.tuple [outer, outer])]))

/-- `fn need<T>() -> u32 { 0 }` -/
def need : String × Sg × S := fn "need" [tyParam "T"] zero
/-- `hide t behind Walk; 0`, which passes the member table of `t: Walk`. -/
def picks (t : Ty) : S := hide "v" walking t [walkEv t] zero

/-- `trait Step { fn step<K>() -> u32 { Self::step::<Wrap<K>>() } }`, whose
default member calls itself at a larger type. -/
def stepTrait : TraitDecl :=
  { name := "Step", interface := .lam (.sort 1) boolTy
    members := [("step", { typeParams := [{ name := "K" }], params := [], ret := .owned u32 })]
    defaults := [("step", "step_default")] }
def self : Ty := .param "Self"
def stepDefault : String × Sg × S :=
  fn "step_default" [{ name := "Self", bounds := ["Step"], maybeLinear := true }, tyParam "K"]
    (tail { callee := .member "Step" [self] "step", types := [wrap K], evidence := [.bound self 0 []] })
def stepImpl (members : List (String × String) := []) : Impl :=
  { name := "step_u8", ty := u8, trait := "Step", witness := star, members }

/-- Opens the trait value `v` as `S` around `body`, which leaves a `u32` in
`n`: `let n = open v { <r> }; drop(v); n`. -/
def opened (A : Ty) (r : RVal KTm KTy) : S :=
  .var "n" u32 (.openAny (loc "v") A ["S"] [] (.assign (loc "n") r (.pack (loc "v") [] (.ret (.copy (loc "n")) []))))
def hiddenS : Ty := .param "S"
def callGo (g : String) (types : List Ty) (evidence : List Ev := []) : RVal KTm KTy :=
  .call { callee := .fn g, types, evidence } [] [] [] []
def callWalk (t k : Ty) : RVal KTm KTy :=
  .call { callee := .member "Walk" [t] "walk", types := [k], evidence := [walkEv t] } [] [] [] []

/-- `struct Held<T: Walk, K> { v: T, p: Ptr<K> }`, which implements `Drop`. -/
def heldDecl : StructDecl :=
  { name := "Held", typeParams := [walker, tyParam "K"], fields := [("v", T), ("p", .ptr K)], drop := some "held_drop" }
def held (t k : Ty) (e : Ev) : Ty := .named "Held" [t, k] [] [e]
/-- `impl<T: Walk, K> Drop for Held<T, K> { fn drop(&mut self) { <s> } }`,
where `s` is a call. -/
def heldDrop (r : RVal KTm KTy) : String × Sg × S :=
  ("held_drop",
   { typeParams := [walker, tyParam "K"], params := [("self", .mut, held T K (walkEv T))], ret := .owned (.tuple [])
     dropDef := true },
   .var "n" u32 (.assign (loc "n") r (.ret (.const .unit) [])))
/-- `Any<|S: Walk| Held<S, T>>` -/
def anyHeld : Ty := .any [([("Walk", [], [])], false)] [] (held (B 0) T (walkEv (B 0)))
/-- `fn end_held<T>(k: Any<|S: Walk| Held<S, T>>) -> u32 { drop(k); 0 }` -/
def endHeld : String × Sg × S :=
  ("end_held", { typeParams := [tyParam "T"], params := [("k", .val, anyHeld)], ret := .owned u32 },
   ends "k" anyHeld zero)
/-- `fn make<T>() -> u32 { let p = end_held::<T>; 0 }` -/
def makeHeld : String × Sg × S :=
  fn "make" [tyParam "T"] (.var "p" (.fnPtr [.val] [anyHeld] u32)
    (.assign (loc "p") (.use (.fnAddr "end_held" [T] [])) zero))

/-- `impl<T: Walk, const N: usize> Walk for [T; N]`, whose member each program
writes, and the evidence for `[t; 2]: Walk`. -/
def sized (t : Ty) : Ty := .array t (.param "N")
/-- `const N: usize` -/
def lengthN : TyParam := { name := "N", const := true }
def walkArray : Impl :=
  { name := "walk_array", typeParams := [walker, lengthN], ty := sized T
    trait := "Walk", witness := star, members := [("walk", "array_walk")] }
def two (t : Ty) : Ty := .array t (.lit 2)
def twoEv (t : Ty) : Ev := .impl "walk_array" [t, .const (.lit 2)] [] [walkEv t]
def arrayWalk (body : S) : String × Sg × S :=
  ("array_walk", { typeParams := [walker, lengthN, tyParam "K"], params := []
                   ret := .owned u32 }, body)
/-- `<[t; 2] as Walk>::walk::<k>()` as the result. -/
def walkTwo (t k : Ty) : S :=
  tail { callee := .member "Walk" [two t] "walk", types := [k], evidence := [twoEv t] }
/-- `trait Of { type Out; }` and
`trait Holds<A> { fn holds<F: Of<Out = A>>() -> u32; }`, implemented for `u8`
at every `A` by a function that calls `of::<F>()`, which needs a function at
`Wrap<F::Out>`. -/
def ofTrait : TraitDecl :=
  { name := "Of", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Out"] }
def ofIs (a : Ty) : TyParam := { name := "F", bounds := [{ trait := "Of", bindings := [("Out", a)] }] }
def holdsTrait : TraitDecl :=
  { name := "Holds", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["A"]
    members := [("holds", { typeParams := [ofIs (.param "A")], params := [], ret := .owned u32 })] }
def holdsImpl : Impl :=
  { name := "holds_u8", typeParams := [tyParam "A"], ty := u8, trait := "Holds", args := [.param "A"], witness := star
    members := [("holds", "u8_holds")] }
def holdsFn : String × Sg × S :=
  fn "u8_holds" [tyParam "A", ofIs (.param "A")] (go "of" [.param "F"] [.bound (.param "F") 0 []])
def ofFn : String × Sg × S :=
  let F : Ty := .param "F"
  fn "of" [{ name := "F", bounds := ["Of"] }] (go "need" [wrap (.assoc "Of" "Out" [F] [] [.bound F 0 []])])
/-- `trait Links<A> { fn links<G: Next<Out = A>, F: Next<Out = G>>() -> u32; }`,
implemented for `u8` at every `A` by a function that calls `next::<F>()`, which
needs a function at `Wrap<F::Out::Out>`. -/
def nextIs (name : String) (out : Ty) : TyParam :=
  { name, bounds := [{ trait := "Next", bindings := [("Out", out)] }] }
def linksTypes : List TyParam := [nextIs "G" (.param "A"), nextIs "F" (.param "G")]
def linksTrait : TraitDecl :=
  { name := "Links", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), params := ["A"]
    members := [("links", { typeParams := linksTypes, params := [], ret := .owned u32 })] }
def linksImpl : Impl :=
  { name := "links_u8", typeParams := [tyParam "A"], ty := u8, trait := "Links", args := [.param "A"], witness := star
    members := [("links", "u8_links")] }
def linksFn : String × Sg × S :=
  fn "u8_links" (tyParam "A" :: linksTypes) (go "next" [.param "F"] [.bound (.param "F") 0 []])
def nextFn : String × Sg × S :=
  let F : Ty := .param "F"
  let out := nextOut F (.bound F 0 [])
  fn "next" [{ name := "F", bounds := ["Next"] }] (go "need" [wrap (nextOut out (.bound out 0 []))])

/-- `impl<T> Of for Wrap<T> { type Out = Keep<T>; }` -/
def ofWrap : Impl :=
  { name := "of_wrap", typeParams := [tyParam "T"], ty := wrap T, trait := "Of", witness := star
    assocTys := [("Out", keep T)] }

def holding (a : Ty) : Ty := .any [([("Holds", [a], [])], false)] [] u32
def holdsEv (a : Ty) : Ev := .impl "holds_u8" [a] [] []

def cases : List Case := [
  -- calls
  { name := "a function that calls itself at the same type"
    fns := [fn "f" [tyParam "T"] (go "f" [T])] },
  { name := "a function that calls itself with its types swapped"
    fns := [fn "f" [tyParam "T", tyParam "K"] (go "f" [K, T])] },
  { name := "a function that calls itself at a larger type"
    fns := [fn "f" [tyParam "T"] (go "f" [wrap T])]
    refused := some "f" },
  { name := "two functions whose calls make a type larger in turn"
    fns := [fn "f" [tyParam "T"] (go "g" [T]), fn "g" [tyParam "T"] (go "f" [wrap T])]
    refused := some "g" },
  { name := "a type 128 deep", fns := [need], deep := some (127, 0, go "need" [T]) },
  { name := "a type 129 deep", fns := [need], deep := some (127, 0, go "need" [wrap T]), refused := some "deep_0" },
  { name := "a pointer to a type 128 deep", fns := [need], deep := some (127, 0, go "need" [.ptr T])
    refused := some "deep_0" },
  { name := "an array of a type 128 deep", fns := [need], deep := some (127, 0, go "need" [.array T (.lit 2)])
    refused := some "deep_0" },
  { name := "a tuple with a type 128 deep", fns := [need], deep := some (127, 0, go "need" [.tuple [u8, T]])
    refused := some "deep_0" },
  { name := "a function pointer that takes a type 128 deep", fns := [need]
    deep := some (127, 0, go "need" [.fnPtr [.val] [T] u8]), refused := some "deep_0" },
  { name := "a function pointer that returns a type 128 deep", fns := [need]
    deep := some (127, 0, go "need" [.fnPtr [.val] [u8] T]), refused := some "deep_0" },
  { name := "a trait value type with a body 128 deep", fns := [need]
    deep := some (127, 0, go "need" [any1 [] T]), refused := some "deep_0" },
  { name := "a trait value type whose bound names a type 128 deep", fns := [need]
    deep := some (127, 0, go "need" [.any [([("Mix", [T], [])], false)] [] u8]), refused := some "deep_0" },
  { name := "the address of a function at a larger type"
    fns := [fn "f" [tyParam "T"] (.var "p" (.fnPtr [] [] u32)
      (.assign (loc "p") (.use (.fnAddr "f" [wrap T] [])) zero))]
    refused := some "f" },
  { name := "an accessor called at a larger type"
    fns := [("f", { typeParams := [tyParam "T"], params := [("x", .shr, u32)], ret := .places [(false, u32)] },
      .holdCall "h" { callee := .fn "f", types := [wrap T] } [.shr (loc "x")] [] [] [] <|
      .release "h" [] <| .retPlaces [loc "x"] [])]
    refused := some "f" },
  -- trait members
  { name := "a member that wraps its argument and steps into its receiver"
    fns := [wrapWalk (walk T (wrap K))], deep := some (60, 67, walk T K) },
  { name := "a member whose argument ends up too deep"
    fns := [wrapWalk (walk T (wrap K))], deep := some (60, 68, walk T K), refused := some "wrap_walk" },
  { name := "a member that calls itself on a larger receiver"
    fns := [wrapWalk (walk (wrap (wrap T)) K)], refused := some "wrap_walk" },
  { name := "a member whose growing call goes through its bound"
    fns := [wrapWalk (walk T (wrap (wrap K)))] },
  { name := "a default member that grows, inherited"
    traits := [stepTrait], impls := [stepImpl], fns := [stepDefault], refused := some "step_default" },
  { name := "a default member that grows, with no implementation"
    traits := [stepTrait], fns := [stepDefault] },
  { name := "a default member that grows, replaced by the implementation"
    traits := [stepTrait], impls := [stepImpl [("step", "u8_step")]]
    fns := [stepDefault, fn "u8_step" [tyParam "K"] zero] },
  -- associated types
  { name := "the next type of an unknown type"
    fns := [fn "f" [nexter] (go "f" [nextOut T (.bound T 0 [])] [.bound (nextOut T (.bound T 0 [])) 0 []])] },
  { name := "the next type where it grows"
    fns := [fn "f" [nexter] (go "f" [nextOut T (.bound T 0 [])] [.bound (nextOut T (.bound T 0 [])) 0 []])]
    main := go "f" [wrap u8] [nextWrap u8], refused := some "f" },
  { name := "the next type where it stays the same"
    fns := [fn "f" [nexter] (go "f" [nextOut T (.bound T 0 [])] [.bound (nextOut T (.bound T 0 [])) 0 []])]
    main := go "f" [u8] [.impl "next_u8" [] [] []] },
  -- `drop`
  { name := "a drop that needs a larger type and ends"
    fns := [keepDrop "need" [wrap (keep T)], endKeep (keep T), need] },
  { name := "a value whose drop leads to a larger value of its type"
    fns := [keepDrop "make" [keep T], endKeep (keep T),
      fn "make" [tyParam "T"] (.var "p" (.fnPtr [.val] [keep T] u32)
        (.assign (loc "p") (.use (.fnAddr "end_keep" [T] [])) zero))]
    refused := some "keep_drop" },
  { name := "a drop that grows, of a part of a value"
    fns := [keepDrop "make" [keep T], endKeep (.tuple [u8, .array (wrap (keep T)) (.lit 3)]),
      fn "make" [tyParam "T"] (.var "p" (.fnPtr [.val] [.tuple [u8, .array (wrap (keep T)) (.lit 3)]] u32)
        (.assign (loc "p") (.use (.fnAddr "end_keep" [T] [])) zero))]
    refused := some "keep_drop" },
  { name := "a drop that grows, of a type that is only pointed to"
    fns := [keepDrop "make" [keep T], endKeep (.tuple [.ptr (keep T), keep u8]),
      fn "make" [tyParam "T"] (.var "p" (.fnPtr [.val] [.tuple [.ptr (keep T), keep u8]] u32)
        (.assign (loc "p") (.use (.fnAddr "end_keep" [T] [])) zero))] },
  -- arrays
  { name := "a member for arrays of every length that steps into its elements"
    fns := [arrayWalk (walk T K)], impls := [walkArray], main := walkTwo (wrap u8) u8 },
  { name := "a member for arrays of every length that calls itself at a larger element"
    fns := [arrayWalk (walkTwo (wrap T) K)], impls := [walkArray], main := walkTwo u8 u8
    refused := some "array_walk" },
  -- trait values
  { name := "a trait value whose members make it at the same type", lowered := false
    fns := [closedFn "f" [walker] (picks T), closedWalk (go "f" [wrap T] [walkEv (wrap T)])]
    main := go "f" [wrap u8] [walkEv (wrap u8)] },
  { name := "a trait value whose members make it at a larger type"
    fns := [closedFn "f" [walker] (picks T), closedWalk (go "f" [wrap (wrap T)] [walkEv (wrap (wrap T))])]
    refused := some "wrap_walk" },
  { name := "a member table for a type 128 deep"
    fns := [wrapWalk zero], deep := some (127, 0, picks T) },
  { name := "a member table for a type 129 deep"
    fns := [wrapWalk zero], deep := some (127, 0, picks (wrap T)), refused := some "deep_0" },
  { name := "a member of a trait value whose own type grows"
    fns := [wrapWalk (walk (wrap T) (wrap K))], main := picks (wrap u8), refused := some "wrap_walk" },
  { name := "a type record whose drop makes a larger one"
    fns := [closedFn "f" [tyParam "T"] (hide "v" anything T [] zero), closedDrop "f" [keep (keep T)]]
    main := go "f" [keep u8], refused := some "keep_drop" },
  { name := "a trait value opened at a new type each time"
    fns := [fn "f" [tyParam "T"] (hide "v" anything u8 [] <| opened anything (callGo "f" [wrap hiddenS]))]
    main := go "f" [u8] },
  { name := "a trait value opened around a growing type"
    fns := [fn "f" [tyParam "T"] (hide "v" anything u8 [] <| opened anything (callGo "f" [.tuple [hiddenS, T]]))]
    refused := some "f" },
  { name := "a member with its own type called through a trait value", lowered := false
    fns := [wrapWalk zero, fn "f" [tyParam "K"] (hide "v" walking u8 [walkEv u8] <| opened walking (callWalk hiddenS (wrap K)))]
    deep := some (0, 126, go "f" [K]) },
  { name := "a member called through a trait value at a type 129 deep"
    fns := [wrapWalk zero, fn "f" [tyParam "K"] (hide "v" walking u8 [walkEv u8] <| opened walking (callWalk hiddenS (wrap K)))]
    deep := some (0, 127, go "f" [K]), refused := some "f" },
  { name := "a member called through a trait value with a record that grows"
    fns := [wrapWalk zero, keepDrop "f" [keep T],
      fn "f" [tyParam "K"] (hide "v" walking u8 [walkEv u8] <| opened walking (callWalk hiddenS (keep (keep K))))]
    refused := some "f" },
  { name := "a member called through a bound with a record that would grow"
    fns := [wrapWalk zero, keepDrop "need" [T], need,
      fn "f" [walker, tyParam "K"] (walk T (keep (keep K)))]
    main := go "f" [u8, u8] [walkEv u8] },
  { name := "a member called at a type that a trait value hides"
    fns := [wrapWalk zero, keepDrop "f" [keep T],
      fn "g" [walker, tyParam "K"] (walk T (keep (keep K))),
      fn "f" [tyParam "K"] (hide "v" walking u8 [walkEv u8] <| opened walking (callGo "g" [hiddenS, K] [walkEv hiddenS]))]
    refused := some "g" },
  { name := "a member called where a value that a trait value hides ends"
    structs := [heldDecl]
    fns := [wrapWalk zero, keepDrop "make" [T], makeHeld, heldDrop (callWalk T (keep (keep K))), endHeld]
    refused := some "held_drop" },
  { name := "a member's own type whose bound says what its associated type is"
    traits := [ofTrait, holdsTrait], impls := [holdsImpl], fns := [need, holdsFn, ofFn]
    deep := some (0, 127, hide "v" (holding u8) u8 [holdsEv u8] <| hide "w" (holding K) u8 [holdsEv K] zero)
    refused := some "of" },
  { name := "a member's own type whose bound gives a type 127 deep", lowered := false
    traits := [ofTrait, holdsTrait], impls := [holdsImpl], fns := [need, holdsFn, ofFn]
    deep := some (0, 126, hide "v" (holding u8) u8 [holdsEv u8] <| hide "w" (holding K) u8 [holdsEv K] zero) },
  { name := "a member's own type whose associated type is another one of its types"
    traits := [linksTrait], impls := [linksImpl], fns := [need, linksFn, nextFn]
    deep := some (0, 127, hide "v" (.any [([("Links", [K], [])], false)] [] u32) u8 [.impl "links_u8" [K] [] []] zero)
    refused := some "next" },
  { name := "a trait value whose hidden type has an associated type with a drop that grows"
    traits := [ofTrait], impls := [ofWrap]
    fns := [closedFn "f" [tyParam "T"] (hide "v" (any1 ["Of"] u32) (wrap T) [.impl "of_wrap" [T] [] []] zero),
      closedDrop "f" [keep T]]
    main := go "f" [u8], refused := some "f" },
  { name := "a trait value inside another, whose hidden types differ"
    fns := [keepDrop "need" [T], need, endKeep nested] },
  { name := "a mem block of any size lent, at a size that has bytes"
    structs := [blockDecl], prims := [blockStep]
    fns := [lendAny, onBlock "f" [] (lit 64) (lit 16) "lend" [lit 64]] },
  { name := "a mem block of any size lent, at a size of no bytes"
    structs := [blockDecl], prims := [blockStep]
    fns := [lendAny, onBlock "f" [] (lit 0) (lit 16) "lend" [lit 0]]
    refused := some "lend" },
  { name := "a mem block of no bytes lent where nothing runs"
    structs := [blockDecl], prims := [blockStep]
    fns := [lends "f" [] (lit 0) (lit 16)]
    refused := some "f" },
  { name := "a mem block of no bytes lent at any alignment"
    structs := [blockDecl], prims := [blockStep]
    fns := [lends "f" [constParam "A"] (lit 0) (.const (.param "A"))]
    refused := some "f" },
  { name := "a mem block lent whose alignment is no power of two"
    structs := [blockDecl], prims := [blockStep]
    fns := [lends "f" [constParam "N"] N (lit 100)]
    refused := some "f" },
  { name := "a mem block lent at the largest alignment"
    structs := [blockDecl], prims := [blockStep]
    fns := [lends "f" [] (lit 64) (lit (2 ^ 28))] },
  { name := "a mem block lent at more than the largest alignment"
    structs := [blockDecl], prims := [blockStep]
    fns := [lends "f" [] (lit 64) (lit (2 ^ 29))]
    refused := some "f" }]

/-- Each case as a program whose `main` returns `u32`. -/
def program (P : Program) (t : Case) : Program :=
  let P := TraitValueLitmus.withTraitValues P
  let (deep, main) := match t.deep with
    | none => ([], t.main)
    | some (n, k, last) =>
      let fns := deepFns n k last
      (fns, go s!"deep_{fns.length - 1}" [u8, u8] [walkEv u8])
  let own := t.fns ++ deep ++ [fn "u8_walk" [tyParam "K"] zero, fn "main" [] main]
  let known := fun (f : String) => own.any (·.1 == f)
  let more := [wrapWalk zero, keepDrop "need_any" [T], fn "need_any" [tyParam "T"] zero].filter (!known ·.1)
  let own := own ++ more
  { P with
    structs := P.structs ++ [wrapDecl,
      -- a destructor bounds nothing `Closed` that its type does not
      { keepDecl with closed := if t.fns.any (fun (f, sig, _) => f == "keep_drop" && !sig.closed.isEmpty)
          then ["T"] else [] }] ++ t.structs
    traits := P.traits ++ [walkTrait, nextTrait] ++ t.traits
    impls := P.impls ++ (walkImpls.map fun i =>
      -- an implementation bounds `Closed` what its member does
      if i.members.any (fun (_, f) => f == "wrap_walk")
          && own.any (fun (f, sig, _) => f == "wrap_walk" && !sig.closed.isEmpty)
      then { i with closed := ["T"] } else i) ++ nextImpls ++ t.impls
    fns := P.fns ++ t.prims ++ own.map (fun f => (f.1, f.2.1))
    bodies := P.bodies ++ own.map (fun f => (f.1, f.2.2)) }

def Case.title (t : Case) : String := s!"instances, {t.name}"

def programs (base : Program) : List (String × Program) :=
  cases.map fun t => (t.title, program base t)

/-- The accepted programs that erasure cannot lower yet. -/
def onlyChecked : List String :=
  cases.filterMap fun t => if t.lowered then none else some t.title

end Proverb.CoreSpec.Kernel.InstanceLitmus
