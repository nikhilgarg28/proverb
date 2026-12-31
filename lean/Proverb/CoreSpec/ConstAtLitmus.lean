import Proverb.CoreSpec.ValueParamLitmus
import Proverb.CoreSpec.ConstOrder

/-!
# Lengths that a constant gives (`core.syntax.const.arg`, `core.check.const.order`)

```
const FOUR: usize = 4;
const SIZE<T>: usize = size_of::<T>();
trait Cipher { const BLOCK: usize; }
impl Cipher for Aes { const BLOCK: usize = 4; }

struct Four { b: [u8; FOUR] }
struct Pad<T> { b: [u8; SIZE::<T>] }
struct Block<C: Cipher> { b: [u8; C::BLOCK] }
```

A constant is a logical term over its parameters, and a function that
computes it and promises that term. The table `constValues` has its value at
arguments that are known.
-/
namespace Proverb.CoreSpec.Kernel.ConstAtLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (usize let_ unit)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int call T)
open Proverb.CoreSpec.Kernel.ConstParamLitmus (ret loc_ bytes)

def word : KTm := intTy 64 false
def number (P : Program) (n : Nat) : KTm := (logic P).const (.int n 64 false true)
/-- The snapshot of `size_of::<T>()`, over the layout of the parameter `T`. -/
def sizeOfT : KTm := (primValue (.mem .sizeOf) ["T"] [] usize []).getD star

/-- The constant `g` at `ts`. -/
def at_ (g : String) (ts : List Ty := []) (es : List Ev := []) : ConstAt KTm KTy := .mk g ts es
def len (k : ConstAt KTm KTy) : Len KTm KTy := .named k

/-- A constant and the function that computes it, with `body`. -/
structure Def where
  name : String
  typeParams : List TyParam := []
  value : Program → KTm
  body : S

def Def.decl (P : Program) (d : Def) : ConstDecl :=
  { name := d.name, typeParams := d.typeParams, type := usize, value := d.value P, fn := s!"{d.name}$value" }
def Def.sig (P : Program) (d : Def) : KernelLitmus.Sig :=
  { typeParams := d.typeParams, params := [], ret := .owned usize, gives := [("same", .ty (eq word (v "result") (d.value P)))] }

/-- `{ n }` -/
def plain (P : Program) (n : Nat) : S := .ret (.const (.int n 64 false true)) [.term (refl word (number P n))]
def sizeOfSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T", maybeLinear := true }], params := [], ret := .owned usize, intrinsic := some (.mem .sizeOf) }
/-- `{ let n = size_of::<A>(); n }`, whose value is `value`. -/
def sized (A : Ty) (value : KTm) : S :=
  let_ "n" usize (call "size_of" [A] []) <| .ret (.copy (loc "n")) [.term (refl word value)]

def four (P : Program) : Def := { name := "FOUR", value := (number · 4), body := plain P 4 }
/-- `const SIZE<T>: usize = size_of::<T>();` -/
def size : Def := { name := "SIZE", typeParams := [{ name := "T" }], value := fun _ => sizeOfT, body := sized T sizeOfT }

/-- `trait Cipher { const BLOCK: usize; }`, whose dictionary is the constant,
with the member that computes it. -/
def cipher : TraitDecl :=
  { name := "Cipher", interface := .lam (.sort 1) word
    members := [("block", { params := [], ret := .owned usize
                            gives := [("same", .ty (eq word (v "result") (v (dictName "Self" "Cipher"))))] })] }
def C : TyParam := { name := "C", bounds := ["Cipher"] }
def onC : Ev := .bound (.param "C") 0 []
def block : Def :=
  { name := "BLOCK", typeParams := [C], value := fun _ => v (dictName "C" "Cipher")
    body := let_ "n" usize (.call { callee := .member "Cipher" [.param "C"] "block", evidence := [onC] } [] [] ["same"] []) <|
      .ret (.copy (loc "n")) [.term (v "same")] }

def aes : Ty := .named "Aes" [] [] []
def aesEv : Ev := .impl "cipher_aes" [] [] []
/-- `impl Cipher for Aes { const BLOCK: usize = <value>; }`, computed by `aes_block`. -/
def cipherAes (value : KTm) : Impl :=
  { name := "cipher_aes", ty := aes, trait := "Cipher", witness := value, members := [("block", "aes_block")] }
def aesBlock (value : KTm) (body : S) : String × KernelLitmus.Sig × Option S :=
  ("aes_block", { params := [], ret := .owned usize, gives := [("same", .ty (eq word (v "result") value))] }, some body)

/-- `struct Wide {}`, with an implementation of its own. -/
def wide : Ty := .named "Wide" [] [] []
def wideStruct : StructDecl := { name := "Wide", fields := [], phantom := true, copy := true, plain := true }
def wideEv : Ev := .impl "cipher_wide" [] [] []
def cipherWide (value : KTm) : Impl :=
  { cipherAes value with name := "cipher_wide", ty := wide, members := [("block", "wide_block")] }
def wideBlock (value : KTm) (body : S) : String × KernelLitmus.Sig × Option S :=
  ("wide_block", (aesBlock value body).2)

def field (n : Len KTm KTy) : List (String × Ty) := [("b", bytes n)]
def fourStruct : StructDecl := { name := "Four", fields := field (len (at_ "FOUR")), plain := true }
/-- `struct Pad<T> { b: [u8; SIZE::<T>] }` -/
def padStruct : StructDecl := { name := "Pad", typeParams := [{ name := "T" }], fields := field (len (at_ "SIZE" [T])), plain := true }
def pad (t : Ty) : Ty := .named "Pad" [t] [] []
/-- `struct Block<C: Cipher> { next: Ptr<Block<C>>, b: [u8; C::BLOCK] }` -/
def blockStruct : StructDecl :=
  { name := "Block", typeParams := [C]
    fields := ("next", .ptr (.named "Block" [.param "C"] [] [onC])) :: field (len (at_ "BLOCK" [.param "C"] [onC])), plain := true }
def blockOf (t : Ty) (e : Ev) : Ty := .named "Block" [t] [] [e]

/-- `Any<|S: Cipher| Block<S>>` -/
def anyBlock : Ty :=
  let S : Ty := .param (anyBinder 0 0)
  .any [([("Cipher", [], [])], false)] [] (blockOf S (.bound S 0 []))
/-- `Any<|S: Flag| u8>`, and `fn reveal(a: Any<|S: Flag| u8>) -> usize { size_of::<<S as Flag>::Out>() }`. -/
def anyFlag : Ty := .any [([("Flag", [], [])], false)] [] u8
def reveal : String × KernelLitmus.Sig × Option S :=
  ("reveal", { params := [("a", .val, anyFlag)], ret := .owned usize },
    some <| .openAny (loc "a") anyFlag ["S"] [] <|
      let_ "n" usize (call "size_of" [.assoc "Flag" "Out" [.param "S"] [] [.bound (.param "S") 0 []]] []) <|
      .pack (loc "a") [] <| .ret (.copy (loc "n")) [])
/-- `impl Flag for Aes { type Out = <out>; }` -/
def flagAes (out : Ty) : Impl :=
  { name := "flag_aes", ty := aes, trait := "Flag", witness := star, assocTys := [("Out", out)], members := [("get", "aes_get")] }
def aes_get : String × KernelLitmus.Sig × Option S :=
  ("aes_get", { params := [("x", .shr, aes)], ret := .owned .bool }, some (retBool true))

/-! ```
trait Step { type Next: Flag; }
trait Law { proof fn law(); }

struct Again<T: Flag> { b: [u8; SIZE::<T::Out>] }
struct Hold<T: Step> {}
impl<T: Step> Flag for Hold<T> { type Out = Again<T::Next>; }
impl Step for Aes { type Next = Hold<Aes>; }
```

`Again<Hold<Aes>>` needs its own size, though no declaration does at unknown
types. -/
def step : TraitDecl :=
  { name := "Step", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Next"]
    assocBounds := [("Next", { trait := "Flag" })], members := [] }
def law : TraitDecl :=
  { name := "Law", interface := .lam (.sort 1) boolTy
    members := [("law", { params := [], ret := .owned unit, erased := true })] }
def onFlag (x : String) : TyParam := { name := x, bounds := ["Flag"] }
def onStep : TyParam := { name := "T", bounds := ["Step"] }
def boundT : Ev := .bound T 0 []
def again (t : Ty) (e : Ev) : Ty := .named "Again" [t] [] [e]
def hold (t : Ty) (e : Ev) : Ty := .named "Hold" [t] [] [e]
def aesStep : Ev := .impl "step_aes" [] [] []
def holdFlag (t : Ty) (e : Ev) : Ev := .impl "flag_hold" [t] [] [e]
def againStruct : StructDecl :=
  { name := "Again", typeParams := [onFlag "T"], plain := true
    fields := field (len (at_ "SIZE" [.assoc "Flag" "Out" [T] [] [boundT]])) }
def holdStruct : StructDecl := { name := "Hold", typeParams := [onStep], fields := [], phantom := true, plain := true }
def nextOfT : Ty := .assoc "Step" "Next" [T] [] [boundT]
def flagHold : Impl :=
  { name := "flag_hold", typeParams := [onStep], ty := hold T boundT, trait := "Flag", witness := star
    assocTys := [("Out", again nextOfT (.bound nextOfT 0 []))], members := [("get", "hold_get")] }
def hold_get : String × KernelLitmus.Sig × Option S :=
  ("hold_get", { typeParams := [onStep], params := [("x", .shr, hold T boundT)], ret := .owned .bool }, some (retBool true))
def stepAes : Impl :=
  { name := "step_aes", ty := aes, trait := "Step", witness := star, members := []
    assocTys := [("Next", hold aes aesStep)], assocEvidence := [("Next", [holdFlag aes aesStep])] }
/-- `proof fn note<T>() {}` -/
def note : String × KernelLitmus.Sig × Option S :=
  ("note", { typeParams := [{ name := "T" }], params := [], ret := .owned unit, erased := true }, some (.ret (.const .unit) []))
/-- `g::<T>(); s` -/
def then_ (g : String) (T : Ty) (es : List Ev) (s : S) : S :=
  let_ "u" unit (.call { callee := .fn g, types := [T], evidence := es } [] [] [] []) s
def noted (T : Ty) : S := then_ "note" T [] (.ret (.const .unit) [])
/-- `proof fn facts<T: Flag>() { note::<Again<T>>() }` -/
def facts : String × KernelLitmus.Sig × Option S :=
  ("facts", { typeParams := [onFlag "T"], params := [], ret := .owned unit, erased := true }, some (noted (again T boundT)))
/-- `impl<T: Step> Law for Hold<T> { proof fn law() { facts::<Hold<T>>() } }` -/
def lawHold : Impl :=
  { name := "law_hold", typeParams := [onStep], ty := hold T boundT, trait := "Law", witness := star, members := [("law", "hold_law")] }
def hold_law : String × KernelLitmus.Sig × Option S :=
  ("hold_law", { typeParams := [onStep], params := [], ret := .owned unit, erased := true },
    some (then_ "facts" (hold T boundT) [holdFlag T boundT] (.ret (.const .unit) [])))
/-- `fn stop(b: &bool) -> !`, an abort -/
def stop : String × KernelLitmus.Sig × Option S :=
  ("stop", { params := [("_", .shr, .bool)], ret := .owned .never, intrinsic := some .abort }, none)
/-- `trait Halt { fn halt(b: &bool) -> !; }` -/
def halt : TraitDecl :=
  { name := "Halt", interface := .lam (.sort 1) boolTy
    members := [("halt", { params := [("_", .shr, .bool)], ret := .owned .never })] }
def haltAes : Impl := { name := "halt_aes", ty := aes, trait := "Halt", witness := star, members := [("halt", "stop")] }
/-- `{ let b = true; match f(&b) {} }` -/
def stops (f : Target KTm KTy) : S :=
  let_ "b" .bool (.use (.const (.bool true))) <| .var "s" .never <|
    .assign (loc "s") (.call f [.shr (loc "b")] [] [] []) <| .case (.move (loc "s")) "stopped" []
/-- `Any<|S: Flag<Out = Whole>| Again<S>>`, a field of `Whole` -/
def anyWhole : Ty :=
  let S : Ty := .param (anyBinder 0 0)
  .any [([("Flag", [], [("Out", .named "Whole" [] [] [])])], {})] [] (again S (.bound S 0 []))
/-- `impl<T> Grow for Tag<T> { type Next = Tag<(T,)>; }` -/
def grow : TraitDecl :=
  { name := "Grow", interface := .lam (.sort 1) (.lam (.sort 1) boolTy), assocs := ["Next"]
    assocBounds := [("Next", { trait := "Grow" })], members := [] }
def tag (t : Ty) : Ty := .named "Tag" [t] [] []
def tagStruct : StructDecl := { name := "Tag", typeParams := [{ name := "T" }], fields := [], phantom := true, plain := true }
def growTag : Impl :=
  { name := "grow_tag", typeParams := [{ name := "T" }], ty := tag T, trait := "Grow", witness := star, members := []
    assocTys := [("Next", tag (.tuple [T] []))], assocEvidence := [("Next", [.impl "grow_tag" [.tuple [T] []] [] []])] }
def anyGrow : Ty := .any [([("Grow", [], [])], {})] [] u8

structure Case where
  name : String
  body : S := ret 1
  expect : String := "ok"
  constants : List Def := []
  values : List (ConstAt KTm KTy × Nat) := []
  structs : List StructDecl := []
  traits : List TraitDecl := []
  impls : List Impl := []
  fns : List (String × KernelLitmus.Sig × Option S) := []
  /-- The type of `main`'s result. -/
  result : Ty := u8

def Case.program (P : Program) (t : Case) : Program :=
  let fns := ("size_of", sizeOfSig, none) :: t.constants.map (fun d => (d.decl P |>.fn, d.sig P, some d.body)) ++ t.fns
  let Q := traitProgram P
    { name := t.name, body := t.body, expect := t.expect, traits := cipher :: t.traits
      structs := { name := "Aes", fields := [], phantom := true, copy := true, plain := true } :: t.structs
      impls := flagImpl :: t.impls, sig := { params := [], ret := .owned t.result }
      fns := ("pair_get", pairGetSig) :: fns.map fun f => (f.1, f.2.1)
      bodies := ("pair_get", pairGetBody) :: fns.filterMap fun f => f.2.2.map (f.1, ·) }
  { Q with
    constants := t.constants.map (·.decl P)
    constValues := t.values.map fun (k, n) => { const := k, value := .const (.int n 64 false true) } }

/-- `let b = [0; n]; let x = <t> { b }; 1` -/
def make (t : Ty) (n : Nat) (more : List (String × Operand KTm KTy) := []) : S :=
  let_ "b" (bytes (.lit n)) (.repeated (int 0 8 false) (.lit n)) <|
  let_ "x" t (.struct t (more ++ [("b", .copy (loc "b"))]) []) <| ret 1

def cases (P : Program) : List Case :=
  let n4 := number P 4
  let known := cipherAes n4
  let aesFour := aesBlock n4 (plain P 4)
  let atAes := at_ "BLOCK" [aes] [aesEv]
  let atWide := at_ "BLOCK" [wide] [wideEv]
  -- `{ size_of::<A>(); 4 }`
  let after (A : Ty) : S := let_ "m" usize (call "size_of" [A] []) (plain P 4)
  -- `{ reveal(Any(1u8)); 4 }`, which hides `A`
  let hide (A : Ty) (i : String) : S :=
    let_ "a" anyFlag (.anyMk anyFlag [A] [] [.impl i [] [] []] (int 1 8 false)) <|
    let_ "m" usize (call "reveal" [] [.val (.copy (loc "a"))]) <| plain P 4
  let ptrAes : Ev := .impl "cipher_ptr_aes" [] [] []
  let ptrWide : Ev := .impl "cipher_ptr_wide" [] [] []
  let u32Size := at_ "SIZE" [u32]
  -- `Again<Hold<Aes>>` can be written, and is nowhere
  let circular (t : Case) : Case := { t with
    constants := [size], structs := [againStruct, holdStruct], traits := step :: t.traits
    impls := flagHold :: stepAes :: t.impls, fns := hold_get :: note :: t.fns }
  let endless : S := .loop "l" [] [] [] [] [("no", .ty (c "False"))] (.continue "l" []) <|
    .ret (.const (.int 5 64 false true)) [.term (apps (c "False.elim" [0]) [eq word (number P 5) n4, v "no"])]
  let whole : List StructDecl := [againStruct, { name := "Whole", fields := [("a", anyWhole)] }]
  [{ name := "a length that a constant gives", constants := [four P], values := [(at_ "FOUR", 4)]
     structs := [fourStruct], body := make (.named "Four" [] [] []) 4 },
   -- `#[repr(align(FOUR))] struct Aligned { a: u8 }`
   { name := "a struct aligned to a constant", constants := [four P], values := [(at_ "FOUR", 4)]
     structs := [{ name := "Aligned", fields := [("a", u8)], plain := true, align := some (len (at_ "FOUR")) }]
     body := let_ "x" (.named "Aligned" [] [] []) (.struct (.named "Aligned" [] [] []) [("a", int 1 8 false)] []) <| ret 1 },
   { name := "an array of another length than the constant", constants := [four P], values := [(at_ "FOUR", 4)]
     structs := [fourStruct], body := make (.named "Four" [] [] []) 5, expect := "core.syntax.statements" },
   { name := "a constant with another value", constants := [four P], values := [(at_ "FOUR", 5)]
     expect := "core.check.const.value" },
   { name := "a length that a trait's constant gives", constants := [block], values := [(atAes, 4)]
     structs := [blockStruct], impls := [known], fns := [aesFour] },
   { name := "a length that a size gives", constants := [size], values := [(u32Size, 4)]
     structs := [padStruct], body := make (pad u32) 4 },
   { name := "a size of a struct whose length is a size", constants := [size], values := [(u32Size, 4), (at_ "SIZE" [pad u32], 4)]
     structs := [padStruct], body := make (pad (pad u32)) 4 },
   -- `impl Cipher for Aes { const BLOCK: usize = size_of::<Block<Aes>>(); }`
   { name := "a length that is the size of its own struct", constants := [block]
     structs := [blockStruct], impls := [cipherAes n4]
     fns := [aesBlock n4 (after (blockOf aes aesEv))], expect := "core.check.const.order" },
   { name := "a constant that promises more than the size of its own struct", constants := [block]
     structs := [blockStruct], impls := [cipherAes n4]
     fns := [aesBlock n4 (sized (blockOf aes aesEv) n4)], expect := "core.check.join" },
   -- `const FOUR: usize = { size_of::<Four>(); 4 };`
   { name := "a length that is the size of its struct", constants := [{ four P with body := after (.named "Four" [] [] []) }]
     structs := [fourStruct], expect := "core.check.const.order" },
   { name := "a length that asks for a pointer to its struct", values := [(at_ "FOUR", 4)]
     constants := [{ four P with body := after (.ptr (.named "Four" [] [] [])) }], structs := [fourStruct] },
   -- `const SIZE<T>: usize = { size_of::<Pad<T>>(); size_of::<T>() };`
   { name := "a length that is the size of its struct at a type parameter", structs := [padStruct]
     constants := [{ size with body := let_ "m" usize (call "size_of" [pad T] []) size.body }], expect := "core.check.const.order" },
   -- `const SIZE<T>: usize = { size_of::<Pad<Ptr<T>>>(); size_of::<T>() };`
   { name := "a length that needs itself at ever larger types", structs := [padStruct]
     constants := [{ size with body := let_ "m" usize (call "size_of" [pad (.ptr T)] []) size.body }], expect := "core.check.const.order" },
   -- the circle is in a function that the constant's calls
   { name := "a length that is the size of its struct through a call", structs := [fourStruct]
     constants := [{ four P with body := let_ "m" usize (call "measure" [.named "Four" [] [] []] []) (plain P 4) }]
     fns := [("measure", { typeParams := [{ name := "T" }], params := [], ret := .owned usize },
       some <| let_ "n" usize (call "size_of" [T] []) <| .ret (.copy (loc "n")) [])], expect := "core.check.const.order" },
   -- `impl Cipher for Aes { const BLOCK: usize = 4; }`, and `Wide`'s is `Aes`'s
   { name := "a trait's constant from another implementation's", constants := [block], values := [(atAes, 4), (atWide, 4)]
     structs := [blockStruct, wideStruct], impls := [known, cipherWide n4]
     fns := [aesFour, wideBlock n4 (after (blockOf aes aesEv))], body := .ret (int 1 8 false) [] },
   -- neither `Aes` nor `Wide` has a value at run time, and the sizes differ
   { name := "two lengths by types without values", constants := [block], values := [(atAes, 4), (atWide, 8)]
     structs := [blockStruct, wideStruct], impls := [known, cipherWide (number P 8)]
     fns := [aesFour, wideBlock (number P 8) (plain P 8)]
     body := let_ "m" usize (call "size_of" [blockOf aes aesEv] []) <| let_ "n" usize (call "size_of" [blockOf wide wideEv] []) <| .ret (.copy (loc "n")) []
     result := usize },
   -- pointers to them are the same address, and here a trait value holds the length:
   -- `struct Kept<C: Cipher> { v: Any<|S: Flag| (Ptr<S>, Block<C>)> }`
   { name := "two lengths by pointers to types without values, inside a trait value", constants := [block]
     values := [(at_ "BLOCK" [.ptr aes] [ptrAes], 4), (at_ "BLOCK" [.ptr wide] [ptrWide], 8)]
     structs := [blockStruct, wideStruct, { name := "Kept", typeParams := [C], fields :=
       [("v", .any [([("Flag", [], [])], false)] [] (.tuple [.ptr (.param (anyBinder 0 0)), blockOf (.param "C") onC]))] }]
     impls := [{ cipherAes n4 with name := "cipher_ptr_aes", ty := .ptr aes }, { cipherWide (number P 8) with name := "cipher_ptr_wide", ty := .ptr wide }]
     fns := [aesFour, wideBlock (number P 8) (plain P 8)], result := usize
     body := let_ "m" usize (call "size_of" [.named "Kept" [.ptr aes] [] [ptrAes]] []) <|
       let_ "n" usize (call "size_of" [.named "Kept" [.ptr wide] [] [ptrWide]] []) <| .ret (.copy (loc "n")) [] },
   -- `fn hides(b: Block<Aes>) { let a: Any<|S: Cipher| Block<S>> = Any(b); }`
   { name := "a trait value whose size depends on its hidden type", constants := [block], structs := [blockStruct]
     impls := [known], values := [(atAes, 4)]
     fns := [aesFour, ("hides", { params := [("b", .val, blockOf aes aesEv)], ret := .owned .bool },
       some (.var "a" anyBlock (.assign (loc "a") (.anyMk anyBlock [aes] [] [aesEv] (.move (loc "b"))) (retBool true))))]
     expect := "core.any.type" },
   { name := "two implementations whose constants need each other", constants := [block]
     structs := [blockStruct, wideStruct], impls := [cipherAes n4, cipherWide n4]
     fns := [aesBlock n4 (after (blockOf wide wideEv)), wideBlock n4 (after (blockOf aes aesEv))]
     expect := "core.check.const.order" },
   -- `BLOCK`'s function hides a type in a trait value, whose reader asks for
   -- the size of `<S as Flag>::Out`, the length's own struct
   { name := "a length that is the size of its struct through a hidden type", constants := [block]
     structs := [blockStruct], impls := [cipherAes n4, flagAes (blockOf aes aesEv)]
     fns := [reveal, aes_get, aesBlock n4 (hide aes "flag_aes")], expect := "core.check.const.order" },
   -- it could run anything, so a constant's function may not open one
   { name := "a constant whose function opens a trait value", constants := [block], expect := "core.check.const.order"
     structs := [blockStruct], impls := [cipherAes n4, flagAes (blockOf aes aesEv)]
     fns := [reveal, aes_get, aesBlock n4 (hide pair "flag_pair")] },
   { name := "an implementation for a type at a constant", constants := [four P], values := [(at_ "FOUR", 4)]
     impls := [{ name := "flag_four", ty := bytes (len (at_ "FOUR")), trait := "Flag", witness := star
                 assocTys := [("Out", .bool)], members := [("get", "four_get")] }]
     fns := [("four_get", { params := [("x", .shr, bytes (len (at_ "FOUR")))], ret := .owned .bool }, some (retBool true))]
     expect := "core.check.impl.founded" },
   -- `impl<T> Flag for Pad<T> { type Out = [u8; SIZE::<<Pad<Ptr<T>> as Flag>::Out>]; }`
   { name := "an associated type whose constant needs it at a larger type", constants := [size], structs := [padStruct]
     impls := [{ name := "flag_growing", typeParams := [{ name := "T" }], ty := pad T, trait := "Flag", witness := star
                 assocTys := [("Out", bytes (len (at_ "SIZE" [.assoc "Flag" "Out" [pad (.ptr T)] [] [.impl "flag_growing" [.ptr T] [] []]])))]
                 members := [("get", "growing_get")] }]
     fns := [("growing_get", { typeParams := [{ name := "T" }], params := [("x", .shr, pad T)], ret := .owned .bool }, some (retBool true))]
     expect := "core.check.impl.founded.assoc" },
   circular { name := "types that need their own size only at arguments nobody writes" },
   -- `facts::<Hold<Aes>>()`
   circular { name := "a type that needs its own size in a proof function", fns := [facts]
              body := then_ "facts" (hold aes aesStep) [holdFlag aes aesStep] (ret 1), expect := "core.check.const.order" },
   -- `Any(1u8)`, which hides `Hold<Aes>`
   circular { name := "a type that needs its own size behind a trait value", expect := "core.check.const.order"
              body := let_ "a" anyFlag (.anyMk anyFlag [hold aes aesStep] [] [holdFlag aes aesStep] (int 1 8 false)) (ret 1) },
   -- `lawful::<Hold<Aes>>()`, for `fn lawful<T: Law>() {}`
   circular { name := "a type that needs its own size in a law", traits := [law], impls := [lawHold]
              fns := [facts, hold_law, ("lawful", { typeParams := [{ name := "T", bounds := ["Law"] }], params := [], ret := .owned unit }, some (.ret (.const .unit) []))]
              body := then_ "lawful" (hold aes aesStep) [.impl "law_hold" [aes] [] [aesStep]] (ret 1), expect := "core.check.const.order" },
   { name := "a trait value whose hidden type has the whole as its associated type", constants := [size], structs := whole
     expect := "core.check.const.order" },
   -- `const FOUR: usize = { loop {} };`
   { name := "a constant whose function loops", expect := "core.check.const.order"
     constants := [{ four P with body := endless }] },
   -- `const FOUR: usize = { let b = true; match stop(&b) {} };`
   { name := "a constant whose function aborts", expect := "core.check.const.order"
     constants := [{ four P with body := stops { callee := .fn "stop" } }]
     fns := [stop] },
   -- `const FOUR: usize = { let b = true; match <Aes as Halt>::halt(&b) {} };`
   { name := "a constant whose function aborts through a trait's member", expect := "core.check.const.order"
     constants := [{ four P with body := stops { callee := .member "Halt" [aes] "halt", evidence := [.impl "halt_aes" [] [] []] } }]
     traits := [halt], impls := [haltAes], fns := [stop] },
   { name := "a constant whose function calls itself", expect := "core.check.const.order"
     constants := [{ four P with body := let_ "m" usize (.call { callee := .fn "FOUR$value" } [] [] ["same"] []) (plain P 4) }] },
   { name := "a trait value whose associated types grow, beside a constant", constants := [four P], values := [(at_ "FOUR", 4)]
     structs := [tagStruct], traits := [grow], impls := [growTag]
     body := let_ "a" anyGrow (.anyMk anyGrow [tag u8] [] [.impl "grow_tag" [u8] [] []] (int 1 8 false)) (ret 1) }]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  (cases P).map fun t => (s!"constants as lengths, {t.name}", t.program P)

end Proverb.CoreSpec.Kernel.ConstAtLitmus
