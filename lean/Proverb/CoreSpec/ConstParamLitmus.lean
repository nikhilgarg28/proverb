import Proverb.CoreSpec.MemRunLitmus

/-!
# Const parameters (`core.check.const`, `gen.impl.const`)

```
struct Buf<const N: usize> { b: [u8; N] }
enum Maybe<const N: usize> { Some([u8; N]), None }
struct Own<T, const N: usize> { v: T, p: Ptr<u8> }     // with a `Drop`
struct Held<k: Nat> {}

fn fill<const N: usize>(x: u8) -> Buf<N> { Buf { b: [x; N] } }
fn size<const N: usize>(b: &Buf<N>) -> u8 { N as u8 }
fn held<const N: usize>() -> Held<N> { Held {} }

trait Sized { fn size(self: &Self) -> u8; }
impl<const N: usize> Sized for Buf<N> { size }
```

A const parameter is one of a declaration's parameters and its argument is a
number, so choosing an implementation, replacing parameters and compiling
once per argument are what they are for types. In proofs it is a number that
fits `usize`.
-/
namespace Proverb.CoreSpec.Kernel.ConstParamLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (usize unit memSig let_ op p_ un)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int call T dropSig)

def nat : KTm := c "Nat"

/-- `enum Maybe<T: ?Discard> { Some(T), None }` -/
def maybeDecl : EnumDecl :=
  { name := "Maybe", typeParams := [{ name := "T", maybeLinear := true }]
    variants := [("Some", [.param "T"]), ("None", [])], plain := true }

/-- `struct Held<k: Nat> {}`: linear, with no run-time part. It stands for
the `Fresh` the library's declarations give and take. -/
def heldDecl : StructDecl :=
  { name := "Held", indices := [("k", .ty (c "Nat"))], fields := [], linear := true, phantom := true }
def held (k : KTm) : Ty := .named "Held" [] [k] []

/-- `fn enter<T>(place: &mut T) -> (Ptr<u8>, Held<0>)` -/
def enterSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T" }], params := [("place", .mut, .param "T")]
    ret := .owned (.tuple [.ptr u8, held (.nat 0)]), intrinsic := some (.mem .enterInline) }
/-- `fn leave<T>(place: &mut T, h: Held<0>)` -/
def leaveSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T" }], params := [("place", .mut, .param "T"), ("h", .val, held (.nat 0))]
    ret := .owned unit, intrinsic := some (.mem .leaveInline) }

/-- `let b{x}: u8 = 0; let (p{x}, h{x}) = enter(&mut b{x}); rest`: a byte
that a pointer names. -/
def enter (x : String) (rest : S) : S :=
  let_ s!"b{x}" u8 (.use (int 0 8 false)) <|
  let_ s!"g{x}" (.tuple [.ptr u8, held (.nat 0)]) (call "enter" [u8] [.mut (loc s!"b{x}")]) <|
  .destruct (loc s!"g{x}") <|
  let_ s!"p{x}" (.ptr u8) (.use (.copy (.field (loc s!"g{x}") "0"))) <|
  let_ s!"h{x}" (held (.nat 0)) (.use (.move (.field (loc s!"g{x}") "1"))) rest
def leave (x : String) (rest : S) : S :=
  let_ s!"left{x}" unit (call "leave" [u8] [.mut (loc s!"b{x}"), .val (.move (loc s!"h{x}"))]) rest
/-- `let r = load(p{x}); rest` -/
def load (r x : String) (rest : S) : S :=
  let_ r u8 (.call { callee := .fn "load", types := [u8] } [p_ s!"p{x}"] [] [] []) rest

def constParam (n : String) : TyParam := { name := n, const := true }
def lit (n : Nat) : Ty := .const (.lit n)
def N : Ty := .const (.param "N")
def onN : List TyParam := [constParam "N"]
def bytes (n : Len) : Ty := .array u8 n
def lenN : Len := .param "N"

def buf (n : Ty) : Ty := .named "Buf" [n] [] []
def bufDecl : StructDecl :=
  { name := "Buf", typeParams := onN, fields := [("b", bytes lenN)], plain := true }

def maybeBuf (n : Ty) : Ty := .named "MaybeBuf" [n] [] []
def maybeBufDecl : EnumDecl :=
  { name := "MaybeBuf", typeParams := onN, variants := [("Some", [bytes lenN]), ("None", [])], plain := true }

def own (t n : Ty) : Ty := .named "Own" [t, n] [] []
def ownDecl : StructDecl :=
  { name := "Own", typeParams := [{ name := "T" }, constParam "N"], fields := [("v", T), ("p", .ptr u8)]
    drop := some "own_drop" }
/-- `struct Around<T> { o: Own<T, 9> }`, which has no `Drop` of its own. -/
def around (t : Ty) : Ty := .named "Around" [t] [] []
def aroundDecl : StructDecl :=
  { name := "Around", typeParams := [{ name := "T" }], fields := [("o", own T (lit 9))] }

/-- `struct Packed<T, const N: usize> { b: [u8; N], v: T }`, likewise. -/
def packed (t n : Ty) : Ty := .named "Packed" [t, n] [] []
def packedDecl : StructDecl :=
  { name := "Packed", typeParams := [{ name := "T" }, constParam "N"], fields := [("b", bytes lenN), ("v", T)] }

/-- `struct Tag<k: Nat> {}` -/
def tag (k : KTm) : Ty := .named "Tag" [] [k] []
def tagDecl : StructDecl := { name := "Tag", indices := [("k", .ty (c "Nat"))], fields := [], plain := true, phantom := true }

/-- `N as u8` in `x`, then `rest`. -/
def byteOfN (x : String) (rest : S) : S :=
  let_ x u8 (call "to_byte" [] [.val (.param "N")]) rest

/-- The value of the const parameter `n`: its number and that it fits. -/
def valueOf (n : String) : KTm :=
  apps (c "PSigma.mk" [1, 0]) [embed (RuntimeModel.integerSnapshot 64 false).1, c (fitsName 64 false),
    .var n, .var (fitsVar n)]

def loc_ (x : String) : Arg KTm KTy := .shr (loc x)

/-- `drop(Packed { b: [0; n], v: x }); rest` -/
def dropPacked (x : String) (n : Nat) (rest : S) : S :=
  let_ s!"b{x}" (bytes (.lit n)) (.repeated (int 0 8 false) (.lit n)) <|
  let_ s!"p{x}" (packed T (lit n)) (.struct (packed T (lit n)) [("b", .copy (loc s!"b{x}")), ("v", .move (loc x))] []) <|
  let_ s!"u{x}" unit (call "drop" [packed T (lit n)] [.val (.move (loc s!"p{x}"))]) rest

/-- `let x = Own::<u32, n> { v: 5, p }; rest` -/
def owned (x p : String) (n : Nat) (rest : S) : S :=
  let_ x (own u32 (lit n)) (.struct (own u32 (lit n)) [("v", int 5 32 false), ("p", .copy (loc p))] []) rest

/-- The functions a case can call. -/
def fns : List (String × KernelLitmus.Sig × Option S) := [
  ("fill", { typeParams := onN, params := [("x", .val, u8)], ret := .owned (buf N) },
    some <| let_ "r" (buf N) (.struct (buf N) [("b", .copy (loc "b"))] []) (.ret (.move (loc "r")) [])
      |> fun rest => let_ "b" (bytes lenN) (.repeated (.copy (loc "x")) lenN) rest),
  ("size", { typeParams := onN, params := [("b", .shr, buf N)], ret := .owned u8 },
    some <| byteOfN "r" <| .ret (.copy (loc "r")) []),
  -- the length of the array is the number `N` stands for
  ("count", { typeParams := onN, params := [("b", .shr, buf N)], ret := .owned usize
              gives := [("same", .ty (eq (intTy 64 false) (v "result") (valueOf "N")))] },
    some <| .ret (.param "N") [.term (refl (intTy 64 false) (valueOf "N"))]),
  ("tagged", { typeParams := onN, params := [], ret := .owned (tag (v "N")) },
    some <| let_ "t" (tag (v "N")) (.struct (tag (v "N")) [] []) <| .ret (.move (loc "t")) []),
  ("take_tag", { params := [("t", .val, tag (.nat 4))], ret := .owned unit },
    some <| .ret (.const .unit) []),
  -- `through<M>` passes its own parameter on
  ("through", { typeParams := [constParam "M"], params := [("x", .val, u8)], ret := .owned u8 },
    some <| let_ "b" (buf (.const (.param "M"))) (call "fill" [.const (.param "M")] [.val (.copy (loc "x"))]) <|
      let_ "r" u8 (call "size" [.const (.param "M")] [loc_ "b"]) <| .ret (.copy (loc "r")) []),
  -- a shared body in the profile that shares them
  ("size_of_any", { typeParams := [{ name := "T", bounds := ["Sized"] }], params := [("x", .shr, T)], ret := .owned u8 },
    some <| let_ "r" u8 (.call { callee := .member "Sized" [T] "size", evidence := [.bound T 0 []] } [loc_ "x"] [] [] []) <|
      .ret (.copy (loc "r")) []),
  -- `drop(&mut self) { store(self.p, N as u8) }`
  ("own_drop", { typeParams := [{ name := "T" }, constParam "N"], params := [("self", .mut, own T N)]
                 ret := .owned unit, dropDef := true },
    some <| byteOfN "n" <| op "stored" "store" u8 [.val (.copy (.field (loc "self") "p")), .val (.copy (loc "n"))] <|
      .ret (.const .unit) []),
  -- drops a value whose type is made of `T` and of an `Own<T, 9>`
  ("drop_around", { typeParams := [{ name := "T" }], params := [("x", .val, T), ("p", .val, .ptr u8)], ret := .owned unit },
    some <| let_ "o" (own T (lit 9)) (.struct (own T (lit 9)) [("v", .move (loc "x")), ("p", .copy (loc "p"))] []) <|
      let_ "a" (around T) (.struct (around T) [("o", .move (loc "o"))] []) <|
      let_ "u" unit (call "drop" [around T] [.val (.move (loc "a"))]) <| .ret (.const .unit) []),
  -- the same in a body that every argument shares, at two numbers
  ("drop_packed", { typeParams := [{ name := "T" }], params := [("x", .val, T), ("y", .val, T)], ret := .owned unit },
    some <| dropPacked "x" 3 <| dropPacked "y" 20 <| .ret (.const .unit) []),
  ("to_byte", { params := [("a0", .val, usize)], ret := .owned u8, intrinsic := some (.convert .wrapping) }, none),
  ("add", { params := [("a0", .val, u8), ("a1", .val, u8)], ret := .owned u8, intrinsic := some (.arith .add .wrapping) }, none),
  ("drop", dropSig, none),
  ("agree", { generic := [("x", .ty (intTy 64 false)), ("y", .ty (intTy 64 false))]
              needs := [{ name := "same", ty := .ty (eq (intTy 64 false) (v "x") (v "y")) }], params := [], ret := .owned unit },
    none),
  ("enter", enterSig, none), ("leave", leaveSig, none),
  ("load", memSig .load, none), ("store", memSig .store, none)]

/-- `trait Sized { fn size(self: &Self) -> u8; }` -/
def sizedTrait : TraitDecl :=
  { name := "Sized", interface := .lam (.sort 1) boolTy
    members := [("size", { params := [("self", .shr, .param "Self")], ret := .owned u8 })] }
def sizedBuf : Impl :=
  { name := "sized_buf", typeParams := onN, ty := buf N, trait := "Sized", witness := star, members := [("size", "size")] }
/-- The evidence that `Buf<n>` is `Sized`. -/
def sizedEv (n : Nat) : Ev := .impl "sized_buf" [lit n] [] []

def ret (n : Int) : S := .ret (int n 8 false) []

def case_ (name : String) (body : S) (expect : String := "ok") (structs : List StructDecl := [])
    (impls : List Impl := []) (more : List (String × KernelLitmus.Sig × Option S) := [])
    (enums : List EnumDecl := []) (traits : List TraitDecl := []) (typeParams : List TyParam := []) : TraitCase :=
  let fns := fns.filter (fun f => !more.any (·.1 == f.1)) ++ more
  { name, body, expect, traits := sizedTrait :: traits
    structs := [bufDecl, ownDecl, aroundDecl, packedDecl, tagDecl, heldDecl] ++ structs
    enums := [maybeDecl, maybeBufDecl] ++ enums, impls := [flagImpl, sizedBuf] ++ impls
    sig := { typeParams, params := [], ret := .owned u8 }
    fns := ("pair_get", pairGetSig) :: fns.map fun f => (f.1, f.2.1)
    bodies := ("pair_get", pairGetBody) :: fns.filterMap fun f => f.2.2.map (f.1, ·) }

/-- `let b = fill::<n>(x); rest` -/
def filled (b : String) (n : Nat) (x : Int) (rest : S) : S :=
  let_ b (buf (lit n)) (call "fill" [lit n] [.val (int x 8 false)]) rest

def sizeOfBuf (b : String) (n : Ty) : RVal KTm KTy := call "size" [n] [loc_ b]

def add (r a b : String) (rest : S) : S :=
  let_ r u8 (call "add" [] [.val (.copy (loc a)), .val (.copy (loc b))]) rest

/-- `agree(x, y) # refl` -/
def agree (x y : KTm) (proof : KTm) (rest : S) : S :=
  let_ "agreed" unit (.call { callee := .fn "agree", indices := [x, y] } [] [.term proof] [] []) rest

/-- `struct At<T, const A: usize>`, aligned to `A`. -/
def at_ (t a : Ty) : Ty := .named "At" [t, a] [] []
def A : Ty := .const (.param "A")
def maybe (t : Ty) : Ty := .named "Maybe" [t] [] []

/-- `fn layout<T, const A: usize>() -> u8 { <query><<type>>() as u8 }`, called
at `<t, a>`. -/
def alignedCase (name query : String) (type t : Ty) (a : Nat) : TraitCase :=
  case_ name (structs := [atDecl])
    (let_ "r" u8 (call "layout" [t, lit a] []) <| .ret (.copy (loc "r")) [])
    (more := [
      ("layout", { typeParams := [{ name := "T" }, constParam "A"], params := [], ret := .owned u8 },
        some <| let_ "n" usize (call query [type] []) <|
          let_ "r" u8 (call "to_byte" [] [.val (.copy (loc "n"))]) <| .ret (.copy (loc "r")) []),
      ("size_of", memSig .sizeOf, none), ("align_of", memSig .alignOf, none)])

/-- `fn give(p: &mut u8) -> (&mut u8, fn(u8) -> u8) { return places p, same::<t> }`:
a body writes types in the value it returns beside places too. -/
def besideCase (name : String) (t : Ty) (expect : String := "ok") : TraitCase :=
  let pointer : Ty := .fnPtr [.val] [u8] u8
  case_ name (ret 0) expect (more := [
    ("same", { typeParams := [{ name := "T", maybeLinear := true }], params := [("x", .val, u8)], ret := .owned u8 },
      some <| .ret (.copy (loc "x")) []),
    ("give", { params := [("p", .mut, u8)], ret := .places [(true, u8)] (some pointer) },
      some <| .retPlaces [loc "p"] [] (some (.fnAddr "same" [t] [])))])

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "a parameter's value at a call"
    (filled "b" 4 7 <| let_ "r" u8 (sizeOfBuf "b" (lit 4)) <| .ret (.copy (loc "r")) []), some 4),
  (case_ "a function is compiled at each number"
    (filled "b" 4 7 <| filled "d" 30 7 <| let_ "x" u8 (sizeOfBuf "b" (lit 4)) <|
      let_ "y" u8 (sizeOfBuf "d" (lit 30)) <| add "r" "x" "y" <| .ret (.copy (loc "r")) []), some 34),
  (case_ "a parameter passed on"
    (let_ "r" u8 (call "through" [lit 12] [.val (int 1 8 false)]) <| .ret (.copy (loc "r")) []), some 12),
  (case_ "an array of the struct's length is read"
    (filled "b" 4 7 <| let_ "r" u8 (.use (.copy (.elem (.field (loc "b") "b") (ixc 3) (embed (numeralLe 4 4))))) <|
      .ret (.copy (loc "r")) []), some 7),
  (case_ "a parameter's value as an index"
    (let_ "a" (bytes (.lit 3)) (.array u8 [int 10 8 false, int 20 8 false, int 30 8 false]) <|
      let_ "r" u8 (.call { callee := .fn "at_number", types := [lit 1] } [loc_ "a"] [.term (embed (numeralLe 2 3))] [] []) <|
      .ret (.copy (loc "r")) [])
    (more := [("at_number", { typeParams := onN, params := [("a", .shr, bytes (.lit 3))], ret := .owned u8
                              needs := [{ name := "h", ty := .ty (natLt (v "N") (.nat 3)) }] },
      some <| let_ "r" u8 (.use (.copy (.elem (loc "a") (.param "N") (v "h")))) <| .ret (.copy (loc "r")) [])]), some 20),
  (case_ "an enum's payload is of its length"
    (let_ "a" (bytes (.lit 3)) (.repeated (int 5 8 false) (.lit 3)) <|
      let_ "m" (maybeBuf (lit 3)) (.variant (maybeBuf (lit 3)) "Some" [.copy (loc "a")] []) <|
      .case (.move (loc "m")) "was"
        [("Some", some ["x"], let_ "r" u8 (.use (.copy (.elem (loc "x") (ixc 2) (embed (numeralLe 3 3))))) <|
            .ret (.copy (loc "r")) []), ("None", some [], ret 1)]), some 5),
  (case_ "an implementation for every number"
    (filled "b" 4 7 <| let_ "x" u8 (.call { callee := .member "Sized" [buf (lit 4)] "size", evidence := [sizedEv 4] } [loc_ "b"] [] [] []) <|
      filled "d" 30 7 <| let_ "y" u8 (.call { callee := .fn "size_of_any", types := [buf (lit 30)], evidence := [sizedEv 30] } [loc_ "d"] [] [] []) <|
      add "r" "x" "y" <| .ret (.copy (loc "r")) []), some 34),
  (case_ "a value's drop knows its number"
    (enter "a" <|
      let_ "u" unit (call "drop_around" [u32] [.val (int 5 32 false), p_ "pa"]) <|
      load "x" "a" <| leave "a" <| .ret (.copy (loc "x")) []), some 9),
  (case_ "values' drops behind two numbers"
    (enter "a" <| enter "b" <|
      owned "o" "pa" 6 <| owned "q" "pb" 6 <|
      let_ "u" unit (call "drop_packed" [own u32 (lit 6)] [.val (.move (loc "o")), .val (.move (loc "q"))]) <|
      load "x" "a" <| load "y" "b" <| leave "a" <| leave "b" <|
      add "r" "x" "y" <| .ret (.copy (loc "r")) []), some 12),
  -- A struct's declared alignment, in a body that every type shares.
  (alignedCase "a type parameter's struct aligned to a number" "size_of" (at_ T A) u8 64, some 64),
  (alignedCase "a type parameter's struct aligned to less than it is" "align_of" (at_ T A) (.ptr u8) 4, some 8),
  (alignedCase "a type parameter's struct aligned with no bytes" "align_of" (at_ T A) unit 64, some 1),
  (alignedCase "a type parameter's struct aligned over a pointer, or nothing" "size_of" (maybe (at_ T A)) (.ptr u8) 64, some 128),
  (alignedCase "a type parameter's struct aligned as a pointer, or nothing" "size_of" (maybe (at_ T A)) (.ptr u8) 8, some 8),
  (case_ "a value in a type parameter's struct aligned to a number" (structs := [atDecl])
    (let_ "r" u8 (call "aligned" [u8] [.val (int 9 8 false)]) <| .ret (.copy (loc "r")) [])
    (more := [("aligned", { typeParams := [{ name := "T" }], params := [("x", .val, T)], ret := .owned T },
      some <| let_ "a" (at_ T (lit 64)) (.struct (at_ T (lit 64)) [("v", .move (loc "x"))] []) <|
        .unpack (loc "a") <| .ret (.move (.field (loc "a") "v")) [])]), some 9),
  -- In proofs a parameter is its argument's number.
  (case_ "an index named by a parameter is the argument"
    (let_ "t" (tag (.nat 4)) (call "tagged" [lit 4] []) <|
      let_ "u" unit (call "take_tag" [] [.val (.move (loc "t"))]) <| ret 0), some 0),
  (case_ "an index named by a parameter is not another number"
    (let_ "t" (tag (.nat 4)) (call "tagged" [lit 5] []) <| ret 0) "core.check.assign", none),
  (case_ "a parameter's value is the argument's in a proof"
    (filled "b" 4 7 <| let_ "n" usize (.call { callee := .fn "count", types := [lit 4] } [loc_ "b"] [] ["same"] []) <|
      agree (v "%1") (intConst 4 64 false) (v "same") <| ret 0), none),
  (case_ "a parameter's value is not another number's in a proof"
    (filled "b" 4 7 <| let_ "n" usize (.call { callee := .fn "count", types := [lit 4] } [loc_ "b"] [] ["same"] []) <|
      agree (v "%1") (intConst 5 64 false) (v "same") <| ret 0) "core.check.call", none),
  (case_ "nothing is known of a parameter's value" (typeParams := onN)
    (agree (valueOf "N") (intConst 4 64 false) (refl (intTy 64 false) (intConst 4 64 false)) <| ret 0)
    "core.check.call", none),
  -- Two arguments are the same where they are one number or one parameter.
  (case_ "a buffer of another number"
    (filled "b" 4 7 <| let_ "r" u8 (sizeOfBuf "b" (lit 5)) <| ret 0) "core.check.call", none),
  (case_ "a parameter's array is one of its length" (typeParams := onN)
    (let_ "a" (bytes lenN) (.repeated (int 5 8 false) lenN) <|
      let_ "b" (buf N) (.struct (buf N) [("b", .copy (loc "a"))] []) <| ret 0), none),
  (case_ "a parameter's array is not one of a number" (typeParams := onN)
    (let_ "a" (bytes (.lit 4)) (.repeated (int 5 8 false) (.lit 4)) <|
      let_ "b" (buf N) (.struct (buf N) [("b", .copy (loc "a"))] []) <| ret 0) "core.syntax.statements", none),
  (case_ "a callee's length of the caller's name is the argument" (typeParams := onN)
    (filled "b" 4 7 <| let_ "a" (bytes lenN) (.use (.copy (.field (loc "b") "b"))) <| ret 0) "core.check.assign", none),
  -- What stands for what.
  (case_ "a type for a const parameter" (let_ "b" (buf u8) (call "fill" [u8] [.val (int 1 8 false)]) <| ret 0)
    "core.check.const", none),
  (case_ "a call with a type for a const parameter"
    (let_ "u" u8 (call "through" [u8] [.val (int 1 8 false)]) <| ret 0) "core.check.const", none),
  (case_ "a number for a type parameter"
    (let_ "u" unit (call "drop" [lit 4] [.val (int 1 8 false)]) <| ret 0) "core.check.const", none),
  (besideCase "a number in a value returned beside a place" (buf (lit 4)), some 0),
  (besideCase "a type for a const parameter in a value returned beside a place" (buf u8) "core.check.const", none),
  (besideCase "no parameter of the function in a value returned beside a place" (buf (.const (.param "M")))
    "core.check.const", none),
  (besideCase "no length in a value returned beside a place" (bytes (.param "M")) "core.check.const", none),
  (case_ "a const parameter named as a type" (ret 0) (structs :=
    [{ name := "Bad", typeParams := onN, fields := [("x", .param "N")] }]) "core.check.const", none),
  (case_ "a length that is no parameter" (ret 0) (structs :=
    [{ name := "Bad", typeParams := onN, fields := [("x", bytes (.param "M"))] }]) "core.check.const", none),
  (case_ "a length that is a type parameter" (ret 0) (structs :=
    [{ name := "Bad", typeParams := [{ name := "T" }], fields := [("x", bytes (.param "T"))] }]) "core.check.const", none),
  (case_ "a length that is a logical index" (ret 0) (structs :=
    [{ name := "Bad", indices := [("k", .ty (c "Nat"))], fields := [("x", bytes (.param "k"))] }]) "core.check.const", none),
  (case_ "the largest number that fits usize"
    (let_ "r" u8 (call "low_byte" [lit (2 ^ 64 - 1)] []) <| .ret (.copy (loc "r")) [])
    (more := [("low_byte", { typeParams := onN, params := [], ret := .owned u8 },
      some <| byteOfN "r" <| .ret (.copy (loc "r")) [])]), some 255),
  (case_ "a const parameter with a bound" (ret 0) (structs :=
    [{ name := "Bad", typeParams := [{ constParam "N" with bounds := ["Sized"] }], fields := [] }]) "core.check.const", none),
  (case_ "a trait's member with a const parameter" (ret 0) (traits :=
    [{ name := "Bad", interface := .lam (.sort 1) boolTy
       members := [("m", { typeParams := onN, params := [("self", .shr, .param "Self")], ret := .owned u8 })] }])
    "core.check.const", none),
  -- Implementations.
  (case_ "two implementations that meet at a number" (ret 0) (impls :=
    [{ name := "sized_four", ty := buf (lit 4), trait := "Sized", witness := star, members := [("size", "size_four")] }])
    (more := [("size_four", { params := [("b", .shr, buf (lit 4))], ret := .owned u8 }, some (ret 4))])
    "core.check.trait", none),
  (case_ "an implementation's number that its type does not name" (ret 0) (impls :=
    [{ name := "sized_byte", typeParams := onN, ty := u8, trait := "Sized", witness := star, members := [("size", "size_byte")] }])
    (more := [("size_byte", { typeParams := onN, params := [("b", .shr, u8)], ret := .owned u8 }, some (ret 1))])
    "core.check.trait", none),
  (case_ "an implementation's function at a type for its number" (ret 0) (more :=
    [("size", { typeParams := [{ name := "N" }], params := [("b", .shr, buf (lit 4))], ret := .owned u8 }, some (ret 4))])
    "core.check.trait", none)]

/-- `At<T, 100>`, whose number is no alignment. -/
def odd : Ty := at_ T (lit 100)
/-- `struct Behind<T> { p: Ptr<At<T, 100>> }` -/
def behindDecl : StructDecl :=
  { name := "Behind", typeParams := [{ name := "T" }], fields := [("p", .ptr odd)], plain := true }

/-- `fn holds<T>(x: T) -> T { let p: <type>; x }`, called at `u8`. -/
def oddCase (name : String) (type : Ty) : TraitCase :=
  case_ name (structs := [atDecl, behindDecl])
    (let_ "r" u8 (call "holds" [u8] [.val (int 9 8 false)]) <| .ret (.copy (loc "r")) [])
    (more := [("holds", { typeParams := [{ name := "T" }], params := [("x", .val, T)], ret := .owned T },
      some <| .var "p" type <| .ret (.move (loc "x")) [])])

/-- Accepted by Core and not built: a run-time type is declared with a number
that is no alignment. -/
def oddCases : List TraitCase := [
  oddCase "a struct aligned to no alignment" odd,
  oddCase "a pointer to a struct aligned to no alignment" (.ptr odd),
  oddCase "a pointer in a struct to one aligned to no alignment" (.ptr (.named "Behind" [T] [] [])),
  case_ "a borrowed struct aligned to no alignment" (structs := [atDecl])
    (let_ "r" u8 (call "holds" [] [.val (int 9 8 false)]) <| .ret (.copy (loc "r")) [])
    (more := [("holds", { params := [("x", .val, u8)], ret := .owned u8 },
      some <| .var "p" (.ptr (at_ u8 (lit 0))) <| .ret (.copy (loc "x")) [])])]

/-- For a target whose `usize` has 32 bits. -/
def narrowCases : List (TraitCase × Option Int) :=
  [(case_ "a number that does not fit usize"
    (let_ "u" u8 (call "through" [lit (2 ^ 32)] [.val (int 1 8 false)]) <| ret 0) "core.check.const", none)]

def narrow (P : Program) : Program := { P with pointerWidth? := some 32 }

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  let of (P : Program) (cases : List (TraitCase × Option Int)) : List (String × Program) :=
    cases.map fun (t, _) => (s!"const parameters, {t.name}", traitProgram P t)
  of P cases ++ of P (oddCases.map (·, none)) ++ of (narrow P) narrowCases

end Proverb.CoreSpec.Kernel.ConstParamLitmus
