import Proverb.CoreSpec.MemRunLitmus

/-!
# Static blocks (`static.mut.block`)

```
struct StaticBlock<n: Nat, al: Nat> { key: Nat, bytes: Ptr<u8>, out: Ptr<bool> }
struct Held<k: Nat> {}                     // linear, no run-time part
fn acquire<n: Nat, al: Nat>(self: &StaticBlock<n, al>) -> Maybe<(Ptr<u8>, Held<self.key>)>
fn release<n: Nat, al: Nat>(self: &StaticBlock<n, al>, p: Ptr<u8>, h: Held<self.key>)

static mut FIRST: StaticBlock<8, 16>;
static mut SECOND: StaticBlock<8, 16>;
```

`Held` stands for the `Fresh` the library's declarations give and take: the
core checks that a block goes back to the static it came from, because the
key in its type is that static's.
-/
namespace Proverb.CoreSpec.Kernel.StaticBlockLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (u32 unit memSig let_ op p_ un)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int)

def nat : KTm := c "Nat"

def blockDecl : StructDecl :=
  { name := "StaticBlock", indices := ["n", "al"]
    fields := [("key", .logical (.ty nat)), ("bytes", .ptr u8), ("out", .ptr .bool)] }

def heldDecl : StructDecl :=
  { name := "Held", indices := ["k"], fields := [], linear := true, phantom := true }

/-- `enum Maybe<T: ?Discard> { Some(T), None }` -/
def maybeDecl : EnumDecl :=
  { name := "Maybe", typeParams := [{ name := "T", maybeLinear := true }]
    variants := [("Some", [.param "T"]), ("None", [])], plain := true }

def block (n al : KTm) : Ty := .named "StaticBlock" [] [n, al] []
def held (k : KTm) : Ty := .named "Held" [] [k] []
def given (k : KTm) : Ty := .tuple [.ptr u8, held k]
def maybe (k : KTm) : Ty := .named "Maybe" [given k] [] []

def self : String × Mode × Ty := ("self", .shr, block (v "n") (v "al"))
def selfKey : KTm := .field (v "self") "key"
def extent : List (String × KTy) := [("n", .ty nat), ("al", .ty nat)]

def acquireSig : KernelLitmus.Sig :=
  { generic := extent, params := [self], ret := .owned (maybe selfKey), intrinsic := some (.mem .reserveStatic) }

def releaseSig : KernelLitmus.Sig :=
  { generic := extent, params := [self, ("p", .val, .ptr u8), ("h", .val, held selfKey)], ret := .owned unit
    intrinsic := some (.mem .returnStatic) }

def static_ (name : String) (T : Ty := block (.nat 8) (.nat 16)) : StaticDecl :=
  { name, ty := T, init := none }

def key (x : String) : KTm := c (blockField x "key")

/-- The value of the static block `x`, written out. -/
def value (x : String) : KTm :=
  let ptr (A : KTm) : Shape := .scalar (.app (c "Ptr" []) A)
  let shape := Shape.record "StaticBlock" (.ofList [("key", .scalar nat), ("bytes", ptr nat), ("out", ptr (c "Bool"))])
  .record shape (.ofList [c (blockField x "key"), c (blockField x "bytes"), c (blockField x "out")])

/-- `fn keep<k: Nat>(h: Held<k>) -> Held<k>` -/
def keepSig : KernelLitmus.Sig :=
  { generic := [("k", .ty nat)], params := [("h", .val, held (v "k"))], ret := .owned (held (v "k")) }

/-- `fn agree<x: Ptr<u8>, y: Ptr<u8>>() needs(@(x === y))` -/
def agreeSig : KernelLitmus.Sig :=
  let ptr := .app (c "Ptr" []) nat
  { generic := [("x", .ty ptr), ("y", .ty ptr)], needs := [{ name := "same", ty := .ty (eq ptr (v "x") (v "y")) }]
    params := [], ret := .owned unit }

/-- `let m = x.acquire(); match move m { Some(g) => some, None => none }`,
where `some` finds the pointer in `p{m}` and the claim in `h{m}`. -/
def acquire (m x : String) (none some : S) : S :=
  let_ m (maybe (key x)) (.call { callee := .fn "acquire", indices := [.nat 8, .nat 16] } [.shr (.stat x)] [] [] []) <|
  .case (.move (loc m)) s!"was_{m}"
    [("Some", Option.some [s!"g{m}"], .destruct (loc s!"g{m}") <|
        let_ s!"p{m}" (.ptr u8) (.use (.copy (.field (loc s!"g{m}") "0"))) <|
        let_ s!"h{m}" (held (key x)) (.use (.move (.field (loc s!"g{m}") "1"))) some),
     ("None", Option.some [], none)]

/-- `x.release(p{m}, h{m})` -/
def release (m x : String) (rest : S) : S :=
  let_ s!"back{m}" unit (.call { callee := .fn "release", indices := [.nat 8, .nat 16] }
    [.shr (.stat x), p_ s!"p{m}", .val (.move (loc s!"h{m}"))] [] [] []) rest

def ret (n : Int) : S := .ret (int n 8 false) []

def store (m : String) (n : Int) (rest : S) : S :=
  op s!"stored{m}" "store" u8 [p_ s!"p{m}", .val (int n 8 false)] rest

def load (x m : String) (rest : S) : S :=
  let_ x u8 (.call { callee := .fn "load", types := [u8] } [p_ s!"p{m}"] [] [] []) rest

def case_ (name : String) (body : S) (expect : String := "ok")
    (statics : List StaticDecl := [static_ "FIRST", static_ "SECOND"]) (structs := [blockDecl, heldDecl]) : TraitCase :=
  { name, structs, enums := [maybeDecl], statics, body, expect, sig := { params := [], ret := .owned u8 }
    fns := [("pair_get", pairGetSig), ("acquire", acquireSig), ("release", releaseSig),
      ("keep", keepSig), ("agree", agreeSig),
      ("load", memSig .load), ("store", memSig .store)] }

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "a block is not given out twice"
    (acquire "a" "FIRST" (ret 1) <| store "a" 40 <|
      acquire "b" "FIRST" (load "x" "a" <| release "a" "FIRST" <| .ret (.copy (loc "x")) [])
        (release "b" "FIRST" <| release "a" "FIRST" <| ret 2)), some 40),
  (case_ "a block given back is given out again"
    (acquire "a" "FIRST" (ret 1) <| store "a" 40 <| release "a" "FIRST" <|
      acquire "b" "FIRST" (ret 2) <| store "b" 41 <| load "x" "b" <| release "b" "FIRST" <|
      .ret (.copy (loc "x")) []), some 41),
  (case_ "two blocks are apart"
    (acquire "a" "FIRST" (ret 1) <| store "a" 40 <|
      acquire "b" "SECOND" (release "a" "FIRST" <| ret 2) <| store "b" 41 <|
      load "x" "a" <| release "a" "FIRST" <| release "b" "SECOND" <| .ret (.copy (loc "x")) []), some 40),
  -- A static's value is a term like any other: a call may be made at it.
  (case_ "a block passed on names its static"
    (acquire "a" "FIRST" (ret 1) <|
      let_ "b" (held (key "FIRST")) (.call { callee := .fn "keep", indices := [.field (value "FIRST") "key"] }
        [.val (.move (loc "ha"))] [] [] []) <|
      let_ "back" unit (.call { callee := .fn "release", indices := [.nat 8, .nat 16] }
        [.shr (.stat "FIRST"), p_ "pa", .val (.move (loc "b"))] [] [] []) <| ret 0), none),
  (case_ "a block's address is itself"
    (let_ "u" unit (.call { callee := .fn "agree", indices := [.field (value "FIRST") "bytes", c (blockField "FIRST" "bytes")] }
      [] [.term (refl (.app (c "Ptr" []) nat) (c (blockField "FIRST" "bytes")))] [] []) <| ret 0), none),
  (case_ "two blocks' addresses are not known to be equal"
    (let_ "u" unit (.call { callee := .fn "agree", indices := [.field (value "FIRST") "bytes", .field (value "SECOND") "bytes"] }
      [] [.term (refl (.app (c "Ptr" []) nat) (c (blockField "FIRST" "bytes")))] [] []) <| ret 0) "core.check.call", none),
  (case_ "a block given back to another static"
    (acquire "a" "FIRST" (ret 1) <| release "a" "SECOND" <| ret 0) "core.check.call", none),
  (case_ "a block never given back"
    (acquire "a" "FIRST" (ret 1) <| ret 0) "core.check.return", none),
  (case_ "a static block moved out of its static"
    (let_ "m" (block (.nat 8) (.nat 16)) (.use (.move (.stat "FIRST"))) <| ret 0) "core.check.hold", none),
  (case_ "a static block of no bytes" (ret 0) "core.check.static" [static_ "FIRST" (block (.nat 0) (.nat 16))], none),
  (case_ "a static block at an alignment that is not a power of two" (ret 0) "core.check.static"
    [static_ "FIRST" (block (.nat 8) (.nat 12))], none),
  (case_ "a static block aligned to more than a page" (ret 0) "core.check.static"
    [static_ "FIRST" (block (.nat 8) (.nat 8192))], none),
  (case_ "a static with no initializer that is not a block" (ret 0) "core.check.static"
    [{ name := "LIMIT", ty := u8, init := none }], none),
  -- The fields of the block's type are what the operations read.
  (case_ "a block operation on another struct" (ret 0) "core.check.prim" [] (structs :=
    [{ blockDecl with fields := [("key", .logical (.ty nat)), ("bytes", .ptr u8), ("out", .ptr u8)] }, heldDecl]),
    none)]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun (t, _) => (s!"static blocks, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.StaticBlockLitmus
