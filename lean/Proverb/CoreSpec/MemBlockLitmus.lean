import Proverb.CoreSpec.ConstParamLitmus

/-!
# Mem blocks (`mem.block`)

```
union Slot<T> { Empty, Full(T) }
#[repr(align(A))]
struct MemBlock<const N: usize, const A: usize> { bytes: Slot<[u8; N]> }
struct Held<k: Nat> {}                     // linear, no run-time part
fn enter<const N: usize, const A: usize>(self: &mut MemBlock<N, A>) -> (Ptr<u8>, Held<N>)
fn leave<const N: usize, const A: usize>(self: &mut MemBlock<N, A>, h: Held<N>)
fn into_raw<const N: usize, const A: usize>(p: Ptr<MemBlock<N, A>>, h: Held<N>) -> (Ptr<u8>, Held<N>)
fn from_raw<const N: usize, const A: usize>(q: Ptr<u8>, h: Held<N>) -> (Ptr<MemBlock<N, A>>, Held<N>)
```

A mem block is an ordinary struct, whose place is where its bytes are.
`Held` stands for the `Fresh` the library's declarations give and take: that
a block entered is left is the core's rule for any linear value.
-/
namespace Proverb.CoreSpec.Kernel.MemBlockLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (unit memSig let_ op p_)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int call T)
open Proverb.CoreSpec.Kernel.ConstParamLitmus (held constParam lit N A bytes lenN)

def block (n a : Ty) : Ty := .named "MemBlock" [n, a] [] []
def blockDecl : StructDecl :=
  { name := "MemBlock", typeParams := [constParam "N", constParam "A"], fields := [("bytes", slot (bytes lenN))], plain := true
    align := some (.param "A") }

/-- `struct Beside<T> { first: T, block: MemBlock<64, 64> }` -/
def beside (t : Ty) : Ty := .named "Beside" [t] [] []
def besideDecl : StructDecl :=
  { name := "Beside", typeParams := [{ name := "T" }], fields := [("first", T), ("block", block (lit 64) (lit 64))]
    plain := true }

def enterSig : KernelLitmus.Sig :=
  { typeParams := [constParam "N", constParam "A"], params := [("self", .mut, block N A)]
    ret := .owned (.tuple [.ptr u8, held (v "N")]), intrinsic := some (.mem .enterInline) }

def leaveSig : KernelLitmus.Sig :=
  { typeParams := [constParam "N", constParam "A"], params := [("self", .mut, block N A), ("h", .val, held (v "N"))]
    ret := .owned unit, intrinsic := some (.mem .leaveInline) }

/-- `into_raw`, and `from_raw` (`mem.block.raw`). -/
def intoSig : KernelLitmus.Sig :=
  { typeParams := [constParam "N", constParam "A"], params := [("p", .val, .ptr (block N A)), ("h", .val, held (v "N"))]
    ret := .owned (.tuple [.ptr u8, held (v "N")]), intrinsic := some (.mem .inlineBytes) }
def fromSig : KernelLitmus.Sig :=
  { typeParams := [constParam "N", constParam "A"], params := [("q", .val, .ptr u8), ("h", .val, held (v "N"))]
    ret := .owned (.tuple [.ptr (block N A), held (v "N")]), intrinsic := some (.mem .inlineBlock) }

/-- `let mut b = MemBlock::<n, a> { bytes: Slot::Empty }; rest` -/
def new (b : String) (n a : Nat) (rest : S) : S :=
  let bytes := slot (bytes (.lit n))
  let_ s!"e{b}" bytes (.variant bytes "Empty" [] []) <|
  let_ b (block (lit n) (lit a)) (.struct (block (lit n) (lit a)) [("bytes", .move (loc s!"e{b}"))] []) rest

/-- `let (p{x}, h{x}) = place.enter(); rest` -/
def enter (x : String) (place : Place KTm KTy) (n a : Nat) (rest : S) : S :=
  let_ s!"g{x}" (.tuple [.ptr u8, held (.nat n)]) (call "enter" [lit n, lit a] [.mut place]) <|
  .destruct (loc s!"g{x}") <|
  let_ s!"p{x}" (.ptr u8) (.use (.copy (.field (loc s!"g{x}") "0"))) <|
  let_ s!"h{x}" (held (.nat n)) (.use (.move (.field (loc s!"g{x}") "1"))) rest

/-- `place.leave(h{x}); rest` -/
def leave (x : String) (place : Place KTm KTy) (n a : Nat) (rest : S) : S :=
  let_ s!"left{x}" unit (call "leave" [lit n, lit a] [.mut place, .val (.move (loc s!"h{x}"))]) rest

/-- `let (p{y}, h{y}) = f(p{x}, h{x}); rest`, where `p{y}` points to a `t`. -/
def turn (f x y : String) (t : Ty) (n a : Nat) (rest : S) : S :=
  let_ s!"g{y}" (.tuple [.ptr t, held (.nat n)])
    (call f [lit n, lit a] [p_ s!"p{x}", .val (.move (loc s!"h{x}"))]) <|
  .destruct (loc s!"g{y}") <|
  let_ s!"p{y}" (.ptr t) (.use (.copy (.field (loc s!"g{y}") "0"))) <|
  let_ s!"h{y}" (held (.nat n)) (.use (.move (.field (loc s!"g{y}") "1"))) rest
def intoRaw (x y : String) (n a : Nat) (rest : S) : S := turn "into_raw" x y u8 n a rest
def fromRaw (x y : String) (n a : Nat) (rest : S) : S := turn "from_raw" x y (block (lit n) (lit a)) n a rest

def ret (n : Int) : S := .ret (int n 8 false) []
def store (x : String) (n : Int) (rest : S) : S :=
  op s!"stored{x}" "store" u8 [p_ s!"p{x}", .val (int n 8 false)] rest
def load (r x : String) (rest : S) : S :=
  let_ r u8 (.call { callee := .fn "load", types := [u8] } [p_ s!"p{x}"] [] [] []) rest

/-- `struct Line { n: u32 }`, aligned to 64, is stored at `p{x}` and read. -/
def line : Ty := .named "Line" [] [] []
def lineThrough (x : String) (rest : S) : S :=
  let_ "q" (.ptr line) (call "ptr_cast" [u8, line] [p_ s!"p{x}"]) <|
  let_ "l" line (.struct line [("n", int 7 32 false)] []) <|
  op "put" "store" line [p_ "q", .val (.move (loc "l"))] <|
  let_ "m" line (.call { callee := .fn "load", types := [line] } [p_ "q"] [] [] []) rest

/-- `fn within<T>(x: T) -> u8`: a block after a `T` in a struct, in a body
that every type shares, where the block's offset is the type's. -/
def within : KernelLitmus.Sig × Option S :=
  ({ typeParams := [{ name := "T", copy := true }], params := [("x", .val, T)], ret := .owned u8 },
    some <| new "b" 64 64 <|
      let_ "w" (beside T) (.struct (beside T) [("first", .copy (loc "x")), ("block", .move (loc "b"))] []) <|
      enter "a" (.field (loc "w") "block") 64 64 <| lineThrough "a" <|
      leave "a" (.field (loc "w") "block") 64 64 <| ret 7)

def case_ (name : String) (body : S) (expect : String := "ok") (enter := enterSig) (leave := leaveSig)
    (into := intoSig) (from_ := fromSig) : TraitCase :=
  { name, body, expect, structs := [blockDecl, besideDecl, { lineDecl with plain := true }, ConstParamLitmus.heldDecl], enums := [slotDecl true]
    sig := { params := [], ret := .owned u8 }
    fns := [("pair_get", pairGetSig), ("enter", enter), ("leave", leave), ("within", within.1),
      ("into_raw", into), ("from_raw", from_),
      ("load", memSig .load), ("store", memSig .store), ("ptr_cast", memSig .ptrCast)]
    bodies := [("pair_get", pairGetBody)] ++ (within.2.map ("within", ·)).toList }

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "bytes written are read"
    (new "b" 64 16 <| enter "a" (loc "b") 64 16 <| store "a" 40 <| load "r" "a" <|
      leave "a" (loc "b") 64 16 <| .ret (.copy (loc "r")) []), some 40),
  (case_ "a block is entered again"
    (new "b" 64 16 <| enter "a" (loc "b") 64 16 <| store "a" 40 <| leave "a" (loc "b") 64 16 <|
      enter "c" (loc "b") 64 16 <| store "c" 41 <| load "r" "c" <| leave "c" (loc "b") 64 16 <|
      .ret (.copy (loc "r")) []), some 41),
  (case_ "two blocks are apart"
    (new "b" 1 1 <| new "d" 1 1 <| enter "a" (loc "b") 1 1 <| enter "c" (loc "d") 1 1 <|
      store "a" 40 <| store "c" 41 <| load "r" "a" <|
      leave "a" (loc "b") 1 1 <| leave "c" (loc "d") 1 1 <| .ret (.copy (loc "r")) []), some 40),
  (case_ "a value at the block's alignment"
    (new "b" 64 64 <| enter "a" (loc "b") 64 64 <| lineThrough "a" <| leave "a" (loc "b") 64 64 <| ret 7), some 7),
  (case_ "a block beside a type parameter's value"
    (let_ "r" u8 (.call { callee := .fn "within", types := [u8] } [.val (int 1 8 false)] [] [] []) <| .ret (.copy (loc "r")) []), some 7),
  (case_ "a block never left" (new "b" 64 16 <| enter "a" (loc "b") 64 16 <| ret 0) "core.check.return", none),
  (case_ "a block left with another's claim"
    (new "b" 64 16 <| new "d" 32 16 <| enter "a" (loc "b") 64 16 <| enter "c" (loc "d") 32 16 <|
      leave "a" (loc "d") 32 16 <| ret 0) "core.check.call", none),
  (case_ "a block entered through a shared borrow" (ret 0) "core.check.prim"
    (enter := { enterSig with params := [("self", .shr, block N A)] }), none),
  (case_ "a block entered as other than its bytes" (ret 0) "core.check.prim"
    (enter := { enterSig with ret := .owned (.tuple [.ptr u32, held (v "N")]) }), none),
  (case_ "a block left with a value that has bytes" (ret 0) "core.check.prim"
    (leave := { leaveSig with params := [("self", .mut, block N A), ("h", .val, u8)] }), none),
  -- `mem.block.raw`
  (case_ "bytes turned into a block and back are written and read"
    (new "b" 64 16 <| enter "a" (loc "b") 64 16 <| fromRaw "a" "c" 64 16 <| intoRaw "c" "d" 64 16 <|
      store "d" 40 <| load "r" "d" <| leave "d" (loc "b") 64 16 <| .ret (.copy (loc "r")) []), some 40),
  (case_ "a value at the alignment of bytes made from a block"
    (new "b" 64 64 <| enter "a" (loc "b") 64 64 <| fromRaw "a" "c" 64 64 <| intoRaw "c" "d" 64 64 <|
      lineThrough "d" <| leave "d" (loc "b") 64 64 <| ret 7), some 7),
  (case_ "bytes left while a block holds them"
    (new "b" 64 16 <| enter "a" (loc "b") 64 16 <| fromRaw "a" "c" 64 16 <| leave "a" (loc "b") 64 16 <| ret 0)
    "core.check.move", none),
  (case_ "a block made from a claim with bytes" (ret 0) "core.check.prim"
    (from_ := { fromSig with params := [("q", .val, .ptr u8), ("h", .val, u8)] }), none),
  (case_ "a block made from a pointer to other than bytes" (ret 0) "core.check.prim"
    (from_ := { fromSig with params := [("q", .val, .ptr u32), ("h", .val, held (v "N"))] }), none),
  (case_ "a block turned into other than its bytes" (ret 0) "core.check.prim"
    (into := { intoSig with ret := .owned (.tuple [.ptr u32, held (v "N")]) }), none)]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun (t, _) => (s!"mem blocks, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.MemBlockLitmus
