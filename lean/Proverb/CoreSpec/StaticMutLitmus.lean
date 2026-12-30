import Proverb.CoreSpec.MemRunLitmus

/-!
# `static mut` (`static.mut.handle`)

```
union Slot<T> { Empty, Full(T) }
struct StaticMut<T> { key: Nat, storage: Slot<T>, mark: Slot<bool> }
struct Turn<k: Nat> {}                     // no run-time part
struct Held<k: Nat> {}                     // linear, no run-time part

fn mark<T>(self: &StaticMut<T>) -> (bool, Turn<self.key>)
fn storage<T>(self: &StaticMut<T>, t: Turn<self.key>) -> (Ptr<T>, Held<self.key>)
fn unmark<T>(self: &StaticMut<T>, h: Held<self.key>)

fn acquire<T>(self: &StaticMut<T>) -> Maybe<(Ptr<T>, Held<self.key>)> {
    let (free, t) = mark(&self);
    if free { Some(storage(&self, t)) } else { None }
}

static mut FIRST: StaticMut<u8> = 7;
static mut SECOND: StaticMut<u8> = 7;
static mut WIDE: StaticMut<u64> = 9;
```

`Held` stands for the library's `StaticCell`: the core checks that storage
goes back to the static it came from, because the key in the type of `Held`
is that static's. That it is released is the core's rule for any linear value.
-/
namespace Proverb.CoreSpec.Kernel.StaticMutLitmus
open Proverb.CoreSpec Proverb.CoreSpec.Kernel Proverb.CoreSpec.Kernel.KernelLitmus
open Proverb.CoreSpec.Kernel.MemRunLitmus (u64 unit memSig let_ op p_)
open Proverb.CoreSpec.Kernel.GenericRunLitmus (int T)

def nat : KTm := c "Nat"

def staticMut (t : Ty) : Ty := .named "StaticMut" [t] [] []

def staticMutDecl : StructDecl :=
  { name := "StaticMut", typeParams := [{ name := "T" }]
    fields := [("key", .logical (.ty nat) .plain), ("storage", slot T), ("mark", slot .bool)] }

def turnDecl : StructDecl := { name := "Turn", indices := [("k", .ty nat)], fields := [], phantom := true, plain := true }
def heldDecl : StructDecl := { name := "Held", indices := [("k", .ty nat)], fields := [], linear := true, phantom := true }

/-- `enum Maybe<T: ?Discard> { Some(T), None }` -/
def maybeDecl : EnumDecl :=
  { name := "Maybe", typeParams := [{ name := "T", maybeLinear := true }]
    variants := [("Some", [.param "T"]), ("None", [])], plain := true }

def turn (k : KTm) : Ty := .named "Turn" [] [k] []
def held (k : KTm) : Ty := .named "Held" [] [k] []
def given (t : Ty) (k : KTm) : Ty := .tuple [.ptr t, held k]
def place (t : Ty) : Ty := .named "StaticPlace" [t] [] []

/-- `struct StaticPlace<T> { key: Nat, storage: Slot<T> }` -/
def placeDecl : StructDecl :=
  { name := "StaticPlace", typeParams := [{ name := "T" }]
    fields := [("key", .logical (.ty nat) .plain), ("storage", slot T)] }

def maybe (t : Ty) (k : KTm) : Ty := .named "Maybe" [given t k] [] []

def self : String × Mode × Ty := ("self", .shr, staticMut T)
def selfKey : KTm := .field (v "self") "key"

def step (op : MemOp) (rest : List (String × Mode × Ty)) (ret : Ty) : KernelLitmus.Sig :=
  { typeParams := [{ name := "T" }], params := self :: rest, ret := .owned ret, intrinsic := some (.mem op) }

def markSig : KernelLitmus.Sig := step .staticMark [] (.tuple [.bool, turn selfKey])
def storageSig : KernelLitmus.Sig := step .staticStorage [("t", .val, turn selfKey)] (given T selfKey)
def unmarkSig : KernelLitmus.Sig := step .staticUnmark [("h", .val, held selfKey)] unit

/-- `fn place<T>(self: &StaticPlace<T>) -> (Ptr<T>, Turn<self.key>)`: the
address of a storage that nobody holds alone (`static.shared`). -/
def placeSig : KernelLitmus.Sig :=
  { step .staticStorage [] (.tuple [.ptr T, turn selfKey]) with params := [("self", .shr, place T)] }

def acquireSig : KernelLitmus.Sig :=
  { typeParams := [{ name := "T" }], params := [self], ret := .owned (maybe T selfKey) }

def at_ (f : String) (t : Ty) (x : Place KTm KTy) (rest : List (Arg KTm KTy)) : RVal KTm KTy :=
  .call { callee := .fn f, types := [t] } (.shr x :: rest) [] [] []

def acquireBody : S :=
  let_ "m" (.tuple [.bool, turn selfKey]) (at_ "mark" T (loc "self") []) <|
  .destruct (loc "m") <|
  let_ "free" .bool (.use (.copy (.field (loc "m") "0"))) <|
  let_ "t" (turn selfKey) (.use (.move (.field (loc "m") "1"))) <|
  .case (.copy (loc "free")) "h" [
    ("true", none,
      let_ "g" (given T selfKey) (at_ "storage" T (loc "self") [.val (.move (loc "t"))]) <|
      let_ "r" (maybe T selfKey) (.variant (maybe T selfKey) "Some" [.move (loc "g")] []) <|
      .ret (.move (loc "r")) []),
    ("false", none,
      let_ "r" (maybe T selfKey) (.variant (maybe T selfKey) "None" [] []) <|
      .ret (.move (loc "r")) [])]

def static_ (name : String) (t : Ty := u8) (init : Datum := .const (.int 7 8 false false))
    (ty : Ty := staticMut t) : StaticDecl :=
  { name, ty, init, mutable := true }

/-- `struct Limits { low: u8, high: u8 }` -/
def limits : Ty := .named "Limits" [] [] []
def limitsDecl : StructDecl :=
  { name := "Limits", fields := [("low", u8), ("high", u8)], copy := true, plain := true }

/-- `#[repr(align(A))] struct Aligned<const A: usize> { b: u8 }` -/
def aligned (a : Nat) : Ty := .named "Aligned" [.const (.lit a)] [] []
def alignedDecl : StructDecl :=
  { name := "Aligned", typeParams := [{ name := "A", const := true }], fields := [("b", u8)], copy := true, plain := true
    align := some (.param "A") }

/-- `#[derive(!Discard)] struct Handle { at: Ptr<u8> }` -/
def linear : Ty := .named "Handle" [] [] []
def linearDecl : StructDecl := { name := "Handle", fields := [("at", .ptr u8)], linear := true }

def byte (n : Nat) : Datum := .const (.int n 8 false false)
def tenToTwenty : Datum := .fields [byte 10, byte 20]

def shared_ (name : String) (ty : Ty) (init : Datum) : StaticDecl := { name, ty, init }

/-- `fn known(x: u8) -> u8 needs(@(x === n)) { x }`, so that a call of it
needs the value of `x`. -/
def knownSig (n : Nat) : KernelLitmus.Sig :=
  { params := [("x", .val, u8)], ret := .owned u8
    needs := [{ name := "is", ty := .ty (eq (intTy 8 false) (v "x") (intConst n 8 false)) }] }

def give (x : String) : S := .ret (.copy (loc x)) []

/-- `let x = p; return known(x)`, with the proof that `x` is `n`. -/
def known (n : Nat) (p : Place KTm KTy) : S :=
  let_ "x" u8 (.use (.copy p)) <|
  let_ "r" u8 (.call { callee := .fn "known" } [.val (.copy (loc "x"))]
    [.term (refl (intTy 8 false) (intConst n 8 false))] [] []) <| give "r"

def key (x : String) : KTm := c (staticKey x)

/-- `let m = x.acquire(); match move m { Some(g) => some, None => none }`,
where `some` finds the pointer in `p{m}` and the claim in `h{m}`. -/
def acquire (m x : String) (none some : S) (t : Ty := u8) : S :=
  let_ m (maybe t (key x)) (at_ "acquire" t (.stat x) []) <|
  .case (.move (loc m)) s!"was_{m}"
    [("Some", Option.some [s!"g{m}"], .destruct (loc s!"g{m}") <|
        let_ s!"p{m}" (.ptr t) (.use (.copy (.field (loc s!"g{m}") "0"))) <|
        let_ s!"h{m}" (held (key x)) (.use (.move (.field (loc s!"g{m}") "1"))) some),
     ("None", Option.some [], none)]

/-- `x.unmark(h{m})` -/
def release (m x : String) (rest : S) (t : Ty := u8) : S :=
  let_ s!"back{m}" unit (at_ "unmark" t (.stat x) [.val (.move (loc s!"h{m}"))]) rest

def ret (n : Int) : S := .ret (int n 8 false) []

/-- The key of the `i`th place of the shared static `x`. -/
def part (x : String) : Nat → KTm
  | 0 => key x
  | i => apps (c "Nat.add") [key x, .nat i]

/-- `let p{m} = x.place().0`, where `k` is the key of `x` -/
def placeOf (m : String) (x : Place KTm KTy) (k : KTm) (rest : S) (t : Ty := u8) : S :=
  let_ s!"at{m}" (.tuple [.ptr t, turn k]) (at_ "place" t x []) <|
  .destruct (loc s!"at{m}") <|
  let_ s!"p{m}" (.ptr t) (.use (.copy (.field (loc s!"at{m}") "0"))) rest

/-- `static NEXT: StaticPlace<u8> = 7`, as `static NEXT: Atomic<u8> = 7;`
gives -/
def next : StaticDecl := shared_ "NEXT" (place u8) (.place (byte 7))

/-- two places, as a struct of two atomics gives -/
def stats : StaticDecl :=
  shared_ "STATS" (.tuple [place u8, place u8]) (.fields [.place (byte 10), .place (byte 20)])

/-- three places, as `[Atomic<u8>; 3]` gives -/
def shards : StaticDecl := shared_ "SHARDS" (.array (place u8) (.lit 3)) (.repeated (.place (byte 7)))

def shard (i : Nat) : Place KTm KTy := .elem (.stat "SHARDS") (ixc i) (embed (numeralLe (i + 1) 3))

def store (m : String) (n : Int) (rest : S) (t : Ty := u8) (w : Nat := 8) : S :=
  op s!"stored{m}" "store" t [p_ s!"p{m}", .val (int n w false)] rest

def load (x m : String) (rest : S) (t : Ty := u8) : S :=
  let_ x t (.call { callee := .fn "load", types := [t] } [p_ s!"p{m}"] [] [] []) rest

/-- `fn same<x: Nat, y: Nat>() needs(@(x === y))` -/
def sameSig : KernelLitmus.Sig :=
  { generic := [("x", .ty nat), ("y", .ty nat)], needs := [{ name := "same", ty := .ty (eq nat (v "x") (v "y")) }]
    params := [], ret := .owned unit }

/-- `same<{x.key}, {y.key}>()`, with the proof that the first is itself. -/
def same (x y : String) : S :=
  let_ "u" unit (.call { callee := .fn "same", indices := [key x, key y] } [] [.term (refl nat (key x))] [] []) <| ret 0

def case_ (name : String) (body : S) (expect : String := "ok") (ret : Ty := u8)
    (statics : List StaticDecl := [static_ "FIRST", static_ "SECOND", static_ "WIDE" u64 (.const (.int 9 64 false false))])
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl, limitsDecl, alignedDecl]) (mark := markSig) (storage := storageSig)
    (slots := slotDecl true) (known : Nat := 20) : TraitCase :=
  { name, structs, enums := [maybeDecl, slots], statics, body, expect, sig := { params := [], ret := .owned ret }
    bodies := [("pair_get", pairGetBody), ("acquire", acquireBody), ("known", give "x")]
    fns := [("pair_get", pairGetSig), ("mark", mark), ("storage", storage), ("unmark", unmarkSig), ("place", placeSig), ("forget", memSig .forget), ("acquire", acquireSig),
      ("same", sameSig), ("known", knownSig known), ("load", memSig .load), ("store", memSig .store)] }

/-- Each case, and what its run returns if the core accepts it. -/
def cases : List (TraitCase × Option Int) := [
  (case_ "storage starts with its initializer"
    (acquire "a" "FIRST" (ret 1) <| load "x" "a" <| release "a" "FIRST" <| give "x"), some 7),
  (case_ "storage is not given out twice"
    (acquire "a" "FIRST" (ret 1) <| store "a" 40 <|
      acquire "b" "FIRST" (load "x" "a" <| release "a" "FIRST" <| give "x")
        (release "b" "FIRST" <| release "a" "FIRST" <| ret 2)), some 40),
  (case_ "storage given back holds what was written"
    (acquire "a" "FIRST" (ret 1) <| store "a" 40 <| release "a" "FIRST" <|
      acquire "b" "FIRST" (ret 2) <| load "x" "b" <| release "b" "FIRST" <| give "x"), some 40),
  (case_ "two statics are apart"
    (acquire "a" "FIRST" (ret 1) <| store "a" 40 <|
      acquire "b" "SECOND" (release "a" "FIRST" <| ret 2) <| load "x" "b" <|
      release "a" "FIRST" <| release "b" "SECOND" <| give "x"), some 7),
  (case_ "a static of a type wider than its mark" (ret := u64)
    (acquire "a" "WIDE" (.ret (int 1 64 false) []) (t := u64) <| store "a" 41 (t := u64) (w := 64) <|
      acquire "b" "WIDE" (t := u64) (load "x" "a" (t := u64) <| release "a" "WIDE" (t := u64) <| give "x")
        (release "b" "WIDE" (t := u64) <| release "a" "WIDE" (t := u64) <| .ret (int 2 64 false) [])), some 41),
  (case_ "a static's key is itself" (same "FIRST" "FIRST"), none),
  (case_ "two statics' keys are not known to be equal" (same "FIRST" "SECOND") "core.check.call", none),
  (case_ "storage given back to another static"
    (acquire "a" "FIRST" (ret 1) <| release "a" "SECOND" <| ret 0) "core.check.call", none),
  (case_ "storage never given back"
    (acquire "a" "FIRST" (ret 1) <| ret 0) "core.check.return", none),
  (case_ "a static mut moved out of"
    (let_ "m" (staticMut u8) (.use (.move (.stat "FIRST"))) <| ret 0) "core.check.hold", none),
  (case_ "a static mut written"
    (.assign (.stat "FIRST") (.use (.move (.stat "SECOND"))) <| ret 0) "core.check.assign", none),
  -- Its value says that they are unwritten, which no payload is.
  (case_ "a static mut's storage read without its claim"
    (let_ "x" u8 (.use (.copy (.field (.payload (.field (.stat "FIRST") "storage") "Full") "0"))) <| give "x")
    "core.check.select", none),
  (case_ "an initializer of another type" (ret 0) "core.check.static"
    (statics := [static_ "FIRST" u8 (.const (.bool true))]), none),
  (case_ "a static mut whose place is not a StaticMut" (ret 0) "core.check.static-mut"
    (statics := [static_ "FIRST" u8 (ty := u8)]), none),
  (case_ "a static mut that can be copied" (ret 0) "core.check.static-mut"
    (structs := [{ staticMutDecl with copy := true, plain := true }, placeDecl, turnDecl, heldDecl])
    (slots := { slotDecl true with copy := true }), none),
  -- The fields of the place's type are what the steps read.
  (case_ "a step on another struct" (ret 0) "core.check.prim" (statics := [])
    (structs := [{ staticMutDecl with fields := [("key", .logical (.ty nat) .plain), ("storage", slot T), ("mark", .bool)] },
      placeDecl, turnDecl, heldDecl]), none),
  (case_ "a mark that gives a run-time value more" (ret 0) "core.check.prim"
    (mark := { markSig with ret := .owned (.tuple [.bool, .bool]) }), none),
  (case_ "storage given as a pointer to another type" (ret 0) "core.check.prim"
    (storage := { storageSig with ret := .owned (given u8 selfKey) }), none),
  -- `static.shared`
  (case_ "a shared static is at one address"
    (placeOf "a" (.stat "NEXT") (key "NEXT") <| store "a" 40 <| placeOf "b" (.stat "NEXT") (key "NEXT") <| load "x" "b" <| give "x")
    (statics := [next]), some 40),
  (case_ "a shared static starts with its initializer"
    (placeOf "a" (.stat "NEXT") (key "NEXT") <| load "x" "a" <| give "x") (statics := [next]), some 7),
  (case_ "a shared static's key is itself" (same "NEXT" "NEXT") (statics := [next]), none),
  (case_ "a shared static is not known to be another" (same "NEXT" "LAST") "core.check.call"
    (statics := [next, { next with name := "LAST" }]), none),
  (case_ "a shared static that can be copied" (ret 0) "core.check.static"
    (structs := [staticMutDecl, { placeDecl with copy := true, plain := true }, turnDecl, heldDecl])
    (slots := { slotDecl true with copy := true }) (statics := [next]), none),
  (case_ "a place in the storage of a static mut" (ret 0) "core.check.static-mut"
    (statics := [static_ "FIRST" (place u8) (.place (byte 7))]), none),
  (case_ "a place of another type" (ret 0) "core.check.static"
    (statics := [shared_ "NEXT" u8 (.place (byte 7))]), none),
  (case_ "a place that starts with another type" (ret 0) "core.check.static"
    (statics := [shared_ "NEXT" (place u8) (.place (.const (.bool true)))]), none),
  (case_ "a place without its mark" (ret 0) "core.check.static"
    (statics := [shared_ "NEXT" (place u8) (byte 7)]), none),
  (case_ "a shared static's storage read without its claim"
    (let_ "x" u8 (.use (.copy (.field (.payload (.field (.stat "NEXT") "storage") "Full") "0"))) <| give "x")
    "core.check.select" (statics := [next]), none),
  -- a static with a place for each of its parts
  (case_ "the parts of a shared static are apart"
    (placeOf "a" (.field (.stat "STATS") "0") (part "STATS" 0) <| placeOf "b" (.field (.stat "STATS") "1") (part "STATS" 1) <|
      store "a" 40 <| load "x" "b" <| give "x") (statics := [stats]), some 20),
  (case_ "a part of a shared static is at one address"
    (placeOf "a" (.field (.stat "STATS") "1") (part "STATS" 1) <| store "a" 40 <|
      placeOf "b" (.field (.stat "STATS") "1") (part "STATS" 1) <| load "x" "b" <| give "x") (statics := [stats]), some 40),
  (case_ "an element of a shared static"
    (placeOf "a" (shard 0) (part "SHARDS" 0) <| placeOf "b" (shard 2) (part "SHARDS" 2) <| store "a" 40 <| store "b" 41 <|
      placeOf "c" (shard 2) (part "SHARDS" 2) <| load "x" "c" <| give "x") (statics := [shards]), some 41),
  (case_ "each element of a shared static starts with its initializer"
    (placeOf "a" (shard 1) (part "SHARDS" 1) <| load "x" "a" <| give "x") (statics := [shards]), some 7),
  (case_ "a linear value forgotten"
    (placeOf "a" (.stat "NEXT") (key "NEXT") <| let_ "l" linear (.struct linear [("at", .copy (loc "pa"))] []) <|
      let_ "gone" unit (.call { callee := .fn "forget", types := [linear] } [.val (.move (loc "l"))] [] [] []) <| ret 20)
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl, linearDecl]) (statics := [next]), some 20),
  (case_ "a linear value not forgotten"
    (placeOf "a" (.stat "NEXT") (key "NEXT") <| let_ "l" linear (.struct linear [("at", .copy (loc "pa"))] []) <| ret 20) "core.check.return"
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl, linearDecl]) (statics := [next]), none),
  -- data with parts (`const.expr`)
  (case_ "a struct in a static is known" (known 20 (.field (.stat "LIMITS") "high"))
    (statics := [shared_ "LIMITS" limits tenToTwenty]), some 20),
  (case_ "a struct in a static is not another value" (known 21 (.field (.stat "LIMITS") "high")) "core.check.call"
    (statics := [shared_ "LIMITS" limits tenToTwenty]) (known := 21), none),
  (case_ "a tuple in a static" (known 20 (.field (.field (.stat "BOTH") "1") "high"))
    (statics := [shared_ "BOTH" (.tuple [u64, limits]) (.fields [.const (.int 9 64 false false), tenToTwenty])]), some 20),
  (case_ "a variant in a static"
    (.casePlace false (.stat "CHOICE") "h"
      [("Some", .ret (.copy (.field (.payload (.stat "CHOICE") "Some") "0")) []), ("None", ret 1)])
    (statics := [shared_ "CHOICE" (.named "Maybe" [u8] [] []) (.variant "Some" [byte 20])]), some 20),
  (case_ "an array in a static" (known 20 (.elem (.stat "TABLE") (ixc 1) (embed (numeralLe 2 3))))
    (statics := [shared_ "TABLE" (.array u8 (.lit 3)) (.array [byte 10, byte 20, byte 30])]), some 20),
  (case_ "an array of one value in a static" (known 20 (.elem (.stat "TABLE") (ixc 1) (embed (numeralLe 2 3))))
    (statics := [shared_ "TABLE" (.array u8 (.lit 3)) (.repeated (byte 20))]), some 20),
  (case_ "storage starts with a struct"
    (acquire "a" "LIMITS" (ret 1) (t := limits) <| load "x" "a" (t := limits) <|
      release "a" "LIMITS" (t := limits) <| .ret (.copy (.field (loc "x") "high")) [])
    (statics := [static_ "LIMITS" limits tenToTwenty]), some 20),
  (case_ "storage starts unwritten"
    (acquire "a" "PAGE" (ret 1) (t := slot u8) <| release "a" "PAGE" (t := slot u8) <| ret 20)
    (statics := [static_ "PAGE" (slot u8) (.variant "Empty" [])]), some 20),
  (case_ "data with a part too few" (ret 0) "core.check.static"
    (statics := [shared_ "LIMITS" limits (.fields [byte 10])]), none),
  (case_ "data with a part of another type" (ret 0) "core.check.static"
    (statics := [shared_ "LIMITS" limits (.fields [byte 10, .const (.bool true)])]), none),
  (case_ "data of a variant the type does not have" (ret 0) "core.check.static"
    (statics := [shared_ "CHOICE" (.named "Maybe" [u8] [] []) (.variant "Other" [])]), none),
  (case_ "an array with an element too few" (ret 0) "core.check.static"
    (statics := [shared_ "TABLE" (.array u8 (.lit 3)) (.array [byte 10, byte 20])]), none),
  (case_ "data of a sealed struct" (ret 0) "core.check.static"
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl, { limitsDecl with «sealed» := some "std" }])
    (statics := [shared_ "LIMITS" limits tenToTwenty]), none),
  (case_ "data of a sealed struct that another module writes" (ret 0) "core.check.static"
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl, { limitsDecl with «sealed» := some "std" }])
    (statics := [shared_ "LIMITS" limits (.within "stdlib" tenToTwenty)]), none),
  (case_ "data with a logical part" (ret 0) "core.check.static"
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl,
      { limitsDecl with fields := [("low", u8), ("high", .logical (.ty nat) .plain)] }])
    (statics := [shared_ "LIMITS" limits tenToTwenty]), none),
  (case_ "data of a linear struct" (ret 0) "core.check.static"
    (structs := [staticMutDecl, placeDecl, turnDecl, heldDecl,
      { limitsDecl with linear := true, copy := false, plain := false }])
    (statics := [static_ "LIMITS" limits tenToTwenty]), none),
  -- `static.align`
  (case_ "a static mut aligned to a page"
    (acquire "a" "WIDE" (ret 1) (t := aligned 4096) <| release "a" "WIDE" (t := aligned 4096) <| ret 20)
    (statics := [static_ "WIDE" (aligned 4096) (.fields [byte 10])]), some 20),
  (case_ "a static mut aligned to more than a page" (ret 0) "static.align"
    (statics := [static_ "WIDE" (aligned 8192) (.fields [byte 10])]), none),
  (case_ "a static aligned to a page" (.ret (.copy (.field (.stat "WIDE") "b")) [])
    (statics := [shared_ "WIDE" (aligned 4096) (.fields [byte 10])]), some 10),
  (case_ "a static aligned to more than a page" (ret 0) "static.align"
    (statics := [shared_ "WIDE" (aligned 8192) (.fields [byte 10])]), none),
  (case_ "a static of an array aligned to more than a page" (ret 0) "static.align"
    (statics := [shared_ "WIDE" (.array (aligned 8192) (.lit 2)) (.repeated (.fields [byte 10]))]), none)]

def programs (base : Program) : List (String × Program) :=
  let P := withDecls base
  cases.map fun (t, _) => (s!"static muts, {t.name}", traitProgram P t)

end Proverb.CoreSpec.Kernel.StaticMutLitmus
