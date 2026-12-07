/-
  The Rust ⇄ Proverb bridge type system, as a checkable model.

  Three type languages:
  * `RTy`  — Rust types as rustdoc reports them (elided lifetimes resolved, paths resolved).
  * `PTy`  — the Proverb types the generated `bridge.prvb` declares.
  * `Wire` — the only shapes both compilers agree on: the C ABI plus slices,
             tagged unions and vtables.

  `mapTy` maps a Rust type at a position to a Proverb type and its wire shape,
  or to a `Reason` it cannot cross. It is total and its `match` is exhaustive,
  so every Rust type — including traits, generics and anything rustdoc reports
  that we do not understand (`other`) — has a defined outcome.

  Proved below (see the README for the list).
-/
namespace Bridge

/-! ## 1. Shared vocabulary -/

inductive Scalar | u8 | u16 | u32 | u64 | u128 | usize | i8 | i16 | i32 | i64 | i128 | isize
  | f16 | f32 | f64 | f128 | bool
  deriving DecidableEq, Repr, Inhabited

inductive Mut | shr | excl
  deriving DecidableEq, Repr, Inhabited

/-- Which way a value flows. A call into Rust has arguments flowing `toRust`
and its result `toProverb`; a callback (Rust calls Proverb) is the reverse. -/
inductive Dir | toRust | toProverb
  deriving DecidableEq, Repr, Inhabited

def Dir.flip : Dir → Dir
  | .toRust => .toProverb
  | .toProverb => .toRust

/-- A Rust lifetime, after the generator has resolved elision:
* `call`  — used only by a parameter reference: the borrow lasts for the call;
* `key k` — a lifetime of the signature, which becomes a Proverb `k: Lifetime`;
* `caller` — chosen by the caller: `'static`, or a lifetime no argument
  carries. Rust lets the caller pick any lifetime for it, so the Proverb
  signature gets a fresh lifetime parameter the caller instantiates with a
  lifetime it holds (L3). It can only flow out of Rust: a borrow flowing in
  would have to be `'static`, which Proverb cannot show. -/
inductive Lt | call | key (k : Nat) | caller
  deriving DecidableEq, Repr, Inhabited

/-- May a borrow with lifetime `l` appear where the signature's lifetimes are `K`? -/
def Lt.ok (K : List Nat) : Lt → Bool
  | .call => false
  | .key k => K.contains k
  | .caller => true

/-- Where a type occurs, and which lifetimes `K` a borrow there may use.
A parameter may also be borrowed for the call (a mode). A result or field is
owned, except for `Ref`s tied to a lifetime in `K`. -/
inductive Pos | param (d : Dir) (K : List Nat) | result (d : Dir) (K : List Nat) | field (d : Dir) (K : List Nat)
  deriving DecidableEq, Repr, Inhabited

def Pos.dir : Pos → Dir
  | .param d _ | .result d _ | .field d _ => d

def Pos.K : Pos → List Nat
  | .param _ K | .result _ K | .field _ K => K

def Pos.owning : Pos → Bool
  | .param _ _ => false
  | _ => true

/-- Components of an aggregate are fields: owned, same direction, same lifetimes. -/
def Pos.inner (p : Pos) : Pos := .field p.dir p.K

/-! ## 2. The wire -/

inductive Wire where
  | unit
  | scalar (s : Scalar)
  | handle                                  -- owned pointer to a Rust heap object
  | inline (size align : Nat)               -- opaqueOf bytes with Rust's own layout
  | slice (m : Mut) (e : Scalar)            -- pointer to { data, u32 len }
  | sliceOf (m : Mut) (e : Wire)            -- same, elements of another wire shape
  | ptr (m : Mut) (t : Wire)                -- a pointer (a mode for the call, or a `Ref`)
  | array (t : Wire) (n : Nat)
  | struct_ (fs : List Wire)
  | tagged (vs : List Wire)                 -- { u32 tag, union }; `unit` = no payload
  | fnPtr (ps : List Wire) (r : Wire)
  | vtable (m : Mut) (ms : List (List Wire × Wire)) (owned : Bool)  -- { ctx, &table }
  | inst                                    -- a generic's instance: fixed per instantiation
  deriving Repr, Inhabited

/-! ## 3. Rust types (as rustdoc reports them, elision resolved) -/

inductive IntTy | u8 | u16 | u32 | u64 | u128 | usize | i8 | i16 | i32 | i64 | i128 | isize
  deriving DecidableEq, Repr, Inhabited

/-- A bound on a generic parameter, as far as the bridge cares. -/
inductive Bound
  | tr (id : Nat)           -- a trait in the environment (Fn traits included)
  | asStr | asBytes         -- `AsRef<str>`, `AsRef<[u8]>`
  | intoString              -- `Into<String>`
  | marker                  -- `Send`, `Sync`, `Copy`, `Clone`, `Debug`, `Hash`, `Eq`, `Ord`, …
  | other                   -- anything else: rustc checks it per instance
  deriving DecidableEq, Repr, Inhabited

inductive RTy where
  | unit | never | bool | char
  | int (i : IntTy)
  | float (bits : Nat)
  | str                                     -- unsized
  | slice (t : RTy)                         -- unsized
  | array (t : RTy) (n : Nat)
  | tuple (ts : List RTy)
  | ref (m : Mut) (l : Lt) (t : RTy)
  | rawPtr (m : Mut) (t : RTy)
  | string | cowStr
  | vec (t : RTy)
  | boxed (t : RTy)
  | option (t : RTy)
  | result (t e : RTy)
  | adt (id : Nat) (ls : List Lt) (args : List RTy)  -- lifetime arguments, type arguments
  | dyn (tr : Nat) (send : Bool) (l : Lt := .caller)  -- `dyn Tr [+ Send] [+ 'l]`, unsized; default `'static`
  | implTrait (tr : Nat)                    -- `impl Tr`
  | param (i : Nat) (bounds : List Bound)   -- generic parameter
  | fnPtr (ps : List RTy) (r : RTy)
  | assoc (desc : String)                   -- `<T as Tr>::X`, fixed per instance
  | other (desc : String)                   -- anything else rustdoc can say
  deriving Repr, Inhabited

/-- Instantiate generic parameters (`param i ↦ args[i]`). -/
def RTy.subst (args : List RTy) : RTy → RTy
  | .param i bs => args.getD i (.param i bs)
  | .slice t => .slice (t.subst args)
  | .array t k => .array (t.subst args) k
  | .tuple ts => .tuple (ts.map (·.subst args))
  | .ref m l t => .ref m l (t.subst args)
  | .rawPtr m t => .rawPtr m (t.subst args)
  | .vec t => .vec (t.subst args)
  | .boxed t => .boxed (t.subst args)
  | .option t => .option (t.subst args)
  | .result t e => .result (t.subst args) (e.subst args)
  | .adt id ls as => .adt id ls (as.map (·.subst args))
  | .fnPtr ps r => .fnPtr (ps.map (·.subst args)) (r.subst args)
  | t => t

/-- The lifetimes a type mentions. -/
def RTy.lts : Nat → RTy → List Lt
  | 0, _ => [.call]                       -- too deep to tell: treat as unresolved
  | n + 1, t =>
    match t with
    | .ref _ l u => l :: u.lts n
    | .slice u | .array u _ | .vec u | .boxed u | .option u | .rawPtr _ u => u.lts n
    | .result a b => a.lts n ++ b.lts n
    | .tuple ts => (ts.map (RTy.lts n)).flatten
    | .adt _ ls as => ls ++ (as.map (RTy.lts n)).flatten
    | .fnPtr ps r => (ps.map (RTy.lts n)).flatten ++ r.lts n
    | .dyn _ _ .caller => []                  -- `'static`: the object owns what it holds
    | .dyn _ _ l => [l]
    | _ => []

def Lt.keyOf : Lt → Option Nat
  | .key k => some k
  | _ => none

/-- The lifetimes of a signature's parameters: what its result may borrow. -/
def sigKeys (ps : List RTy) : List Nat :=
  ((ps.map (RTy.lts 40)).flatten).filterMap Lt.keyOf

inductive AdtKind | struct_ | enum_ | union_
  deriving DecidableEq, Repr, Inhabited

structure Field where
  pub_ : Bool
  ty : RTy
  deriving Repr, Inhabited

/-- What rustdoc and the layout pass say about a struct, enum or union. -/
structure Adt where
  name : String
  kind : AdtKind
  variants : List (List Field)          -- a struct or union has exactly one
  lifetimes : Bool := false             -- has lifetime parameters: it borrows
  copy : Bool := false
  needsDrop : Bool := false             -- has drop glue (from the layout pass)
  dropImpl : Bool := false              -- has its own `impl Drop`
  size : Nat := 0
  align : Nat := 1
  reprC : Bool := false                 -- `#[repr(C)]`: Rust lays it out as C does, as Proverb does
  deriving Repr, Inhabited

inductive Recv | ref (m : Mut) | value | none
  deriving DecidableEq, Repr, Inhabited

structure Method where
  name : String
  recv : Recv
  params : List RTy
  ret : RTy
  generic : Bool := false
  recvLt : Lt := .call          -- the receiver's lifetime: a key when the result borrows it
  provided : Bool := false      -- has a default body in Rust
  deriving Repr, Inhabited

structure Trait where
  name : String
  methods : List Method
  supers : List Nat := []
  isFn : Bool := false       -- `Fn`, `FnMut`, `FnOnce`: a closure (N7)
  deriving Repr, Inhabited

/-- How a Rust struct/enum/union crosses (chosen by defaults or `notes.toml`). -/
inductive Strategy | boxed | inline | mirror
  deriving DecidableEq, Repr, Inhabited

/-- Assumptions beyond what the spike implements. All off is the implemented
baseline (plus `U128`/`I128`, which need only the bridge runtime). -/
structure Caps where
  lifetimes : Bool := false     -- L: Rust lifetimes become `Lifetime`s; borrows cross as `Ref<k, T>`
  toRust : Bool := false        -- G: generics instantiate at `ToRust`/`FromRust` types, per instance
  closures : Bool := false      -- N7: a Proverb closure crosses as { fn, ctx }
  never : Bool := false         -- N2: `!` is Proverb's `!`
  inlineSlices : Bool := false  -- N8: `&[T]` of an inline `T` is zero-copy
  copySlices : Bool := false    -- N9: `&[T]` of a handle type is copied in (and out for `&mut`)
  mutStr : Bool := false        -- N10: `&mut str` crosses like `&mut [u8]`
  statics : Bool := false       -- S: a `'static` borrow into Rust is a `Ref<Static, T>` (with L)
  wideLen : Bool := false       -- W: Proverb's `str`/slice length is `usize`, so `Ref<k, str>` is Rust's `&str`
  halfQuad : Bool := false      -- F: Proverb has `f16` and `f128` (IEEE binary16, binary128)
  anyValues : Bool := false     -- D: Proverb trait values (RFC 0012): generic methods through dictionaries
  contracts : Bool := false     -- C: this function has a contract: raw pointers in are `Ptr`s it accounts for
  deriving Repr, Inhabited

def Caps.all : Caps := ⟨true, true, true, true, true, true, true, true, true, true, true, false⟩

structure Env where
  adts : List (Nat × Adt)
  traits : List (Nat × Trait)
  strategy : Nat → Strategy := fun _ => .boxed
  caps : Caps := {}

/-- May a caller-chosen (`'static`) borrow flow into Rust? Only from a Proverb
static or an explicitly leaked value, as `Ref<Static, T>` (S, with L). -/
def Env.staticIn (E : Env) : Bool := E.caps.statics && E.caps.lifetimes

def Env.adt (E : Env) (id : Nat) : Option Adt := E.adts.lookup id
def Env.trait (E : Env) (id : Nat) : Option Trait := E.traits.lookup id

/-! ## 4. Proverb types (what `bridge.prvb` declares) -/

inductive PTy where
  | unit
  | never                                           -- `!` (N2)
  | scalar (s : Scalar)
  | handle (name : String)                          -- linear struct { h: u64 }
  | inlineT (name : String) (size align : Nat) (copy lin : Bool)
  | str (m : Mut)                                   -- mode `&str`: a parameter only
  | slice (m : Mut) (e : Scalar)                    -- mode `&[s]`: a parameter only
  | sliceOf (m : Mut) (e : PTy)                     -- mode `&[T]`: a parameter only
  | ref (m : Mut) (t : PTy)                         -- mode `&T`: a parameter only
  | lent (l : Lt) (m : Mut) (t : PTy)               -- `Ref<k, T>` / `RefMut<k, T>`
  | lentStr (l : Lt) (m : Mut)                      -- `Ref<k, str>`
  | lentSlice (l : Lt) (m : Mut) (e : Scalar)       -- `Ref<k, [s]>`
  | lentSliceOf (l : Lt) (m : Mut) (e : PTy)        -- `Ref<k, [T]>`
  | borrowing (name : String) (ls : List Lt)        -- linear `Captures<k>`: holds its borrows
  | lentImpl (l : Lt) (tr : String) (m : Mut) (ms : List (List PTy × PTy))  -- `Ref<k, T>`, `T: Tr`, kept by Rust
  | array (t : PTy) (n : Nat)
  | struct_ (name : String) (fs : List PTy) (lin : Bool)
  | enum_ (name : String) (vs : List PTy) (lin : Bool)
  | fnPtr (ps : List PTy) (r : PTy)                 -- a Proverb function Rust may call
  | implRef (tr : String) (m : Mut) (ms : List (List PTy × PTy))   -- `&T` / `&mut T`, `T: Tr`
  | implOwned (tr : String) (ms : List (List PTy × PTy)) (send : Bool) -- `T: Tr` moved to Rust
  | generic (name : String)                         -- `T: ToRust`/`FromRust`, per instance (G)
  | addr (m : Mut)                                  -- `Option<Ptr<T>>`: an address that grants nothing
  deriving Repr, Inhabited

/-- Must the Proverb value be consumed explicitly (never silently dropped)? -/
def PTy.lin : PTy → Bool
  | .handle _ => true
  | .inlineT _ _ _ _ l => l
  | .array t _ => t.lin
  | .struct_ _ _ l => l
  | .enum_ _ _ l => l
  | .implOwned _ _ _ => true
  | .borrowing _ _ => true
  | _ => false

/-! ## 5. Why a type cannot cross -/

inductive Reason where
  | unsized | never | unsupportedFloat | rawPointer
  | borrowedResult                    -- a call-scoped borrow in a result or field
  | lifetimeNotInScope                -- a borrow of a lifetime no argument has
  | borrowsLifetime (what : String)   -- a type that borrows, without L
  | unresolvedParam | assocProjection
  | refToRef | mutStr | sliceOfNonScalar | keyedTraitObject
  | notSameLayout                   -- a view needs the pointee laid out as Rust lays it out
  | unsafeNeedsContract             -- an `unsafe fn`: crosses only with a contract (trusted)
  | callerLifetimeArgument          -- a `'static` (or caller-chosen) borrow flowing into Rust
  | notObjectSafe (tr m : String)
  | traitMethod (tr m : String) (why : Reason)
  | implTraitPosition
  | unknownAdt (id : Nat) | unknownTrait (id : Nat)
  | mirrorUnion (adt : String) | mirrorDrop (adt : String) | mirrorPrivate (adt : String)
  | inlineLayout (adt : String)
  | fnPtrResult
  | closureUnsupported                -- needs N7
  | other (desc : String)
  | tooDeep
  deriving Repr, Inhabited

/-- A short label for a reason, for tallies. -/
partial def Reason.kind : Reason → String
  | .traitMethod _ _ r => "trait method: " ++ r.kind
  | r => String.ofList (((toString (repr r)).replace "Bridge.Reason." "").toList.takeWhile (· ≠ ' '))

abbrev Res (α : Type) := Except Reason α
abbrev PW := PTy × Wire

def anyLin (l : List PW) : Bool := l.any (·.1.lin)

/-- An enum variant's payload: nothing, its one field, or a tuple of fields. -/
def payload : List PW → PW
  | [] => (.unit, .unit)
  | [f] => f
  | fs => (.struct_ "tuple" (fs.map (·.1)) (anyLin fs), .struct_ (fs.map (·.2)))

def wrapErr {α : Type} (f : Reason → Reason) : Res α → Res α
  | .error e => .error (f e)
  | .ok a => .ok a

/-- A trait's methods, supertraits included. -/
def traitMethods (E : Env) : Nat → Nat → Res (String × List Method)
  | 0, _ => .error .tooDeep
  | k + 1, tr =>
      match E.trait tr with
      | none => .error (.unknownTrait tr)
      | some T => do
          let sups ← T.supers.mapM (traitMethods E k)
          pure (T.name, T.methods ++ (sups.map (·.2)).flatten)

/-! ## 6. The mapping -/

/-- 128-bit values cross as two `u64` halves: RFC 0009 makes no C ABI promise
for Proverb's `u128`/`i128`, and Rust's `f128` has no stable one. Each side
splits and joins arithmetically (A14). -/
def halves : List Wire := [.scalar .u64, .scalar .u64]

/-- Rust types that need no recursion. -/
def leaf (E : Env) : RTy → Res PW
  | .unit => .ok (.unit, .unit)
  | .never => if E.caps.never then .ok (.never, .unit) else .error .never
  | .bool => .ok (.scalar .bool, .scalar .bool)
  | .char => .ok (.scalar .u32, .scalar .u32)              -- checked when flowing to Rust
  | .int .u8 => .ok (.scalar .u8, .scalar .u8)
  | .int .u16 => .ok (.scalar .u16, .scalar .u16)
  | .int .u32 => .ok (.scalar .u32, .scalar .u32)
  | .int .u64 => .ok (.scalar .u64, .scalar .u64)
  | .int .usize => .ok (.scalar .usize, .scalar .usize)
  | .int .i8 => .ok (.scalar .i8, .scalar .i8)
  | .int .i16 => .ok (.scalar .i16, .scalar .i16)
  | .int .i32 => .ok (.scalar .i32, .scalar .i32)
  | .int .i64 => .ok (.scalar .i64, .scalar .i64)
  | .int .isize => .ok (.scalar .isize, .scalar .isize)
  | .int .u128 => .ok (.scalar .u128, .struct_ halves)       -- RFC 0009 types; two `u64` on the wire
  | .int .i128 => .ok (.scalar .i128, .struct_ halves)
  | .float b =>
    if b = 32 then .ok (.scalar .f32, .scalar .f32)
    else if b = 64 then .ok (.scalar .f64, .scalar .f64)
    else if b = 16 then                                       -- F: Proverb `f16`; else its bits
      if E.caps.halfQuad then .ok (.scalar .f16, .scalar .f16) else .ok (.scalar .u16, .scalar .u16)
    else if b = 128 then
      if E.caps.halfQuad then .ok (.scalar .f128, .struct_ halves) else .ok (.scalar .u128, .struct_ halves)
    else .error .unsupportedFloat
  | .str | .slice _ | .dyn _ _ _ => .error .unsized
  | .rawPtr _ _ => .error .rawPointer
  | .string | .cowStr => .ok (.handle "RString", .handle)
  | .param i _ => if E.caps.toRust then .ok (.generic ("T" ++ toString i), .inst) else .error .unresolvedParam
  | .assoc d => if E.caps.toRust then .ok (.generic d, .inst) else .error .assocProjection
  | .other d => .error (.other d)
  | .array _ _ | .tuple _ | .ref _ _ _ | .vec _ | .boxed _ | .option _ | .result _ _
  | .adt _ _ _ | .implTrait _ | .fnPtr _ _ => .error (.other "internal: not a leaf")

/-- The trait a bound list commits to, if any. -/
def boundTrait : List Bound → Option Nat
  | [] => none
  | .tr id :: _ => some id
  | _ :: bs => boundTrait bs

/-- What a reference points at, as far as the mapping cares. -/
inductive RefKind | str | slice (e : RTy) | trait (tr : Nat) | ref | sized

def refKind : RTy → RefKind
  | .str => .str
  | .slice e => .slice e
  | .dyn tr _ _ => .trait tr
  | .implTrait tr => .trait tr
  | .param _ bs =>                       -- `&T` with `T: Tr` is `&impl Tr`
    match boundTrait bs with
    | some tr => .trait tr
    | none => .sized
  | .ref _ _ _ => .ref
  | _ => .sized

def traitOf : RTy → Option Nat
  | .dyn tr _ _ => some tr
  | .implTrait tr => some tr
  | _ => none

def isScalarTy : RTy → Bool
  | .int _ | .bool | .char | .float _ => true
  | _ => false

def isInline : PTy → Bool
  | .inlineT .. => true
  | _ => false

def isHandle : PTy → Bool
  | .handle _ => true
  | _ => false

/-- Does Proverb hold a value of Rust type `t` with exactly the bytes Rust would
(size, alignment, field offsets, valid bit patterns)? Then a pointer to it,
or to a run of them, is a view: `&T`, `&[T]` and `&&T` need no conversion.

* scalars: Proverb's own; `usize`/`isize` are target width in both. `char` is
  not, since a Proverb `u32` may hold a value Rust must never see as `char`.
  128-bit values are not, since RFC 0009 keeps their layout internal;
* references to sized values: one address. To `str`/`[T]`: with W;
* arrays of such elements;
* inline values: Proverb stores Rust's own bytes;
* `#[repr(C)]` structs and enums whose fields all qualify: C layout is
  Proverb's layout (A6);
* a generic parameter: decided per instance (G).

Everything else (tuples, `Option`, Rust's own collections, mirrors of
`repr(Rust)` types, handles) is converted, or crosses as a handle. -/
def RTy.same (E : Env) : Nat → RTy → Bool
  | 0, _ => false
  | n + 1, t =>
    match t with
    | .unit | .bool => true
    | .int .u128 | .int .i128 => false
    | .int _ => true
    | .float b => b = 32 ∨ b = 64 ∨ (b = 16 ∧ E.caps.halfQuad)
    | .ref _ _ u =>
      match u with
      | .str | .slice _ => E.caps.wideLen
      | .dyn _ _ _ => false
      | _ => true
    | .array u _ => RTy.same E n u
    | .adt id _ args =>
      match E.adt id with
      | none => false
      | some a =>
        if E.strategy id = .inline then true
        else a.reprC && E.strategy id = .mirror && a.kind != .union_ &&
          a.variants.all (·.all (fun f => RTy.same E n (f.ty.subst args)))
    | .param _ _ => E.caps.toRust
    | _ => false

/-- May `&[T]` cross? As a view when `T` has Rust's layout; otherwise (N9)
element by element: handles cloned, mirrored values converted, `Ref`
descriptors rebuilt; `&mut` copies back. -/
def sliceElemOk (E : Env) (n : Nat) (e : RTy) : Bool := RTy.same E n e || E.caps.copySlices

/-- The lifetime bound of a trait object (`'static` by default). -/
def dynLt : RTy → Lt
  | .dyn _ _ l => l
  | _ => .caller

def splitSigs (sigs : List (List PW × PW)) : List (List PTy × PTy) × List (List Wire × Wire) :=
  (sigs.map fun s => (s.1.map (·.1), s.2.1), sigs.map fun s => (s.1.map (·.2), s.2.2))

/-- Look up a trait's methods, refusing closures unless N7 holds. -/
def traitFor (E : Env) (n tr : Nat) : Res (String × List Method) :=
  match E.trait tr with
  | some T => if T.isFn ∧ !E.caps.closures then .error .closureUnsupported else traitMethods E n tr
  | none => .error (.unknownTrait tr)

/-- The lifetimes of an opaqueOf type's contents: none (`some []`), resolved
lifetimes (`some ls`), or an unresolved one (`none`). -/
def contentLts (n : Nat) (ts : List RTy) : Option (List Lt) :=
  let ls := (ts.map (RTy.lts n)).flatten
  if ls.contains .call then none else some ls

def isDyn : RTy → Bool
  | .dyn _ _ _ => true
  | _ => false

/-- G at a Rust type: a generic argument whose trait a Proverb object cannot
implement (not object safe, unknown, …) is instantiated only at Rust types
that implement it, each instance checked by rustc. Not for closures: their
useful instances are Proverb closures (N7). -/
def isFnTrait (E : Env) (tr : Nat) : Bool := (E.trait tr).any (·.isFn)

def instOr (E : Env) (tr : Nat) (r : Reason) : Res PW :=
  if E.caps.toRust ∧ !isFnTrait E tr then .ok (.generic "rust instance", .inst) else .error r

def refInstOr (E : Env) (tr : Nat) (m : Mut) (u : RTy) (r : Reason) : Res PW :=
  if E.caps.toRust ∧ !isFnTrait E tr ∧ !isDyn u then .ok (.ref m (.generic "rust instance"), .ptr m .inst)
  else .error r

mutual

def mapTy (E : Env) : Nat → Pos → RTy → Res PW
  | 0, _, _ => .error .tooDeep
  | n + 1, p, t =>
    match t with
    | .array e k =>
      match mapTy E n p.inner e with
      | .error r => .error r
      | .ok (a, w) => .ok (.array a k, .array w k)
    | .tuple ts =>
      match mapTys E n p.inner ts with
      | .error r => .error r
      | .ok fs => .ok (.struct_ "tuple" (fs.map (·.1)) (anyLin fs), .struct_ (fs.map (·.2)))
    | .ref m l u => mapRef E n p m l u
    | .vec e => opaqueOf E p "RVec" (contentLts n [e])
    | .boxed e => mapBoxed E n p e
    | .option e =>
      match mapTy E n p.inner e with
      | .error r => .error r
      | .ok (a, w) => .ok (.enum_ "Option" [.unit, a] a.lin, .tagged [.unit, w])
    | .result ok err =>
      match mapTy E n p.inner ok, mapTy E n p.inner err with
      | .ok (a, w), .ok (b, v) => .ok (.enum_ "Result" [a, b] (a.lin || b.lin), .tagged [w, v])
      | .error r, _ => .error r
      | _, .error r => .error r
    | .adt id ls args => mapAdt E n p id ls args
    | .implTrait tr => mapImpl E n p tr
    | .param i bs =>
      match p, boundTrait bs with
      | .param .toRust _, some tr => if E.caps.toRust then mapImpl E n p tr else leaf E (.param i bs)
      | .param .toRust _, none =>
        if E.caps.toRust ∧ (bs.contains .asStr ∨ bs.contains .intoString) then .ok (.str .shr, .slice .shr .u8)
        else if E.caps.toRust ∧ bs.contains .asBytes then .ok (.slice .shr .u8, .slice .shr .u8)
        else leaf E (.param i bs)
      | _, _ => leaf E (.param i bs)
    | .rawPtr m _ =>                                 -- an address out of Rust grants nothing (A26)
      if p.dir = .toProverb ∨ E.caps.contracts then .ok (.addr m, .ptr m .unit) else .error .rawPointer
    | .fnPtr ps r =>
      match p with
      | .param .toRust _ =>                          -- a Proverb function Rust may call
        match mapSig E n .toProverb [] ps r with
        | .error e => .error e
        | .ok (as, b) => .ok (.fnPtr (as.map (·.1)) b.1, .fnPtr (as.map (·.2)) b.2)
      | _ =>                                         -- a Rust fn pointer: a handle the shim calls
        match mapSig E n .toRust [] ps r with
        | .error e => .error e
        | .ok _ => .ok (.handle "RFn", .handle)
    | t => leaf E t

/-- A reference. With a `call` lifetime in a parameter it is a mode; with a
signature lifetime it is a `Ref<k, T>` (L); elsewhere only a scalar is copied. -/
def mapRef (E : Env) : Nat → Pos → Mut → Lt → RTy → Res PW
  | 0, _, _, _, _ => .error .tooDeep
  | n + 1, p, m, l, u =>
    if p.owning ∧ m = .shr ∧ isScalarTy u then mapTy E n p.inner u   -- copied out
    else if l = .caller ∧ p.dir = .toRust ∧ !E.staticIn then .error .callerLifetimeArgument
    else if E.caps.lifetimes ∧ l ≠ .call then
      if !(l.ok p.K) then .error .lifetimeNotInScope else
      match refKind u with
      | .str => if m = .shr ∨ E.caps.mutStr then .ok (.lentStr l m, .slice m .u8) else .error .mutStr
      | .slice e =>
        match mapTy E n p.inner e with
        | .ok (.scalar sc, _) => .ok (.lentSlice l m sc, .slice m sc)
        | .ok (a, w) => if sliceElemOk E n e then .ok (.lentSliceOf l m a, .sliceOf m w) else .error .sliceOfNonScalar
        | .error r => .error r
      | .trait tr =>                                 -- a Proverb object Rust keeps while `k` lives
        if p.dir = .toRust then
          match traitFor E n tr with
          | .error r => .error r
          | .ok (nm, ms) =>
            match mapMethods E n .toProverb false nm ms with
            | .error r => .error r
            | .ok sigs => .ok (.lentImpl l nm m (splitSigs sigs).1, .vtable m (splitSigs sigs).2 false)
        else                                         -- a Rust object lent to Proverb: boxed fat pointer
          match traitFor E n tr with
          | .error r => .error r
          | .ok (nm, ms) =>
            match mapMethods E n .toRust false nm ms with
            | .error r => .error r
            | .ok _ => .ok (.borrowing ("&dyn " ++ nm) [l], .handle)
      | .ref =>                                      -- `&&T`: a pointer to a `Ref`
        match mapTy E n p.inner u with
        | .error r => .error r
        | .ok (a, w) => if !RTy.same E n u then .error .notSameLayout else .ok (.lent l m a, .ptr m w)
      | .sized =>
        match mapTy E n p.inner u with
        | .error r => .error r
        | .ok (a, w) => .ok (.lent l m a, .ptr m w)
    else
    match p with
    | .param _ _ =>                                  -- a mode: borrowed for the call
      match refKind u with
      | .str => if m = .shr ∨ E.caps.mutStr then .ok (.str m, .slice m .u8) else .error .mutStr
      | .slice e =>
        match mapTy E n p.inner e with
        | .ok (.scalar s, _) => .ok (.slice m s, .slice m s)
        | .ok (a, w) => if sliceElemOk E n e then .ok (.sliceOf m a, .sliceOf m w) else .error .sliceOfNonScalar
        | .error r => .error r
      | .trait tr =>
        if p.dir = .toProverb then                   -- a callback given a Rust object for the call
          match traitFor E n tr with
          | .error r => .error r
          | .ok (nm, ms) =>
            match mapMethods E n .toRust false nm ms with
            | .error r => .error r
            | .ok _ => .ok (.ref m (.handle ("&dyn " ++ nm)), .ptr m .handle)
        else                                         -- `&dyn Tr`: a Proverb object behind a vtable
        match traitFor E n tr with
        | .error r => refInstOr E tr m u r
        | .ok (nm, ms) =>
          match mapMethods E n .toProverb false nm ms with
          | .error r => refInstOr E tr m u r
          | .ok sigs => .ok (.implRef nm m (splitSigs sigs).1, .vtable m (splitSigs sigs).2 false)
      | .ref =>                                      -- `&&T`: a mode on a `Ref`
        match mapTy E n p.inner u with
        | .error r => .error r
        | .ok (a, w) => if !RTy.same E n u then .error .notSameLayout else .ok (.ref m a, .ptr m w)
      | .sized =>                                    -- the pointee is held by Proverb
        match mapTy E n p u with
        | .error r => .error r
        | .ok (a, w) => .ok (.ref m a, .ptr m w)
    | _ => .error .borrowedResult

/-- An opaqueOf owned Rust value (`Vec`, `Box`, a boxed struct): a handle, or with
L a `borrowing` handle holding the lifetimes of what it contains. -/
def opaqueOf (E : Env) (p : Pos) (nm : String) : Option (List Lt) → Res PW
  | some [] => .ok (.handle nm, .handle)
  | some ls =>
    if E.caps.lifetimes ∧ ls.all (·.ok p.K) ∧ ¬(ls.contains .caller ∧ p.dir = .toRust ∧ !E.staticIn) then
      .ok (.borrowing nm ls, .handle)
    else .error (.borrowsLifetime nm)
  | none => .error (.borrowsLifetime nm)

def mapBoxed (E : Env) : Nat → Pos → RTy → Res PW
  | 0, _, _ => .error .tooDeep
  | n + 1, p, e =>
    match traitOf e with
    | some tr =>
      match traitFor E n tr with
      | .error r => .error r
      | .ok (nm, ms) =>
        match p with
        | .param .toRust _ =>                        -- a Proverb object moved into Rust
          match mapMethods E n .toProverb true nm ms with
          | .error r => .error r
          | .ok sigs => .ok (.implOwned nm (splitSigs sigs).1 true, .vtable .excl (splitSigs sigs).2 true)
        | _ =>                                       -- a Rust object Proverb calls into
          match mapMethods E n .toRust false nm ms with
          | .error r => .error r
          | .ok _ =>                                 -- `+ 'a`: it borrows, so the handle holds `a`
            match dynLt e with
            | .caller => .ok (.handle ("Box<dyn " ++ nm ++ ">"), .handle)
            | l => opaqueOf E p ("Box<dyn " ++ nm ++ ">") (some [l])
    | none => opaqueOf E p "RBox" (contentLts n [e])

def mapImpl (E : Env) : Nat → Pos → Nat → Res PW
  | 0, _, _ => .error .tooDeep
  | n + 1, p, tr =>
    match p with
    | .param .toRust _ =>                            -- `impl Tr` argument: a Proverb object
      match traitFor E n tr with
      | .error r => instOr E tr r
      | .ok (nm, ms) =>
        match mapMethods E n .toProverb true nm ms with
        | .error r => instOr E tr r
        | .ok sigs => .ok (.implOwned nm (splitSigs sigs).1 false, .vtable .excl (splitSigs sigs).2 true)
    | .result .toProverb K =>                        -- `-> impl Tr` captures every input lifetime
      match traitFor E n tr with
      | .error r => .error r
      | .ok (nm, ms) =>
        match mapMethods E n .toRust false nm ms with
        | .error r => .error r
        | .ok _ => opaqueOf E p ("impl " ++ nm) (some (K.map .key))
    | .param .toProverb _ =>                         -- a callback given `impl Tr`: a Rust value (D)
      if E.caps.anyValues then .ok (.handle "impl", .handle) else .error .implTraitPosition
    | _ => .error .implTraitPosition

def mapAdt (E : Env) : Nat → Pos → Nat → List Lt → List RTy → Res PW
  | 0, _, _, _, _ => .error .tooDeep
  | n + 1, p, id, ls, args =>
    match E.adt id with
    | none => .error (.unknownAdt id)
    | some a =>
      if a.lifetimes ∧ ls = [] then .error (.borrowsLifetime a.name) else  -- lifetimes not reported
      match contentLts n args with
      | none => .error (.borrowsLifetime a.name)
      | some als =>
      if ls ≠ [] ∨ als ≠ [] then opaqueOf E p a.name (some (ls ++ als)) else
      match E.strategy id with
      | .boxed => .ok (.handle a.name, .handle)
      | .inline =>
        if 0 < a.size ∧ a.size % 4 = 0 ∧ a.align ≤ (if a.size % 8 = 0 then 8 else 4) then
          .ok (.inlineT a.name a.size (if a.size % 8 = 0 then 8 else 4) a.copy a.needsDrop,
               .inline a.size (if a.size % 8 = 0 then 8 else 4))
        else .error (.inlineLayout a.name)
      | .mirror =>
        if a.kind = .union_ then .error (.mirrorUnion a.name)
        else if a.dropImpl then .error (.mirrorDrop a.name)
        else if !(a.variants.all (·.all (·.pub_))) then .error (.mirrorPrivate a.name)
        else if a.kind = .struct_ then
          match mapTys E n p.inner ((a.variants.headD []).map (·.ty.subst args)) with
          | .error r => .error r
          | .ok fs => .ok (.struct_ a.name (fs.map (·.1)) (a.needsDrop || anyLin fs), .struct_ (fs.map (·.2)))
        else
          match mapVars E n p.inner (a.variants.map (·.map (·.ty.subst args))) with
          | .error r => .error r
          | .ok vs => .ok (.enum_ a.name (vs.map (·.1)) (a.needsDrop || anyLin vs), .tagged (vs.map (·.2)))

def mapTys (E : Env) : Nat → Pos → List RTy → Res (List PW)
  | 0, _, _ => .error .tooDeep
  | _ + 1, _, [] => .ok []
  | n + 1, p, t :: ts =>
    match mapTy E n p t, mapTys E n p ts with
    | .ok a, .ok as => .ok (a :: as)
    | .error r, _ => .error r
    | _, .error r => .error r

def mapVars (E : Env) : Nat → Pos → List (List RTy) → Res (List PW)
  | 0, _, _ => .error .tooDeep
  | _ + 1, _, [] => .ok []
  | n + 1, p, v :: vs =>
    match mapTys E n p v, mapVars E n p vs with
    | .ok fs, .ok rest => .ok (payload fs :: rest)
    | .error r, _ => .error r
    | _, .error r => .error r

/-- A signature in direction `d`: a call into Rust (`toRust`) or a callback
or vtable method (`toProverb`). The same translation both ways: the
result may borrow the lifetimes the parameters carry, plus `extra` (the
receiver's). Only who supplies `Alive(k)` differs: the Proverb caller for a
call into Rust; for a callback, the trusted shim, with a key fresh for the
call (higher-ranked) or the key the object was lent under. -/
def mapSig (E : Env) : Nat → Dir → List Nat → List RTy → RTy → Res (List PW × PW)
  | 0, _, _, _, _ => .error .tooDeep
  | n + 1, d, extra, ps, r =>
    match mapTys E n (.param d (extra ++ sigKeys ps)) ps,
          mapTy E n (.result d.flip (extra ++ sigKeys ps)) r with
    | .ok as, .ok b => .ok (as, b)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- Methods reached through a vtable: object safe, with a borrowed receiver,
or a by-value receiver when the object is owned by the caller (`FnOnce`).
A Proverb object implements only the methods without a default body
(`toProverb`); the rest keep Rust's default. -/
def mapMethods (E : Env) : Nat → Dir → Bool → String → List Method → Res (List (List PW × PW))
  | 0, _, _, _, _ => .error .tooDeep
  | _ + 1, _, _, _, [] => .ok []
  | n + 1, d, owned, tr, m :: ms =>
    if m.provided ∧ d = .toProverb then mapMethods E n d owned tr ms
    else if (m.generic ∧ !E.caps.anyValues) ∨ (m.recv = .value ∧ !owned) ∨ m.recv = .none then
      .error (.notObjectSafe tr m.name)
    else
      match wrapErr (.traitMethod tr m.name) (mapSig E n d m.recvLt.keyOf.toList m.params m.ret),
            mapMethods E n d owned tr ms with
      | .ok s, .ok rest => .ok (s :: rest)
      | .error r, _ => .error r
      | _, .error r => .error r

end

/-- A call from Proverb into Rust: the entry point for a bridged function.
The result may borrow only from lifetimes the parameters carry. -/
def mapCall (E : Env) (n : Nat) (ps : List RTy) (r : RTy) : Res (List PW × PW) :=
  let K := sigKeys ps
  match mapTys E n (.param .toRust K) ps, mapTy E n (.result .toProverb K) r with
  | .ok as, .ok b => .ok (as, b)
  | .error e, _ => .error e
  | _, .error e => .error e

/-- An `unsafe fn` crosses only with a contract: a precondition the Proverb
caller proves, stated as a trusted declaration (A27). Without one it is refused. -/
def mapFn (E : Env) (n : Nat) (isUnsafe hasContract : Bool) (ps : List RTy) (r : RTy) : Res (List PW × PW) :=
  if isUnsafe ∧ !hasContract then .error .unsafeNeedsContract
  else mapCall { E with caps := { E.caps with contracts := hasContract } } n ps r

/-- G with any instance, references included: a generic signature is mapped
per instance, after substitution. An instance's lifetimes are then keys like
any other: a `Vec<T>` at `T = &'k str` is a handle holding `k`. -/
def mapInstance (E : Env) (n : Nat) (ps : List RTy) (r : RTy) (args : List RTy) : Res (List PW × PW) :=
  mapCall E n (ps.map (·.subst args)) (r.subst args)

/-- A static proxy: a Proverb type implementing a trait that is not object
safe because of static methods or `-> Self` (`Default`, `FromStr`, a codec's
`read`). The shim emits `impl Tr for PvT`, each method calling an exported
Proverb function; `Self` is the instance (G). Used where Rust is generic over
`T: Tr`, never behind a vtable. Generic methods need trait values (D): the
Proverb side is compiled with dictionaries, and the shim passes each Rust type
argument as a value of a Proverb handle type that erases it. -/
def mapProxy (E : Env) (n : Nat) (tr : String) (ms : List Method) : Res (List (List PW × PW)) :=
  (ms.filter (!·.provided)).mapM fun m =>
    if m.generic ∧ !E.caps.anyValues then .error (.notObjectSafe tr m.name)
    else wrapErr (.traitMethod tr m.name) (mapSig E n .toProverb m.recvLt.keyOf.toList m.params m.ret)

/-- Can a Proverb type implement trait `tr`? Behind a vtable, or (with G)
through a static proxy. -/
def implementable (E : Env) (n : Nat) (tr : Nat) : Res Unit :=
  match traitFor E n tr with
  | .error r => .error r
  | .ok (nm, ms) =>
    match mapMethods E n .toProverb true nm ms with
    | .ok _ => .ok ()
    | .error r =>
      if E.caps.toRust then
        match mapProxy E n nm ms with
        | .ok _ => .ok ()
        | .error r' => .error r'
      else .error r

/-- The lifetimes a Proverb type mentions. A generated function `needs(&Alive(k))`
for every key its parameters and result mention: Rust may read through any of
them during the call. -/
partial def PTy.keys : PTy → List Lt
  | .lent l _ t => l :: t.keys
  | .lentStr l _ | .lentSlice l _ _ => [l]
  | .lentSliceOf l _ e => l :: e.keys
  | .lentImpl l _ _ _ => [l]
  | .borrowing _ ls => ls
  | .array t _ | .ref _ t | .sliceOf _ t => t.keys
  | .struct_ _ fs _ | .enum_ _ fs _ => (fs.map PTy.keys).flatten
  | _ => []

def callNeeds (sig : List PW × PW) : List Nat :=
  ((sig.1.map (·.1.keys)).flatten ++ sig.2.1.keys).filterMap Lt.keyOf

/-! ## 7. Properties -/

theorem Pos.inner_owning (p : Pos) : p.inner.owning = true := by
  cases p <;> rfl

theorem Pos.inner_K (p : Pos) : p.inner.K = p.K := by
  cases p <;> rfl

theorem anyLin_of_mem {l : List PW} {x : PW} (h : x ∈ l) (hx : x.1.lin = true) :
    anyLin l = true := by
  unfold anyLin; rw [List.any_eq_true]; exact ⟨x, h, hx⟩

/-! ### T1: in a result or field, every borrow is a `Ref` of a signature lifetime -/

/-- Safe to hold in an owned position whose borrows may use lifetimes `K`:
no call-scoped borrow (mode) anywhere, and every `Ref` or borrowing handle
uses a lifetime in `K` or one the caller chose. -/
inductive Escapes (K : List Nat) : PTy → Prop
  | unit : Escapes K .unit
  | never : Escapes K .never
  | scalar : Escapes K (.scalar s)
  | handle : Escapes K (.handle nm)
  | inlineT : Escapes K (.inlineT nm sz al c l)
  | generic : Escapes K (.generic nm)
  | array : Escapes K t → Escapes K (.array t k)
  | struct_ : (∀ f ∈ fs, Escapes K f) → Escapes K (.struct_ nm fs l)
  | enum_ : (∀ v ∈ vs, Escapes K v) → Escapes K (.enum_ nm vs l)
  | fnPtr : Escapes K (.fnPtr ps r)
  | implOwned : Escapes K (.implOwned tr ms s)
  | lent : l.ok K = true → Escapes K t → Escapes K (.lent l m t)
  | lentStr : l.ok K = true → Escapes K (.lentStr l m)
  | lentSlice : l.ok K = true → Escapes K (.lentSlice l m e)
  | lentSliceOf : l.ok K = true → Escapes K (.lentSliceOf l m e)
  | borrowing : (∀ l ∈ ls, l.ok K = true) → Escapes K (.borrowing nm ls)
  | lentImpl : l.ok K = true → Escapes K (.lentImpl l tr m ms)
  | addr : Escapes K (.addr m)

theorem leaf_escapes {E : Env} {K : List Nat} {t : RTy} {r : PW} (h : leaf E t = .ok r) :
    Escapes K r.1 := by
  cases t
  case int i =>
    cases i
    all_goals simp only [leaf] at h
    all_goals (try split at h)
    all_goals (simp at h; try (subst h; first | exact .scalar | skip))
  case float b =>
    simp only [leaf] at h
    (repeat' split at h) <;> simp at h <;> subst h <;> exact .scalar
  case never => simp only [leaf] at h; split at h <;> simp at h; subst h; exact .never
  case param => simp only [leaf] at h; split at h <;> simp at h; subst h; exact .generic
  case assoc => simp only [leaf] at h; split at h <;> simp at h; subst h; exact .generic
  all_goals simp [leaf] at h
  all_goals (subst h; first | exact .unit | exact .scalar | exact .handle)

theorem map_escapes {K} {l : List PW} (h : ∀ x ∈ l, Escapes K x.1) : ∀ f ∈ l.map (·.1), Escapes K f := by
  intro f hf
  simp only [List.mem_map] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  exact h x hx

theorem payload_escapes {K} {fs : List PW} (h : ∀ x ∈ fs, Escapes K x.1) : Escapes K (payload fs).1 := by
  match fs with
  | [] => exact .unit
  | [f] => exact h f (by simp)
  | _ :: _ :: _ => exact .struct_ (map_escapes h)

theorem opaqueOf_escapes {E : Env} {p : Pos} {nm : String} {o : Option (List Lt)} {r : PW}
    (h : opaqueOf E p nm o = .ok r) : Escapes p.K r.1 := by
  unfold opaqueOf at h
  split at h
  · simp at h; subst h; exact .handle
  · split at h
    · simp at h; subst h
      rename_i hc; exact .borrowing (fun l hl => List.all_eq_true.mp (by simpa using hc.2.1) l hl)
    · simp at h
  · simp at h

theorem instOr_escapes {E : Env} {K : List Nat} {tr : Nat} {r : Reason} {x : PW} (h : instOr E tr r = .ok x) :
    Escapes K x.1 := by
  unfold instOr at h; (repeat' split at h) <;> simp at h <;> subst h <;> exact .generic

def EscAt (E : Env) (n : Nat) : Prop :=
  (∀ p t r, p.owning = true → mapTy E n p t = .ok r → Escapes p.K r.1) ∧
  (∀ p m l u r, p.owning = true → mapRef E n p m l u = .ok r → Escapes p.K r.1) ∧
  (∀ p e r, p.owning = true → mapBoxed E n p e = .ok r → Escapes p.K r.1) ∧
  (∀ p tr r, p.owning = true → mapImpl E n p tr = .ok r → Escapes p.K r.1) ∧
  (∀ p id ls args r, p.owning = true → mapAdt E n p id ls args = .ok r → Escapes p.K r.1) ∧
  (∀ p ts rs, p.owning = true → mapTys E n p ts = .ok rs → ∀ x ∈ rs, Escapes p.K x.1) ∧
  (∀ p vs rs, p.owning = true → mapVars E n p vs = .ok rs → ∀ x ∈ rs, Escapes p.K x.1)

set_option maxHeartbeats 4000000 in
/-- T1: in a result or a field, nothing borrowed for the call escapes, and
every `Ref` or borrowing handle uses a lifetime the signature's arguments carry. -/
theorem escapes (E : Env) (n : Nat) : EscAt E n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp_all [mapTy, mapRef, mapBoxed, mapImpl, mapAdt, mapTys, mapVars]
  | succ n ih =>
    obtain ⟨ihT, ihR, ihB, ihI, ihA, ihL, ihV⟩ := ih
    have hin := Pos.inner_owning
    have hK := Pos.inner_K
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p t r hp h
      cases t with
      | array e k =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; have := ihT _ _ _ (hin p) hv; rw [hK] at this; exact .array this
      | tuple ts =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; have := ihL _ _ _ (hin p) hv; rw [hK] at this; exact .struct_ (map_escapes this)
      | ref m l u => exact ihR _ _ _ _ _ hp (by simpa [mapTy] using h)
      | vec e => exact opaqueOf_escapes (by simpa [mapTy] using h)
      | boxed e => exact ihB _ _ _ hp (by simpa [mapTy] using h)
      | option e =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; have := ihT _ _ _ (hin p) hv; rw [hK] at this
        refine .enum_ (fun x hx => ?_)
        simp at hx; rcases hx with rfl | rfl
        · exact .unit
        · exact this
      | result a b =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i ha hb
        have h1 := ihT _ _ _ (hin p) ha; have h2 := ihT _ _ _ (hin p) hb; rw [hK] at h1 h2
        refine .enum_ (fun x hx => ?_)
        simp at hx; rcases hx with rfl | rfl
        · exact h1
        · exact h2
      | adt id ls args => exact ihA _ _ _ _ _ hp (by simpa [mapTy] using h)
      | implTrait tr => exact ihI _ _ _ hp (by simpa [mapTy] using h)
      | param i bs =>
        simp only [mapTy] at h
        split at h
        · simp_all [Pos.owning]
        · simp_all [Pos.owning]
        · exact leaf_escapes h
      | rawPtr m u =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h; exact .addr
      | fnPtr ps r =>
        simp only [mapTy] at h
        split at h
        · split at h <;> simp at h; subst h; exact .fnPtr
        · split at h <;> simp at h; subst h; exact .handle
      | _ => exact leaf_escapes (by simpa [mapTy] using h)
    · intro p m l u r hp h
      simp only [mapRef] at h
      split at h
      · have := ihT _ _ _ (hin p) h; rwa [hK] at this
      split at h; · simp at h
      split at h
      · split at h; · simp at h
        rename_i hok
        have hok' : l.ok p.K = true := by simpa using hok
        split at h
        · split at h <;> simp at h; subst h; exact .lentStr hok'
        · split at h
          · simp at h; subst h; exact .lentSlice hok'
          · split at h <;> simp at h; subst h; exact .lentSliceOf hok'
          · simp at h
        · split at h
          · (repeat' split at h) <;> (try simp at h) <;> (try subst h) <;> exact .lentImpl hok'
          · (repeat' split at h) <;> (try simp at h) <;> (try subst h)
            exact .borrowing (fun x hx => by simp at hx; subst hx; exact hok')
        · split at h; · simp at h
          rename_i hv
          split at h; · simp at h
          simp at h; subst h
          have := ihT _ _ _ (hin p) hv; rw [hK] at this; exact .lent hok' this
        · split at h <;> simp at h; subst h
          rename_i hv; have := ihT _ _ _ (hin p) hv; rw [hK] at this; exact .lent hok' this
      · split at h
        · simp [Pos.owning] at hp
        · simp at h
    · intro p e r hp h
      simp only [mapBoxed] at h
      split at h
      · split at h; · simp at h
        split at h
        · split at h <;> simp at h; subst h; exact .implOwned
        · split at h; · simp at h
          split at h
          · simp at h; subst h; exact .handle
          · exact opaqueOf_escapes h
      · exact opaqueOf_escapes h
    · intro p tr r hp h
      simp only [mapImpl] at h
      split at h
      · simp [Pos.owning] at hp
      · split at h; · simp at h
        split at h; · simp at h
        exact opaqueOf_escapes h
      · simp [Pos.owning] at hp
      · simp at h
    · intro p id ls args r hp h
      simp only [mapAdt] at h
      split at h; · simp at h
      split at h; · simp at h
      split at h; · simp at h
      split at h
      · exact opaqueOf_escapes h
      split at h
      · simp at h; subst h; exact .handle
      · (repeat' split at h) <;> simp at h <;> (subst h; exact .inlineT)
      · split at h; · simp at h
        split at h; · simp at h
        split at h; · simp at h
        split at h
        · split at h <;> simp at h; subst h
          rename_i hv; have := ihL _ _ _ (hin p) hv; rw [hK] at this; exact .struct_ (map_escapes this)
        · split at h <;> simp at h; subst h
          rename_i hv; have := ihV _ _ _ (hin p) hv; rw [hK] at this; exact .enum_ (map_escapes this)
    · intro p ts rs hp h x hx
      cases ts with
      | nil => simp [mapTys] at h; subst h; simp at hx
      | cons t ts =>
        simp only [mapTys] at h; split at h <;> simp at h; subst h
        rename_i ha has
        simp at hx; rcases hx with rfl | hx
        · exact ihT _ _ _ hp ha
        · exact ihL _ _ _ hp has x hx
    · intro p vs rs hp h x hx
      cases vs with
      | nil => simp [mapVars] at h; subst h; simp at hx
      | cons v vs =>
        simp only [mapVars] at h; split at h <;> simp at h; subst h
        rename_i hfs hrest
        simp at hx; rcases hx with rfl | hx
        · exact payload_escapes (ihL _ _ _ hp hfs)
        · exact ihV _ _ _ hp hrest x hx

/-! ### T2: owned Rust resources become linear Proverb values -/

/-- A Rust value that owns something it must free. -/
inductive Owns (E : Env) : RTy → Prop
  | string : Owns E .string
  | cowStr : Owns E .cowStr
  | vec : Owns E (.vec t)
  | boxed : Owns E (.boxed t)
  | array : Owns E t → Owns E (.array t k)
  | tuple : t ∈ ts → Owns E t → Owns E (.tuple ts)
  | option : Owns E t → Owns E (.option t)
  | resultOk : Owns E t → Owns E (.result t e)
  | resultErr : Owns E e → Owns E (.result t e)
  | adt {id : Nat} {a : Adt} {ls : List Lt} {args : List RTy} :
      E.adt id = some a → a.needsDrop = true → Owns E (.adt id ls args)

theorem opaqueOf_lin {E : Env} {p : Pos} {nm : String} {o : Option (List Lt)} {r : PW}
    (h : opaqueOf E p nm o = .ok r) : r.1.lin = true := by
  unfold opaqueOf at h
  (repeat' split at h) <;> (try simp at h) <;> (try subst h) <;> rfl

def LinAt (E : Env) (n : Nat) : Prop :=
  (∀ p t r, mapTy E n p t = .ok r → Owns E t → r.1.lin = true) ∧
  (∀ p e r, mapBoxed E n p e = .ok r → r.1.lin = true) ∧
  (∀ p id ls args r a, mapAdt E n p id ls args = .ok r → E.adt id = some a → a.needsDrop = true →
      r.1.lin = true) ∧
  (∀ p ts rs, mapTys E n p ts = .ok rs → ∀ t ∈ ts, Owns E t → ∃ x ∈ rs, x.1.lin = true)

set_option maxHeartbeats 2000000 in
/-- T2: a Rust value that owns a resource becomes a linear Proverb value. -/
theorem linear (E : Env) (n : Nat) : LinAt E n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [mapTy, mapBoxed, mapAdt, mapTys]
  | succ n ih =>
    obtain ⟨ihT, ihB, ihA, ihL⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p t r h ho
      cases ho with
      | string => simp [mapTy, leaf] at h; subst h; rfl
      | cowStr => simp [mapTy, leaf] at h; subst h; rfl
      | vec => exact opaqueOf_lin (by simpa [mapTy] using h)
      | boxed => exact ihB _ _ _ (by simpa [mapTy] using h)
      | array ho =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; have := ihT _ _ _ hv ho; simpa [PTy.lin] using this
      | tuple hm ho =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv
        obtain ⟨x, hx, hl⟩ := ihL _ _ _ hv _ hm ho
        exact anyLin_of_mem hx hl
      | option ho =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; have := ihT _ _ _ hv ho; simpa [PTy.lin] using this
      | resultOk ho =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i ha _; simp [PTy.lin, ihT _ _ _ ha ho]
      | resultErr ho =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i _ hb; simp [PTy.lin, ihT _ _ _ hb ho]
      | adt hid hd => exact ihA _ _ _ _ _ _ (by simpa [mapTy] using h) hid hd
    · intro p e r h
      simp only [mapBoxed] at h
      split at h
      · split at h; · simp at h
        split at h
        · split at h <;> simp at h; subst h; rfl
        · split at h; · simp at h
          split at h
          · simp at h; subst h; rfl
          · exact opaqueOf_lin h
      · exact opaqueOf_lin h
    · intro p id ls args r a h hid hd
      simp only [mapAdt, hid] at h
      split at h; · simp at h
      split at h; · simp at h
      split at h
      · exact opaqueOf_lin h
      (repeat' split at h) <;> (try simp at h) <;> (try subst h) <;> simp [PTy.lin, hd]
    · intro p ts rs h t ht ho
      cases ts with
      | nil => simp at ht
      | cons t0 ts =>
        simp only [mapTys] at h; split at h <;> simp at h; subst h
        rename_i ha has
        simp at ht; rcases ht with rfl | ht
        · exact ⟨_, by simp, ihT _ _ _ ha ho⟩
        · obtain ⟨x, hx, hl⟩ := ihL _ _ _ has t ht ho
          exact ⟨x, by simp [hx], hl⟩

/-! ### T3: the shim's wire shape is Proverb's layout of the type -/

/-- Proverb's layout of a bridge type, as its compiler emits it. A `Ref` is
a pointer: its lifetime is logical and erased, as Rust's is. -/
inductive WireOf : PTy → Wire → Prop
  | unit : WireOf .unit .unit
  | never : WireOf .never .unit
  | scalar : WireOf (.scalar s) (.scalar s)
  | handle : WireOf (.handle nm) .handle
  | inlineT : (al = 4 ∨ al = 8) → 0 < sz → sz % al = 0 →
      WireOf (.inlineT nm sz al c l) (.inline sz al)
  | str : WireOf (.str m) (.slice m .u8)
  | slice : WireOf (.slice m e) (.slice m e)
  | sliceOf : WireOf e w → WireOf (.sliceOf m e) (.sliceOf m w)
  | ref : WireOf t w → WireOf (.ref m t) (.ptr m w)
  | lent : WireOf t w → WireOf (.lent l m t) (.ptr m w)
  | lentStr : WireOf (.lentStr l m) (.slice m .u8)
  | lentSlice : WireOf (.lentSlice l m e) (.slice m e)
  | lentSliceOf : WireOf e w → WireOf (.lentSliceOf l m e) (.sliceOf m w)
  | borrowing : WireOf (.borrowing nm ls) .handle
  | addr : WireOf (.addr m) (.ptr m .unit)
  | halves : (s = .u128 ∨ s = .i128 ∨ s = .f128) → WireOf (.scalar s) (.struct_ halves)
  | lentImpl {sigs : List (List PW × PW)} :
      (∀ s ∈ sigs, ∀ x ∈ s.1, WireOf x.1 x.2) → (∀ s ∈ sigs, WireOf s.2.1 s.2.2) →
      WireOf (.lentImpl l tr m (splitSigs sigs).1) (.vtable m (splitSigs sigs).2 false)
  | generic : WireOf (.generic nm) .inst
  | array : WireOf t w → WireOf (.array t k) (.array w k)
  | struct_ {xs : List PW} : (∀ x ∈ xs, WireOf x.1 x.2) →
      WireOf (.struct_ nm (xs.map (·.1)) l) (.struct_ (xs.map (·.2)))
  | enum_ {xs : List PW} : (∀ x ∈ xs, WireOf x.1 x.2) →
      WireOf (.enum_ nm (xs.map (·.1)) l) (.tagged (xs.map (·.2)))
  | fnPtr {xs : List PW} {r : PW} : (∀ x ∈ xs, WireOf x.1 x.2) → WireOf r.1 r.2 →
      WireOf (.fnPtr (xs.map (·.1)) r.1) (.fnPtr (xs.map (·.2)) r.2)
  | implRef {sigs : List (List PW × PW)} :
      (∀ s ∈ sigs, ∀ x ∈ s.1, WireOf x.1 x.2) → (∀ s ∈ sigs, WireOf s.2.1 s.2.2) →
      WireOf (.implRef tr m (splitSigs sigs).1) (.vtable m (splitSigs sigs).2 false)
  | implOwned {sigs : List (List PW × PW)} :
      (∀ s ∈ sigs, ∀ x ∈ s.1, WireOf x.1 x.2) → (∀ s ∈ sigs, WireOf s.2.1 s.2.2) →
      WireOf (.implOwned tr (splitSigs sigs).1 b) (.vtable .excl (splitSigs sigs).2 true)

theorem instOr_wire {E : Env} {tr : Nat} {r : Reason} {x : PW} (h : instOr E tr r = .ok x) : WireOf x.1 x.2 := by
  unfold instOr at h; (repeat' split at h) <;> simp at h <;> subst h <;> exact .generic

theorem refInstOr_wire {E : Env} {tr : Nat} {m : Mut} {u : RTy} {r : Reason} {x : PW}
    (h : refInstOr E tr m u r = .ok x) : WireOf x.1 x.2 := by
  unfold refInstOr at h; (repeat' split at h) <;> simp at h <;> subst h <;> exact .ref .generic

/-- Both halves of a signature have agreeing wire shapes. -/
def SigWF (s : List PW × PW) : Prop := (∀ x ∈ s.1, WireOf x.1 x.2) ∧ WireOf s.2.1 s.2.2

theorem leaf_wire {E : Env} {t : RTy} {r : PW} (h : leaf E t = .ok r) : WireOf r.1 r.2 := by
  cases t
  case int i =>
    cases i
    all_goals simp only [leaf] at h
    all_goals (try split at h)
    all_goals (simp at h; try (subst h; first | exact .scalar | skip))
    all_goals exact .halves (by simp)
  case float b =>
    simp only [leaf] at h
    (repeat' split at h) <;> simp at h <;> subst h <;> first | exact .scalar | exact .halves (by simp)
  case never => simp only [leaf] at h; split at h <;> simp at h; subst h; exact .never
  case param => simp only [leaf] at h; split at h <;> simp at h; subst h; exact .generic
  case assoc => simp only [leaf] at h; split at h <;> simp at h; subst h; exact .generic
  all_goals simp [leaf] at h
  all_goals (subst h; first | exact .unit | exact .scalar | exact .handle)

theorem payload_wire {fs : List PW} (h : ∀ x ∈ fs, WireOf x.1 x.2) :
    WireOf (payload fs).1 (payload fs).2 := by
  match fs with
  | [] => exact .unit
  | [f] => exact h f (by simp)
  | _ :: _ :: _ => exact .struct_ h

theorem wrapErr_ok {α} {f : Reason → Reason} {x : Res α} {a : α}
    (h : wrapErr f x = .ok a) : x = .ok a := by
  cases x <;> simp [wrapErr] at h ⊢; exact h

theorem opaqueOf_wire {E : Env} {p : Pos} {nm : String} {o : Option (List Lt)} {r : PW}
    (h : opaqueOf E p nm o = .ok r) : WireOf r.1 r.2 := by
  unfold opaqueOf at h
  (repeat' split at h) <;> (try simp at h) <;> (try subst h) <;>
    first | exact .handle | exact .borrowing

def WireAt (E : Env) (n : Nat) : Prop :=
  (∀ p t r, mapTy E n p t = .ok r → WireOf r.1 r.2) ∧
  (∀ p m l u r, mapRef E n p m l u = .ok r → WireOf r.1 r.2) ∧
  (∀ p e r, mapBoxed E n p e = .ok r → WireOf r.1 r.2) ∧
  (∀ p tr r, mapImpl E n p tr = .ok r → WireOf r.1 r.2) ∧
  (∀ p id ls args r, mapAdt E n p id ls args = .ok r → WireOf r.1 r.2) ∧
  (∀ p ts rs, mapTys E n p ts = .ok rs → ∀ x ∈ rs, WireOf x.1 x.2) ∧
  (∀ p vs rs, mapVars E n p vs = .ok rs → ∀ x ∈ rs, WireOf x.1 x.2) ∧
  (∀ d ex ps r s, mapSig E n d ex ps r = .ok s → SigWF s) ∧
  (∀ d o tr ms sigs, mapMethods E n d o tr ms = .ok sigs → ∀ s ∈ sigs, SigWF s)

set_option maxHeartbeats 4000000 in
/-- T3: whatever crosses, the shim and Proverb agree on its wire shape. -/
theorem wire (E : Env) (n : Nat) : WireAt E n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp_all [mapTy, mapRef, mapBoxed, mapImpl, mapAdt, mapTys, mapVars, mapSig, mapMethods]
  | succ n ih =>
    obtain ⟨ihT, ihR, ihB, ihI, ihA, ihL, ihV, ihS, ihM⟩ := ih
    have vt := fun {d o tr ms sigs} (hs : mapMethods E n d o tr ms = .ok sigs) =>
      And.intro (fun s h' => (ihM d o tr ms sigs hs s h').1) (fun s h' => (ihM d o tr ms sigs hs s h').2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p t r h
      cases t with
      | array e k =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; exact .array (ihT _ _ _ hv)
      | tuple ts =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv; exact .struct_ (ihL _ _ _ hv)
      | ref m l u => exact ihR _ _ _ _ _ (by simpa [mapTy] using h)
      | vec e => exact opaqueOf_wire (by simpa [mapTy] using h)
      | boxed e => exact ihB _ _ _ (by simpa [mapTy] using h)
      | option e =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i hv
        exact .enum_ (xs := [(.unit, .unit), _]) (fun x hx => by
          simp at hx; rcases hx with rfl | rfl
          · exact .unit
          · exact ihT _ _ _ hv)
      | result a b =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h
        rename_i ha hb
        exact .enum_ (xs := [_, _]) (fun x hx => by
          simp at hx; rcases hx with rfl | rfl
          · exact ihT _ _ _ ha
          · exact ihT _ _ _ hb)
      | adt id ls args => exact ihA _ _ _ _ _ (by simpa [mapTy] using h)
      | implTrait tr => exact ihI _ _ _ (by simpa [mapTy] using h)
      | param i bs =>
        simp only [mapTy] at h
        (repeat' split at h) <;> (try simp at h) <;> (try subst h) <;>
          first | exact ihI _ _ _ h | exact .str | exact .slice | exact leaf_wire h
      | rawPtr m u =>
        simp only [mapTy] at h; split at h <;> simp at h; subst h; exact .addr
      | fnPtr ps r =>
        simp only [mapTy] at h
        split at h
        · split at h <;> simp at h; subst h
          rename_i hs
          have := ihS _ _ _ _ _ hs
          exact WireOf.fnPtr this.1 this.2
        · split at h <;> simp at h; subst h; exact .handle
      | _ => exact leaf_wire (by simpa [mapTy] using h)
    · intro p m l u r h
      simp only [mapRef] at h
      split at h
      · exact ihT _ _ _ h
      (repeat' split at h) <;> (try simp at h) <;> (try subst h)
      all_goals first
        | exact .lentStr | exact .lentSlice | exact .str | exact .slice | exact .borrowing
        | exact .ref .handle
        | exact refInstOr_wire h
        | exact .lentSliceOf (ihT _ _ _ ‹_›)
        | exact .sliceOf (ihT _ _ _ ‹_›)
        | exact .lent (ihT _ _ _ ‹_›)
        | exact .ref (ihT _ _ _ ‹_›)
        | exact .lentImpl (vt ‹_›).1 (vt ‹_›).2
        | exact .implRef (vt ‹_›).1 (vt ‹_›).2
    · intro p e r h
      simp only [mapBoxed] at h
      split at h
      · split at h; · simp at h
        split at h
        · split at h <;> simp at h; subst h
          rename_i hs; exact .implOwned (vt hs).1 (vt hs).2
        · split at h; · simp at h
          split at h
          · simp at h; subst h; exact .handle
          · exact opaqueOf_wire h
      · exact opaqueOf_wire h
    · intro p tr r h
      simp only [mapImpl] at h
      split at h
      · split at h
        · exact instOr_wire h
        · split at h
          · exact instOr_wire h
          · simp at h; subst h
            rename_i hs; exact .implOwned (vt hs).1 (vt hs).2
      · split at h; · simp at h
        split at h; · simp at h
        exact opaqueOf_wire h
      · split at h <;> simp at h; subst h; exact .handle
      · simp at h
    · intro p id ls args r h
      simp only [mapAdt] at h
      split at h; · simp at h
      split at h; · simp at h
      split at h; · simp at h
      split at h
      · exact opaqueOf_wire h
      split at h
      · simp at h; subst h; exact .handle
      · (repeat' split at h) <;> simp at h <;> subst h
        all_goals (apply WireOf.inlineT <;> simp_all <;> omega)
      · split at h; · simp at h
        split at h; · simp at h
        split at h; · simp at h
        split at h
        · split at h <;> simp at h; subst h
          rename_i hv; exact .struct_ (ihL _ _ _ hv)
        · split at h <;> simp at h; subst h
          rename_i hv; exact .enum_ (ihV _ _ _ hv)
    · intro p ts rs h x hx
      cases ts with
      | nil => simp [mapTys] at h; subst h; simp at hx
      | cons t ts =>
        simp only [mapTys] at h; split at h <;> simp at h; subst h
        rename_i ha has
        simp at hx; rcases hx with rfl | hx
        · exact ihT _ _ _ ha
        · exact ihL _ _ _ has x hx
    · intro p vs rs h x hx
      cases vs with
      | nil => simp [mapVars] at h; subst h; simp at hx
      | cons v vs =>
        simp only [mapVars] at h; split at h <;> simp at h; subst h
        rename_i hfs hrest
        simp at hx; rcases hx with rfl | hx
        · exact payload_wire (ihL _ _ _ hfs)
        · exact ihV _ _ _ hrest x hx
    · intro d ex ps r s h
      simp only [mapSig] at h; split at h <;> simp at h; subst h
      rename_i ha hb
      exact ⟨ihL _ _ _ ha, ihT _ _ _ hb⟩
    · intro d o tr ms sigs h s hs
      cases ms with
      | nil => simp [mapMethods] at h; subst h; simp at hs
      | cons m ms =>
        simp only [mapMethods] at h
        split at h; · exact ihM _ _ _ _ _ h s hs
        split at h; · simp at h
        split at h <;> simp at h; subst h
        rename_i hs1 hrest
        simp at hs; rcases hs with rfl | hs
        · exact ihS _ _ _ _ _ (wrapErr_ok hs1)
        · exact ihM _ _ _ _ _ hrest s hs

/-! ### T4: a vtable has exactly one entry per method -/

/-- The methods a vtable carries: all of them for a Rust object; for a Proverb
object, those without a default body. -/
def vtableMethods (d : Dir) (ms : List Method) : List Method :=
  ms.filter (fun m => !(m.provided && d == .toProverb))

theorem vtable_size (E : Env) :
    ∀ n d o tr ms sigs, mapMethods E n d o tr ms = .ok sigs → sigs.length = (vtableMethods d ms).length := by
  intro n
  induction n with
  | zero => intros; simp_all [mapMethods]
  | succ n ih =>
    intro d o tr ms sigs h
    cases ms with
    | nil => simp [mapMethods] at h; subst h; rfl
    | cons m ms =>
      simp only [mapMethods] at h
      split at h
      · rename_i hp
        have := ih _ _ _ _ _ h
        simp [vtableMethods, List.filter, hp.1, hp.2] at this ⊢
        simpa [vtableMethods] using this
      split at h; · simp at h
      split at h <;> simp at h; subst h
      rename_i hp _ _ _ hrest
      have := ih _ _ _ _ _ hrest
      have hp' : (m.provided && d == .toProverb) = false := by
        cases hm : m.provided <;> cases d <;> simp_all
      simp [vtableMethods, List.filter, hp'] at this ⊢
      simpa [vtableMethods] using this

/-! ### T5: what never crosses -/

/-- In a result or field, a borrow for the call never crosses, except a shared
reference to a scalar, which is copied. -/
theorem call_borrow_refused (E : Env) (n : Nat) (p : Pos) (m : Mut) (u : RTy)
    (hp : p.owning = true) (hs : isScalarTy u = false) :
    mapRef E (n + 1) p m .call u = .error .borrowedResult := by
  cases p <;> simp_all [mapRef, Pos.owning]

/-- A borrow of a lifetime no argument carries never crosses. -/
theorem foreign_lifetime_refused (E : Env) (n : Nat) (p : Pos) (m : Mut) (k : Nat) (u : RTy)
    (hl : E.caps.lifetimes = true) (hk : p.K.contains k = false)
    (hs : p.owning = false ∨ isScalarTy u = false ∨ m = .excl) :
    mapRef E (n + 1) p m (.key k) u = .error .lifetimeNotInScope := by
  cases p <;> cases m <;> simp_all [mapRef, Pos.owning, Lt.ok, Pos.K]

/-- Without L, a type that borrows never crosses. -/
theorem lifetimes_need_L (E : Env) (n : Nat) (p : Pos) (nm : String) (ls : List Lt)
    (hl : E.caps.lifetimes = false) (hne : ls ≠ []) :
    opaqueOf E p nm (some ls) = .error (.borrowsLifetime nm) := by
  cases ls with
  | nil => exact absurd rfl hne
  | cons l ls => simp [opaqueOf, hl]

/-- A union is never mirrored: reading its fields is `unsafe` in Rust. -/
theorem union_not_mirrored (E : Env) (n : Nat) (p : Pos) (id : Nat) (args : List RTy) (a : Adt)
    (hid : E.adt id = some a) (hl : a.lifetimes = false) (hc : contentLts n args = some [])
    (hs : E.strategy id = .mirror) (hu : a.kind = .union_) :
    mapAdt E (n + 1) p id [] args = .error (.mirrorUnion a.name) := by
  simp [mapAdt, hid, hl, hc, hs, hu]

/-- A closure never crosses unless assumption N7 is taken. -/
theorem closures_need_N7 (E : Env) (n tr : Nat) (T : Trait)
    (ht : E.trait tr = some T) (hf : T.isFn = true) (hc : E.caps.closures = false) :
    traitFor E n tr = .error .closureUnsupported := by
  simp [traitFor, ht, hf, hc]

/-! ### The entry point -/

/-- A bridged call's arguments and result agree on wire shapes with Proverb,
and its result borrows only lifetimes its arguments carry, or the caller chose. -/
theorem call_sound (E : Env) (n : Nat) (ps : List RTy) (r : RTy)
    (as : List PW) (b : PW) (h : mapCall E n ps r = .ok (as, b)) :
    (∀ x ∈ as, WireOf x.1 x.2) ∧ WireOf b.1 b.2 ∧ Escapes (sigKeys ps) b.1 := by
  unfold mapCall at h
  simp only [] at h
  split at h
  · rename_i as' b' ha hb
    simp at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨(wire E n).2.2.2.2.2.1 _ _ _ ha, (wire E n).1 _ _ _ hb,
           (escapes E n).1 (.result .toProverb (sigKeys ps)) _ _ rfl hb⟩
  · simp at h
  · simp at h

/-- The same guarantee for every signature, in either direction: a callback or
vtable method's result borrows only what its parameters (and receiver) carry. -/
theorem sig_sound (E : Env) (n : Nat) (d : Dir) (ex : List Nat) (ps : List RTy) (r : RTy)
    (as : List PW) (b : PW) (h : mapSig E (n + 1) d ex ps r = .ok (as, b)) :
    (∀ x ∈ as, WireOf x.1 x.2) ∧ WireOf b.1 b.2 ∧ Escapes (ex ++ sigKeys ps) b.1 := by
  simp only [mapSig] at h
  split at h
  · rename_i as' b' ha hb
    simp at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨(wire E n).2.2.2.2.2.1 _ _ _ ha, (wire E n).1 _ _ _ hb,
           (escapes E n).1 (.result d.flip (ex ++ sigKeys ps)) _ _ rfl hb⟩
  · simp at h
  · simp at h

theorem mapM_ok_all {α β ε : Type} {P : β → Prop} (f : α → Except ε β)
    (hf : ∀ x y, f x = .ok y → P y) :
    ∀ (l : List α) (ys : List β), l.mapM f = .ok ys → ∀ y ∈ ys, P y := by
  intro l
  induction l with
  | nil => intro ys h; simp [pure, Except.pure] at h; subst h; simp
  | cons x xs ih =>
    intro ys h
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hxs : xs.mapM f with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok ys' =>
        simp [hx, hxs, bind, Except.bind, pure, Except.pure] at h
        subst h
        intro z hz; simp at hz; rcases hz with rfl | hz
        · exact hf _ _ hx
        · exact ih _ hxs z hz

/-- A static proxy's methods are ordinary signatures, so `sig_sound` covers each. -/
theorem mapProxy_sound (E : Env) (n : Nat) (tr : String) (ms : List Method) (sigs : List (List PW × PW))
    (h : mapProxy E (n + 1) tr ms = .ok sigs) : ∀ s ∈ sigs, SigWF s := by
  unfold mapProxy at h
  refine mapM_ok_all _ (fun m s hm => ?_) _ _ h
  split at hm
  · simp at hm
  · have h' := wrapErr_ok hm
    obtain ⟨as, b⟩ := s
    have := sig_sound E n _ _ _ _ as b h'
    exact ⟨this.1, this.2.1⟩

/-- An instance, references included, is as sound as any bridged call. -/
theorem instance_sound (E : Env) (n : Nat) (ps : List RTy) (r : RTy) (args : List RTy)
    (as : List PW) (b : PW) (h : mapInstance E n ps r args = .ok (as, b)) :
    (∀ x ∈ as, WireOf x.1 x.2) ∧ WireOf b.1 b.2 ∧
      Escapes (sigKeys (ps.map (·.subst args))) b.1 :=
  call_sound E n _ _ as b h

/-! ## 8. Examples: the spike's items and the hard cases

`#guard` lines fail the build if an outcome changes. -/

namespace Examples

-- Rust items, by id
def regex : Nat := 0          -- regex::Regex
def regexErr : Nat := 1       -- regex::Error
def date : Nat := 2           -- chrono::NaiveDate
def mapU32 : Nat := 3         -- HashMap<u32, u32>
def matches_ : Nat := 4       -- regex::Matches<'r, 'h>
def jsonValue : Nat := 5      -- serde_json::Value
def jsonNumber : Nat := 6     -- serde_json::Number
def config : Nat := 7         -- struct Config { pub name: String, pub retries: u32, pub mode: Mode }
def mode : Nat := 8           -- enum Mode { Fast, Safe { level: u8 } }
def maybeUninit : Nat := 9    -- union MaybeUninit<u64>
def pointC : Nat := 20        -- #[repr(C)] struct PointC { x: f64, y: f64 }
def pointR : Nat := 21        -- struct PointR { x: f64, y: f64 } (repr(Rust))
def jsonMap : Nat := 10       -- serde_json::Map<String, Value>
def rawValue : Nat := 11      -- Value as rustdoc would report it if Map were unknown
def sink : Nat := 0           -- trait Sink { fn write(&mut self, &[u8]) -> usize; fn flush(&mut self); }
def counter : Nat := 1        -- trait Counter { fn next(&mut self) -> Option<u32>; }
def visitor : Nat := 2        -- trait Visitor { fn visit<T>(&mut self, t: T); }
def keepFn : Nat := 3         -- FnMut(&u32) -> bool
def makeFn : Nat := 4         -- FnOnce() -> u32
def replacer : Nat := 5       -- trait Replacer { fn replace_append(..); fn no_expansion(&mut self) -> Option<&str> { None } }
def lookup : Nat := 6         -- trait Lookup { fn name(&self, id: u32) -> &str; }
def project : Nat := 7        -- for<'a> Fn(&'a Regex) -> &'a str
def codec : Nat := 8          -- trait Codec { fn read(&[u8]) -> Self; fn encode(&self, &mut String); }

def E : Env where
  adts := [
    (regex, { name := "Regex", kind := .struct_, variants := [[⟨false, .other "private"⟩]], needsDrop := true }),
    (regexErr, { name := "RegexError", kind := .enum_, variants := [], needsDrop := true }),
    (date, { name := "Date", kind := .struct_, variants := [[⟨false, .int .i32⟩]], copy := true,
             size := 4, align := 4 }),
    (mapU32, { name := "MapU32", kind := .struct_, variants := [[⟨false, .other "table"⟩]],
               needsDrop := true, size := 48, align := 8 }),
    (matches_, { name := "Matches", kind := .struct_, variants := [], lifetimes := true }),
    (jsonValue, { name := "Value", kind := .enum_, needsDrop := true, variants := [
        [], [⟨true, .bool⟩], [⟨true, .adt jsonNumber [] []⟩], [⟨true, .string⟩],
        [⟨true, .vec (.adt jsonValue [] [])⟩], [⟨true, .adt jsonMap [] []⟩]] }),
    (jsonMap, { name := "Map", kind := .struct_, variants := [[⟨false, .other "btree"⟩]], needsDrop := true }),
    (rawValue, { name := "RawValue", kind := .enum_, needsDrop := true, variants := [
        [], [⟨true, .string⟩], [⟨true, .other "Map<String, Value>"⟩]] }),
    (jsonNumber, { name := "Number", kind := .struct_, variants := [[⟨false, .other "repr"⟩]] }),
    (config, { name := "Config", kind := .struct_, needsDrop := true,
               variants := [[⟨true, .string⟩, ⟨true, .int .u32⟩, ⟨true, .adt mode [] []⟩]] }),
    (mode, { name := "Mode", kind := .enum_, variants := [[], [⟨true, .int .u8⟩]] }),
    (maybeUninit, { name := "MaybeUninit", kind := .union_, variants := [[⟨true, .int .u64⟩]] }),
    (pointC, { name := "PointC", kind := .struct_, variants := [[⟨true, .float 64⟩, ⟨true, .float 64⟩]], reprC := true }),
    (pointR, { name := "PointR", kind := .struct_, variants := [[⟨true, .float 64⟩, ⟨true, .float 64⟩]] })]
  traits := [
    (sink, { name := "Sink", methods := [
        { name := "write", recv := .ref .excl, params := [.ref .shr .call (.slice (.int .u8))], ret := .int .usize },
        { name := "flush", recv := .ref .excl, params := [], ret := .unit }] }),
    (counter, { name := "Counter", methods := [
        { name := "next", recv := .ref .excl, params := [], ret := .option (.int .u32) }] }),
    (visitor, { name := "Visitor", methods := [
        { name := "visit", recv := .ref .excl, params := [.param 0 []], ret := .unit, generic := true }] }),
    (keepFn, { name := "FnMut(&u32) -> bool", isFn := true, methods := [
        { name := "call_mut", recv := .ref .excl, params := [.ref .shr .call (.int .u32)], ret := .bool }] }),
    (makeFn, { name := "FnOnce() -> u32", isFn := true, methods := [
        { name := "call_once", recv := .value, params := [], ret := .int .u32 }] }),
    (replacer, { name := "Replacer", methods := [
        { name := "replace_append", recv := .ref .excl,
          params := [.ref .shr .call (.adt regex [] []), .ref .excl .call .string], ret := .unit },
        { name := "no_expansion", recv := .ref .excl, recvLt := .key 0, provided := true,
          params := [], ret := .option (.ref .shr (.key 0) .str) }] }),
    (lookup, { name := "Lookup", methods := [
        { name := "name", recv := .ref .shr, recvLt := .key 0,
          params := [.int .u32], ret := .ref .shr (.key 0) .str }] }),
    (codec, { name := "Codec", methods := [
        { name := "read", recv := .none, params := [.ref .shr .call (.slice (.int .u8))], ret := .param 99 [] },
        { name := "encode", recv := .ref .shr, params := [.ref .excl .call .string], ret := .unit }] }),
    (project, { name := "for<'a> Fn(&'a Regex) -> &'a str", isFn := true, methods := [
        { name := "call", recv := .ref .shr,
          params := [.ref .shr (.key 0) (.adt regex [] [])], ret := .ref .shr (.key 0) .str }] })]
  strategy := fun id =>
    if id = date ∨ id = mapU32 then .inline
    else if id = jsonValue ∨ id = config ∨ id = mode ∨ id = maybeUninit ∨ id = rawValue
      ∨ id = pointC ∨ id = pointR then .mirror
    else .boxed

/-- Map a call from Proverb into Rust. -/
def call (ps : List RTy) (r : RTy) : Res (List PW × PW) := mapCall E 30 ps r

def ok {α} : Res α → Bool | .ok _ => true | .error _ => false

def refusedBy {α} (x : Res α) (f : Reason → Bool) : Bool :=
  match x with | .error r => f r | .ok _ => false

-- regex::Regex::new(&str) -> Result<Regex, Error>
#guard ok (call [.ref .shr .call .str] (.result (.adt regex [] []) (.adt regexErr [] [])))
-- regex::Regex::is_match(&Regex, &str) -> bool
#guard ok (call [.ref .shr .call (.adt regex [] []), .ref .shr .call .str] .bool)
-- HashMap::get(&HashMap<u32,u32>, &u32) -> Option<&u32>: the &u32 is copied out
#guard ok (call [.ref .shr .call (.adt mapU32 [] []), .ref .shr .call (.int .u32)] (.option (.ref .shr .call (.int .u32))))
-- chrono::NaiveDate::from_ymd_opt(i32, u32, u32) -> Option<NaiveDate>: inline, Copy
#guard ok (call [.int .i32, .int .u32, .int .u32] (.option (.adt date [] [])))
-- Regex::find_iter<'r, 'h>(&'r self, &'h str) -> Matches<'r, 'h>: borrows, refused without L
#guard refusedBy (call [.ref .shr (.key 0) (.adt regex [] []), .ref .shr (.key 1) .str]
    (.adt matches_ [.key 0, .key 1] []))
  (fun | .borrowsLifetime _ => true | _ => false)
-- Regex::as_str<'a>(&'a self) -> &'a str: a borrowed result, refused without L
#guard refusedBy (call [.ref .shr (.key 0) (.adt regex [] [])] (.ref .shr (.key 0) .str))
  (fun | .borrowedResult => true | _ => false)
-- a lifetime-carrying type whose lifetimes rustdoc did not report is refused
#guard refusedBy (call [] (.adt matches_ [] [])) (fun | .borrowsLifetime _ => true | _ => false)
-- fn compress_into(&[u8], &mut dyn Sink) -> usize: a Proverb object behind a vtable
#guard ok (call [.ref .shr .call (.slice (.int .u8)), .ref .excl .call (.dyn sink false)] (.int .usize))
-- fn spawn_writer(Box<dyn Sink + Send>): a Proverb object moved into Rust
#guard ok (call [.boxed (.dyn sink true)] .unit)
-- fn counter() -> Box<dyn Counter>: a Rust object Proverb calls into
#guard ok (call [] (.boxed (.dyn counter false)))
-- fn walk(&mut dyn Visitor): a generic method is not object safe
#guard refusedBy (call [.ref .excl .call (.dyn visitor false)] .unit)
  (fun | .traitMethod _ _ (.notObjectSafe _ _) | .notObjectSafe _ _ => true | _ => false)
-- serde_json::from_str(&str) -> Result<Value, Error>: a recursive enum, mirrored one level
#guard ok (call [.ref .shr .call .str] (.result (.adt jsonValue [] []) (.adt regexErr [] [])))
-- one field of a type rustdoc reports but the bridge does not know blocks the mirror
#guard refusedBy (call [] (.adt rawValue [] [])) (fun | .other _ => true | _ => false)
-- fn parse(&str) -> Config: a nested plain-data struct, mirrored; its String is a handle
#guard ok (call [.ref .shr .call .str] (.adt config [] []))
-- fn raw() -> MaybeUninit<u64>: a union is never mirrored
#guard refusedBy (call [] (.adt maybeUninit [] []))
  (fun | .mirrorUnion _ => true | _ => false)
-- fn names() -> Vec<&'static str>: an opaque type over borrows is refused without L
#guard refusedBy (call [] (.vec (.ref .shr .caller .str)))
  (fun | .borrowsLifetime _ => true | _ => false)
-- fn id(u128) -> u128: Proverb's own u128 (RFC 0009), two u64 halves on the wire
#guard match call [.int .u128] (.int .u128) with
  | .ok ([(.scalar .u128, _)], (.scalar .u128, .struct_ [.scalar .u64, .scalar .u64])) => true
  | _ => false
-- callback: Proverb's on_match(u32, u32, u32) -> u32 called by Rust
#guard ok (mapSig E 30 .toProverb [] [.int .u32, .int .u32, .int .u32] (.int .u32))
-- fn for_each(&[u32], fn(u32) -> u32): a Proverb function passed to Rust
#guard ok (call [.ref .shr .call (.slice (.int .u32)), .fnPtr [.int .u32] (.int .u32)] .unit)

-- The mirrored Config is linear: its `name` is a Rust String handle.
#guard match call [.ref .shr .call .str] (.adt config [] []) with
  | .ok (_, (p, _)) => p.lin
  | _ => false
-- The inline Date is not linear (Copy, no drop glue); the inline HashMap is.
#guard match call [] (.adt date [] []), call [] (.adt mapU32 [] []) with
  | .ok (_, (d, _)), .ok (_, (m, _)) => !d.lin && m.lin
  | _, _ => false

/-! ### With every assumption taken (`Caps.all`) -/

def Eall : Env := { E with caps := Caps.all }

def call2 (ps : List RTy) (r : RTy) : Res (List PW × PW) := mapCall Eall 30 ps r
def callL (ps : List RTy) (r : RTy) : Res (List PW × PW) :=
  mapCall { E with caps := { lifetimes := true } } 30 ps r

-- L: Regex::as_str<'a>(&'a self) -> &'a str becomes
--    fn as_str<k: Lifetime>(self: Ref<k, Regex>) -> Ref<k, str>
#guard match callL [.ref .shr (.key 0) (.adt regex [] [])] (.ref .shr (.key 0) .str) with
  | .ok ([(.lent (.key 0) .shr (.handle "Regex"), _)], (.lentStr (.key 0) .shr, _)) => true | _ => false
-- L: HashMap::get(&self, &u32) -> Option<&u32> still copies the scalar
#guard ok (callL [.ref .shr (.key 0) (.adt mapU32 [] []), .ref .shr .call (.int .u32)]
  (.option (.ref .shr (.key 0) (.int .u32))))
-- L: Regex::find_iter -> Matches<'r, 'h>: a linear handle that holds both borrows
#guard match callL [.ref .shr (.key 0) (.adt regex [] []), .ref .shr (.key 1) .str]
    (.adt matches_ [.key 0, .key 1] []) with
  | .ok (_, (.borrowing "Matches" [.key 0, .key 1], .handle)) => true | _ => false
-- L: fn longest<'a>(&'a str, &'a str) -> &'a str: one key for both arguments
#guard ok (callL [.ref .shr (.key 0) .str, .ref .shr (.key 0) .str] (.ref .shr (.key 0) .str))
-- L: a result may not borrow a lifetime no argument carries
#guard refusedBy (callL [.ref .shr (.key 0) .str] (.ref .shr (.key 1) .str))
  (fun | .lifetimeNotInScope => true | _ => false)
-- L: fn names() -> Vec<&'static str>: borrows only 'static
#guard match callL [] (.vec (.ref .shr .caller .str)) with
  | .ok (_, (.borrowing "RVec" [.caller], _)) => true | _ => false
-- L: fn words<'a>(&'a self) -> Vec<&'a str>
#guard ok (callL [.ref .shr (.key 0) (.adt regex [] [])] (.vec (.ref .shr (.key 0) .str)))
-- L: fn chars<'a>(&'a str) -> impl Iterator + 'a captures the argument's lifetime
#guard match mapCall { E with caps := { lifetimes := true } } 30
    [.ref .shr (.key 0) .str] (.implTrait counter) with
  | .ok (_, (.borrowing _ [.key 0], _)) => true | _ => false
-- L: fn push<'a>(v: &mut Vec<&'a str>, s: &'a str): the Vec holds the key
#guard ok (callL [.ref .excl .call (.vec (.ref .shr (.key 0) .str)), .ref .shr (.key 0) .str] .unit)
-- L3: fn new<'a>() -> Matches<'a, 'a>: a lifetime no argument carries is the caller's choice
#guard match callL [] (.adt matches_ [.caller, .caller] []) with
  | .ok (_, (.borrowing "Matches" [.caller, .caller], _)) => true | _ => false
-- L3: but a `'static` borrow flowing into Rust is refused: Proverb cannot show `'static`
#guard refusedBy (callL [.ref .shr .caller .str] .unit) (fun | .callerLifetimeArgument => true | _ => false)
#guard refusedBy (call [.ref .shr .caller .str] .unit) (fun | .callerLifetimeArgument => true | _ => false)
-- fn walk<V: Visitor>(&self, v: &V), `Visitor` with a generic method. Without trait
-- values, `V` is instantiated only at Rust types implementing it
def noD : Env := { E with caps := { Caps.all with anyValues := false } }
#guard !ok (call [.ref .shr .call (.adt regex [] []), .ref .shr .call (.param 0 [.tr visitor])] .unit)
#guard match mapCall noD 30 [.ref .shr .call (.adt regex [] []), .ref .shr .call (.param 0 [.tr visitor])] .unit with
  | .ok ([_, (.ref .shr (.generic _), .ptr .shr .inst)], _) => true | _ => false
-- … and `&dyn Visitor` has no instance to pick
#guard !ok (mapCall noD 30 [.ref .excl .call (.dyn visitor false)] .unit)
-- D: with trait values, a Proverb object implements the generic method through its dictionary
#guard match call2 [.ref .shr .call (.adt regex [] []), .ref .shr .call (.param 0 [.tr visitor])] .unit with
  | .ok ([_, (.implRef "Visitor" .shr _, _)], _) => true | _ => false
#guard ok (call2 [.ref .excl .call (.dyn visitor false)] .unit)
-- L: fn set_sink<'a>(b: Matches<'a, 'a>, s: &'a mut dyn Sink) -> Matches<'a, 'a>:
-- a Proverb object Rust keeps while `'a` lives
#guard match callL [.adt matches_ [.key 0, .key 0] [], .ref .excl (.key 0) (.dyn sink false)]
    (.adt matches_ [.key 0, .key 0] []) with
  | .ok ([_, (.lentImpl (.key 0) "Sink" .excl _, .vtable .excl _ false)], _) => true | _ => false
-- `&&T`: a pointer to a `Ref` (with L)
#guard ok (call2 [.ref .shr (.key 0) (.ref .shr (.key 1) (.adt regex [] []))] .unit)
#guard !ok (call [.ref .shr .call (.ref .shr (.key 1) (.adt regex [] []))] .unit)
-- `&mut &mut [u8]` (`impl BufMut for &mut [u8]`): the inner fat pointer needs W
#guard refusedBy (callL [.ref .excl .call (.ref .excl (.key 0) (.slice (.int .u8)))] .unit)
  (fun | .notSameLayout => true | _ => false)
#guard ok (call2 [.ref .excl .call (.ref .excl (.key 0) (.slice (.int .u8)))] .unit)
-- N2: fn exit(i32) -> !
#guard !ok (call [.int .i32] .never)
#guard ok (call2 [.int .i32] .never)
-- G: fn open<P: AsRef<str>>(path: P)
#guard !ok (call [.param 0 [.asStr]] .unit)
#guard ok (call2 [.param 0 [.asStr]] .unit)
-- G: fn parse<T: FromStr>(&str) -> T: one instance per Proverb `T: FromRust` the program uses
#guard refusedBy (call [.ref .shr .call .str] (.param 0 [.other])) (fun | .unresolvedParam => true | _ => false)
#guard match call2 [.ref .shr .call .str] (.param 0 [.other]) with
  | .ok (_, (.generic _, .inst)) => true | _ => false
-- G: <T as IntoIterator>::Item is fixed per instance too
#guard ok (call2 [] (.assoc "<T as IntoIterator>::Item"))
-- N7: HashMap::retain<F: FnMut(&u32) -> bool>(&mut self, f: F)
#guard refusedBy (call [.ref .excl .call (.adt mapU32 [] []), .param 0 [.tr keepFn]] .unit)
  (fun | .unresolvedParam => true | _ => false)
#guard refusedBy (mapCall { E with caps := { toRust := true } } 30
    [.ref .excl .call (.adt mapU32 [] []), .param 0 [.tr keepFn]] .unit)
  (fun | .closureUnsupported => true | _ => false)
#guard ok (call2 [.ref .excl .call (.adt mapU32 [] []), .param 0 [.tr keepFn]] .unit)
-- N7: Entry::or_insert_with<F: FnOnce() -> u32>(self, f: F): called once, by value
#guard ok (call2 [.adt mapU32 [] [], .param 0 [.tr makeFn]] (.int .u32))
-- fn sum_days(&[NaiveDate]) -> u32: inline elements hold Rust's own bytes, so a view
#guard ok (call [.ref .shr .call (.slice (.adt date [] []))] (.int .u32))

/-! ### Symmetric signatures, defaults, reference instances, statics -/

-- A Proverb Replacer implements only `replace_append`; `no_expansion` keeps Rust's default
#guard ok (call [.ref .shr .call (.adt regex [] []), .ref .shr .call .str, .ref .excl .call (.dyn replacer false)] .string)
#guard match mapMethods E 30 .toProverb false "Replacer"
    ((E.trait replacer).map (·.methods) |>.getD []) with
  | .ok sigs => sigs.length == 1 | _ => false
-- A Rust Replacer offers both
#guard match mapMethods Eall 30 .toRust false "Replacer"
    ((E.trait replacer).map (·.methods) |>.getD []) with
  | .ok sigs => sigs.length == 2 | _ => false
-- Pattern 1: a Proverb object whose method returns a borrow of itself:
--   fn name<k>(self: Ref<k, Self>, id: u32) -> Ref<k, str>
#guard !ok (call [.ref .shr .call (.dyn lookup false)] .unit)
#guard match callL [.ref .shr .call (.dyn lookup false)] .unit with
  | .ok ([(.implRef "Lookup" .shr [([.scalar .u32], .lentStr (.key 0) .shr)], _)], _) => true | _ => false
-- Pattern 2: a higher-ranked closure returning a borrow of its argument:
--   |k: Lifetime, r: Ref<k, Regex>, alive: &Alive(k)| -> Ref<k, str>
#guard !ok (mapCall { E with caps := { toRust := true, closures := true } } 30 [.param 0 [.tr project]] .unit)
#guard match call2 [.param 0 [.tr project]] .unit with
  | .ok ([(.implOwned _ [([.lent (.key 0) .shr (.handle "Regex")], .lentStr (.key 0) .shr)] _, _)], _) => true
  | _ => false
-- A callback may not return a borrow its inputs do not carry
#guard !ok (mapSig Eall 30 .toProverb [] [.ref .shr (.key 0) .str] (.ref .shr (.key 1) .str))
-- Reference instances: fn wrap<T>(x: T) -> Vec<T> at T = &'k str is a handle holding k,
-- and the generated function needs(&Alive(k))
#guard match mapInstance Eall 30 [.param 0 []] (.vec (.param 0 [])) [.ref .shr (.key 0) .str] with
  | .ok sig => (match sig.2.1 with | .borrowing "RVec" [.key 0] => true | _ => false) && callNeeds sig == [0, 0]
  | _ => false
-- S: a 'static argument is a Ref<Static, T>: a Proverb static, or an explicitly leaked value
#guard !ok (callL [.ref .shr .caller .str] .unit)
#guard match call2 [.ref .shr .caller .str] .unit with
  | .ok ([(.lentStr .caller .shr, _)], _) => true | _ => false

/-! ### Nested references, slices, Rust objects, fn pointers, proxies -/

-- `&[&str]` (`Regex::new_many`): with L, element `Ref`s rebuilt (N9) or a view (W)
#guard !ok (callL [.ref .shr .call (.slice (.ref .shr (.key 0) .str))] .unit)
#guard ok (mapCall { E with caps := { lifetimes := true, wideLen := true } } 30
  [.ref .shr .call (.slice (.ref .shr (.key 0) .str))] .unit)
#guard ok (mapCall { E with caps := { lifetimes := true, copySlices := true } } 30
  [.ref .shr .call (.slice (.ref .shr (.key 0) .str))] .unit)
-- `&mut [T]` generic (`fastrand::shuffle`): per instance
#guard ok (call2 [.ref .excl .call (.slice (.param 0 []))] .unit)
-- `fn source(&self) -> Option<&dyn Error>`: a Rust object lent to Proverb, a boxed fat pointer
#guard match callL [.ref .shr (.key 0) (.adt regex [] [])] (.option (.ref .shr (.key 0) (.dyn counter false))) with
  | .ok (_, (.enum_ "Option" [.unit, .borrowing "&dyn Counter" [.key 0]] true, _)) => true | _ => false
-- a callback given `&dyn Counter` gets a Rust object for the call, not a Proverb one
#guard match mapSig E 30 .toProverb [] [.ref .excl .call (.dyn counter false)] .unit with
  | .ok ([(.ref .excl (.handle "&dyn Counter"), _)], _) => true | _ => false
-- `-> Box<dyn Counter + 'a>` borrows: a handle holding `a`; plain `Box<dyn Counter>` is owned
#guard match callL [.ref .shr (.key 0) (.adt regex [] [])] (.boxed (.dyn counter false (.key 0))) with
  | .ok (_, (.borrowing _ [.key 0], _)) => true | _ => false
#guard !ok (call [.ref .shr (.key 0) (.adt regex [] [])] (.boxed (.dyn counter false (.key 0))))
#guard match call [] (.boxed (.dyn counter false)) with
  | .ok (_, (.handle _, _)) => true | _ => false
-- `-> fn(u32) -> u32`: a Rust fn pointer as a handle the shim calls
#guard match call [] (.fnPtr [.int .u32] (.int .u32)) with
  | .ok (_, (.handle "RFn", .handle)) => true | _ => false
-- static proxy: `trait Codec { fn read(bytes: &[u8]) -> Self; fn encode(&self, out: &mut String); }`
-- cannot be a vtable; with G a Proverb type implements it through a proxy
#guard match implementable E 30 codec with | .ok _ => false | .error _ => true
#guard match implementable Eall 30 codec with | .ok _ => true | .error _ => false
-- generic methods: refused without trait values, implemented through the dictionary with them
#guard match implementable noD 30 visitor with | .ok _ => false | .error _ => true
#guard match implementable Eall 30 visitor with | .ok _ => true | .error _ => false

/-! ### Exact layouts, f16/f128, addresses, unsafe fns, `impl Trait` given to callbacks -/

-- `#[repr(C)]` with C-layout fields: Proverb's layout, so `&[PointC]` is a view
#guard RTy.same E 30 (.adt pointC [] [])
#guard ok (call [.ref .shr .call (.slice (.adt pointC [] []))] (.float 64))
-- `repr(Rust)` gives no layout promise: converted element by element (N9), else refused
#guard !(RTy.same E 30 (.adt pointR [] []))
#guard refusedBy (call [.ref .shr .call (.slice (.adt pointR [] []))] (.float 64))
  (fun | .sliceOfNonScalar => true | _ => false)
#guard ok (call2 [.ref .shr .call (.slice (.adt pointR [] []))] (.float 64))
-- the rest of the layout table
#guard RTy.same E 30 (.int .usize) && RTy.same E 30 (.array (.float 32) 4) && RTy.same E 30 (.ref .shr .call (.adt regex [] []))
#guard !(RTy.same E 30 .char) && !(RTy.same E 30 (.int .u128)) && !(RTy.same E 30 (.tuple [.int .u8]))
#guard !(RTy.same E 30 (.option (.int .u32))) && !(RTy.same E 30 (.adt regex [] []))
#guard !(RTy.same E 30 (.ref .shr .call .str)) && RTy.same Eall 30 (.ref .shr .call .str)
-- `&[&str]`: a view with W, rebuilt otherwise
#guard RTy.same Eall 30 (.ref .shr (.key 0) .str)
-- f16 and f128: their bits by default, Proverb floats with F; f128 is two halves on the wire
#guard match call [.float 16] (.float 128) with
  | .ok ([(.scalar .u16, _)], (.scalar .u128, .struct_ [.scalar .u64, .scalar .u64])) => true | _ => false
#guard match call2 [.float 16] (.float 128) with
  | .ok ([(.scalar .f16, .scalar .f16)], (.scalar .f128, _)) => true | _ => false
#guard !ok (call [.float 80] .unit)
-- `fn as_ptr(&self) -> *const u8`: an address out of Rust grants nothing
#guard match call [.ref .shr .call (.adt regex [] [])] (.rawPtr .shr (.int .u8)) with
  | .ok (_, (.addr .shr, .ptr .shr .unit)) => true | _ => false
-- `unsafe fn from_raw(p: *mut u8)`: a pointer into Rust needs a contract
#guard refusedBy (call [.rawPtr .excl (.int .u8)] .unit) (fun | .rawPointer => true | _ => false)
-- `unsafe fn get_unchecked(&self, i: usize) -> u32`: refused without a contract
#guard refusedBy (mapFn E 30 true false [.ref .shr .call (.adt regex [] []), .int .usize] (.int .u32))
  (fun | .unsafeNeedsContract => true | _ => false)
#guard ok (mapFn E 30 true true [.ref .shr .call (.adt regex [] []), .int .usize] (.int .u32))
-- with a contract, `from_raw(p: *mut u8)` takes a `Ptr` the contract accounts for
#guard ok (mapFn E 30 true true [.rawPtr .excl (.int .u8)] .unit)
-- a callback given `impl Counter` (rustls's `alpn`): with D, a Rust value behind a handle
#guard !ok (mapSig noD 30 .toProverb [] [.implTrait counter] .unit)
#guard ok (mapSig Eall 30 .toProverb [] [.implTrait counter] .unit)

end Examples

end Bridge
