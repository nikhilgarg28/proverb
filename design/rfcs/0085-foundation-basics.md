# RFC 0085: The basics in `foundation`, and one value type for memory

- **Status:** proposed
- **Issue:** issues/foundation-basics.md
- **Supersedes:** none

## Summary

RFC 0082 puts typed memory, Corps and places in a crate below `std`
called `foundation`. Written in Proverb logic, that crate needs two things
the language does not give it today:

1. **The basics.** `Option`, `Nat`, `Snap`, references, `Ptr` and the
   marker classes are declared in `std`, or by the specification "in
   `std`", and `foundation` cannot import from the crate above it. This
   RFC declares them in `foundation`. `std` re-exports them at their current
   paths, so every `std::` path keeps working and names the same
   declaration.
2. **One type that holds the logical part of a value of any storable
   type.** A ghost record holds whatever was stored at a location. This RFC
   adds `Val`, an ordinary small logical type, and `Val::of<T>(v)`, which
   encodes a value into it. `Val::decode(d, v)` reads a value of the type
   back, and one trusted law, `Val::decode_of`, says decoding inverts
   encoding, so the encoding is injective at each type (`Val::of_inj`, a
   proved lemma). The law holds only for *storable*
   types, a structural class that excludes exactly the types Cantor's
   argument needs: functions and sets over types that mention `Val`.

Accepting it authorizes the move with `std` re-exports, the kernel prelude
declarations for `Val`, and the classes `Plain` and `Store`. Each is a
build PR, with the Lean model first where Core's logic is affected.

The owner decided the substance in the thread "Build the sequential machine
model up to Heap":
- 2026-12-19, 01:00Z to 02:25Z: the basics move, and `foundation` is its
  own crate.
- 2026-12-19, 06:51Z: the trusted encoding replaces the universe-level
  `Dyn` of the earlier draft.

Nothing in this RFC has run, and its litmus examples are its acceptance
criteria. Because `Val` is private, the litmus examples reach it through
`Grant`'s snapshot, and `Val::decode_of` and the proof of injectivity from
it are tested in the Lean kernel's litmus (build step 2).

## Motivation

Layer 1 of RFC 0082, written in `foundation`, starts like this:

```proverb
// foundation/memory/typed.prvb
use foundation::logical::{Nat, Val};
use foundation::option::Option;

#[derive(Logical)]
pub struct Mem {
    bytes: foundation::bytes::Mem,      // layer 0
    records: Loc -> Option<Rec>,       // one ghost record per location
}
```

Today `Nat` and `Option` exist only under `std`, and nothing can hold "the
logical part of a value of whatever type was stored here". A record field
of type `Snap<T>` fixes `T` for the whole memory. A user-visible `Any`
(RFC 0012) holds a trait value: it can be compared, but the value inside
cannot be recovered, and a load needs exactly that recovery.

A type that holds a value of every type is inconsistent if it is
unrestricted. If `Val::of` were injective at the type `Val -> Prop`, it
would inject a type's predicates into the type itself, and Cantor's
argument derives `false` (`litmus/foundation/val-predicate.reject.prvb`
is that case). The draft of this RFC avoided it as Lean does, with `Dyn`
one universe up. That made memory, its records and the Heap's stakes
large. Large types could not be generic arguments, so `Share<HeapStake>`,
and with it `Grant`, `Box` and `Vec`, could not be declared. Full universe
polymorphism would not have fixed it alone, because storing a `Box` would
then have needed memory one level higher again.

This RFC keeps every type in one universe. It trusts one lemma, and
restricts it to the types for which the lemma has a model (see
[Why it is consistent](#why-it-is-consistent)).

## Design

### Basics in `foundation`

```proverb
use foundation::option::Option as Base;
use std::option::Option;

fn pick(o: Base<u32>) -> Option<u32> { o }   // one declaration, two paths
```

`mod.foundation.basics` lists what moves. Its test is what `foundation`'s
own code needs now (the owner's Q1 decision, 2026-12-19: move the minimum,
and more as needed): what `Option`'s signatures and impls mention, the
permission types, and `Ptr` for RFC 0082's `via`.

| From | To | Items |
|---|---|---|
| `std::marker` | `foundation::marker` | `Copy`, `Discard`, `Logical`, `Closed`, `Phantom`, `Drop` |
| `std::logical` | `foundation::logical` | `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `List`, `False`, `Model`, `ModelOf`, `PartialEquiv`, `Equiv` |
| `std::option` | `foundation::option` | `Option` |
| `std::cmp` | `foundation::cmp` | `PartialEq`, `Eq` |
| `std::perm` | `foundation::perm` | `Fungible`, `Charter`, `Asset`, `Share` |
| `std::mem` | `foundation::mem` | `Ptr`, `size_of`, `align_of` |

The following move with the declarations they serve:

- every implementation of a moved trait for a moved type, including the
  generated ones for `()` and tuples;
- the language items declared in the moved modules, such as `logic.pow`
  and the model's.

`PartialEq` and `Eq` move because `Option`'s model equivalence is bounded
by `T: PartialEq` (bounding `ModelOf<T>` instead names an associated type,
which `core.check.impl.founded` refuses), and an impl of a `foundation`
trait for `Option` must be in `foundation` (`mod.coherence`). Their impls
for `bool`, `char`, the integer types, `()` and tuples move with them, so
that `foundation`'s own code can compare an `Option<u32>`. The orders
(`PartialOrd`, `Ord`, `Ordering`), the operator traits, `Widen`, the
lifetime module, the primitive types and their inherent methods stay in
`std`, and so do the impls of those traits for moved types: `std` owns the
trait. The root permissions (`Abort`, `Heap`, `Globals`) also stay in
`std`. Later moves follow the same test.

Each `std` module keeps a `pub use` of what left it, variants included.
Re-exports preserve identity (`mod.coherence`), so an `impl` written
through either path is one implementation, and two of them overlap
(`litmus/foundation/basics-one-declaration-overlap.reject.prvb`). Every
package may name `foundation`. Inside `foundation` the prelude is the part
of the prelude that `foundation` declares, and elsewhere it is unchanged.

### `Val` and the encoding

```proverb
// inside foundation
use foundation::logical::Val;
use foundation::marker::{Plain, Store};

// a typed load reads its value back
logic fn back<T: Logical + Store>(d: T, x: T) -> @(Val::decode(d, Val::of(x)) === x) {
    Val::decode_of(d, x)
}

// `Val::of_inj(a, b, h: @(Val::of(a) === Val::of(b))) -> @(a === b)` is
// proved from it: decode both sides of `h` with default `a`.
```

- **`logic.val`.** `Val` is an opaque type constant of the kernel's
  prelude, not an inductive type, so nothing proves it empty or inhabited
  except through `Val::of`. It has no operations of its own, so two `Val`s
  can only be compared. `Val::of` encodes a logical value of a storable
  type. `Val::decode(d, v)` reads a value of a storable type back from
  `v`, with `d` returned when `v` is not an encoding at that type.
  `Val::decode_of(d, x)` is the one trusted law: decoding `Val::of(x)` at
  the same type gives `x`. Injectivity at one type (`Val::of_inj`) is a
  lemma proved from it in `foundation`. Encodings of values of two
  different types are unrelated, and nothing says whether they are equal.
  `foundation` binds `Val`, `Val::of`, `Val::decode` and `Val::decode_of`
  by language item, as `List` and `Charter` are bound
  (`core.check.bound`). They and `Val::of_inj` are `pub(crate)` in
  `foundation`: no other package, `std` included, can name them, and no
  diagnostic names `Val`. Users see only `Store` and `Plain`.
- **`Val` holds snapshots, never permissions.** `Val::of` takes logical
  values only. A permission's place in a record is its snapshot
  `Snap<P>`, which is logical and copyable. `choose` gives back a value of
  a logical type, so it can give back a snapshot and never a permission.
  The permissions inside a stored value come back to the program through
  RFC 0082's typed `take`, whose contract hands them back. They never come
  back through `choose`, and a record also says which Shares it holds (see
  below), so the Corp's counting of stakes (`stakes<C>`) stays exact.
- **`logic.store`** defines two marker classes, `Plain` and `Store`, in
  `foundation::marker`, re-exported as `std::marker::Plain` and
  `std::marker::Store`. Neither can be implemented or derived by hand.
  - A type is **plain** when it does not mention `Val`.
  - A type is **storable** when every function type in it, at any depth,
    has a plain argument type, and every `Set<A>` in it has a plain `A`.

  Both are decided on the type after its aliases are expanded, its
  associated types normalized and `Snap`, `Held` and `ModelOf` computed.
  The check sees through private fields, as the `Copy` check does, so
  which classes a type is in belongs to its interface. A type parameter, or
  an associated type that does not normalize, is plain or storable only
  when its bound says so. A generic declaration's classes are decided from
  a summary of how it uses each parameter: storability needs a parameter
  to be plain when it occurs in a function's argument or a `Set`, and
  storable otherwise. The summary is computed once per declaration, not by
  substituting through its fields.

  Every plain type is storable. A proposition and a proof type are plain
  whatever they mention, and `Prop` is plain. `Val` itself is storable but
  not plain. So are `Option<Val>`, `Nat -> Val`, a `Share` whose stake
  holds a `Val`, a `Grant`, and a `Box`. `Val -> Prop`, `Set<Val>`,
  `Set<Option<Val>>`, `(Nat -> Val) -> bool`, `F<Val>` for
  `struct F<T> { f: T -> Nat }`, and `Set<Snap<Box<u32>>>` are not
  storable. A trait value type is not plain, and whether it is storable is Q5.
- **The kernel checks storability.** The kernel cannot run a structural
  check on types that proofs compute, for example by recursion into a
  universe. So `Plain` and `Store` are kernel predicates on the first
  universe, opaque constants of the prelude. `Val::of`, `Val::decode` and
  `Val::decode_of` take a proof of `Store(T)`. Proofs of `Plain` and `Store` come only from
  the prelude's closure facts:
  - `Store(Val)`, `Plain(Prop)`, `Plain(Nat)` and `Plain(Int)`;
  - plain implies storable;
  - a function or a dependent function type is plain when its argument
    and result are plain, and storable when its argument is plain and its
    result storable;
  - `Set<A>` is plain when `A` is plain;
  - for each inductive declaration the kernel admits, one closure fact for
    each class, computed by the kernel from the constructors' argument
    types as above.

  The compiler's class check builds these proofs, and the kernel checks
  them. A bound `T: Store` is a hypothesis `Store(T)`.

- **Every runtime type is storable by construction.** A runtime type can
  fail to be storable only through a ghost field (a logical, `Snap`, proof
  or `Phantom` part). So a runtime struct or enum is checked once, where
  it is declared: each ghost field's type must be storable, given that
  every type parameter of the declaration is storable. Otherwise the field
  is rejected (P0291). The kernel gives every runtime type parameter an
  implicit hypothesis `Store(T)`, which the class check discharges at
  each instantiation, and that always succeeds because of the declaration
  rule.
- **Every model is plain.** A runtime type stands for its model in logic
  (`logic.fn.model`), so a ghost set over a parameter is written
  `Set<ModelOf<T>>`, and `Set<Box<u32>>` is a set of the boxes' contents.
  `Model::M` must be plain. A structural model is plain whenever its
  fields' models are, so the only types that need a hand-written model are
  those with a logical field that mentions `Val`: Corp stakes and
  `foundation`'s own types. `std` gives `Grant` a plain model, the cell's
  contents (`ModelOf<T>`), and leaves out its stake. A hand-written model
  that is not plain is rejected at its implementation. So ghost sets and functions over
  models are storable for every `T`, with nothing written.
- **The leftover case is inferred.** A ghost set of explicit snapshots
  over a parameter (`seen: Snap<Set<Snap<T>>>`) needs `T` plain. The
  compiler infers that requirement from the declaration and checks it
  where the type is used, as Rust's implied bounds work, so `Kept<u32>` is
  fine and `Kept<Box<u32>>` is an error naming the field.

Memory's operations, the Heap's `Grant<T, a, f>`, `Box<T>` and `Vec<T>`
need storable values and so take any runtime `T` with no bound. Code
generic over them writes nothing either (`litmus/foundation/store-generic-heap.accept.prvb`).
RFC 0082 requires each Corp's stake to be storable (`type Stake: Charter +
Store`), so a Corp author sees `Store` there. Everything else about `Val` is ordinary.
It is small, so `Option<Val>`, `Share<HeapStake, ..>` and `Mem` are
ordinary types and ordinary generic arguments. RFC 0082's Heap keeps its
one stake type, which holds each cell's `Val`. A retype (transmute) needs
no exchange between charters.

### Why it is consistent

`Val::decode`, `Val::decode_of` and the closure facts are trusted. When the build lands,
`design/TRUST.md` lists them as `trusted.val-encoding`, with this
argument, and `assumed.logic` names the model below. The argument is a
model. It is not proved in Lean.

The set model of the kernel's logic interprets its universes as the sets
of rank below an increasing sequence of inaccessible cardinals, one for
each universe the kernel uses. Choose one more inaccessible κ₁ below the
first of them, κ₂. Then:

1. Interpret `Plain(T)` as "T has rank below κ₁" and `Store(T)` as "T has
   at most κ₁ elements".
2. Interpret `Val` as a set of cardinality κ₁. Its rank is below κ₂, so it
   is in the first universe, and it is not plain.
3. Each closure fact holds.
   - The sets below κ₁ are closed under every type former of the first
     universe, so plain types stay plain.
   - A function from a plain `A` (fewer than κ₁ elements) to a type with
     at most κ₁ elements has at most κ₁^|A| = κ₁ elements, because κ₁ is
     inaccessible.
   - An inductive type whose constructor arguments are storable, with
     plain branching, has at most κ₁ elements, because κ₁ is regular.
   - Propositions have at most one proof.
4. For each storable type choose an injection into `Val` (the metatheory
   has choice), and interpret `Val::of` as that injection. Interpret
   `Val::decode(d, v)` as the `x` with `Val::of(x) = v` when there is one
   (unique, by injectivity) and `d` otherwise. `Val::decode_of` then
   holds.
5. The model's other parts do not change: no other prelude declaration,
   trusted rule (shares, lifetimes, statics), `choose`, or opaque type
   (trait values, layouts) mentions `Val`, `Plain` or `Store`. The build
   checks this against the list of the kernel's type formers, universes
   and axioms, and TRUST.md records it.

Without the restriction there is no such model: `Val -> Prop` has 2^κ₁
elements, more than `Val`. That is the same reason Cantor's argument
derives `false` inside the logic. A type that is not storable is therefore
rejected wherever `Store` is needed, with code P0291.

### What a record holds

RFC 0082's records need more than the value's encoding. A load and a copy
fault unless the record is copyable, and each Corp counts the Shares its
stakes are held in. So a record is:

```proverb
#[derive(Logical)]
pub struct Rec {
    snap: Val,                 // Val::of(snap!(v))
    copyable: bool,            // no linear part and no Share in v
    holds: List<(Nat, Val)>,   // each Share in v: its asset and its stake
}
```

A typed store computes `copyable` and `holds` from `T` and the value, and
the Corp invariant reads `holds` without knowing `T`. The Lean model
keeps the same facts (`ghost`, `copyable` and the holdings).

### The cost

Users write neither class in ordinary code, generic code included. Only
Corp authors (a stake type must be storable, and a hand-written model
over a permission is rejected) and `foundation`'s memory internals see
them.

A runtime type cannot have a ghost field that is a predicate over values
that hold heap permissions, for example `seen: Snap<Set<Snap<Box<u32>>>>`.
The error is at that field. A predicate over the values' models,
such as `Set<u32>`, is fine. The same limit holds in Lean, where memory at
one universe level cannot hold predicates over itself. Iris lifts it with
step-indexing, a different logic.

## Rules

| Rule | Examples |
|---|---|
| `mod.foundation.basics` | `litmus/foundation/basics-one-declaration.accept.prvb`, `litmus/foundation/basics-one-declaration-overlap.reject.prvb` |
| `logic.val` | `litmus/foundation/val-private.reject.prvb`, `litmus/foundation/store-grant.accept.prvb`, `litmus/foundation/store-set-of-grants.reject.prvb` |
| `logic.store` | `litmus/foundation/store-grant.accept.prvb`, `litmus/foundation/store-set-of-grants.reject.prvb`, `litmus/foundation/store-set-of-option.reject.prvb`, `litmus/foundation/store-higher-order.reject.prvb`, `litmus/foundation/store-plain-domain.accept.prvb`, `litmus/foundation/store-domain-argument.reject.prvb`, `litmus/foundation/store-domain-argument.accept.prvb`, `litmus/foundation/store-generic-domain.reject.prvb`, `litmus/foundation/store-generic-plain.accept.prvb`, `litmus/foundation/store-prop-field.accept.prvb`, `litmus/foundation/store-bound-at-call.reject.prvb`, `litmus/foundation/store-by-hand.reject.prvb`, `litmus/foundation/store-generic-heap.accept.prvb`, `litmus/foundation/store-runtime-ghost-field.reject.prvb`, `litmus/foundation/store-ghost-model-set.accept.prvb`, `litmus/foundation/store-ghost-snap-set.accept.prvb`, `litmus/foundation/store-ghost-snap-set.reject.prvb`, `litmus/foundation/store-model-plain.reject.prvb` |

One new code: P0291 (a type that is not storable where `Store` is needed,
or `Plain` or `Store` named by an `impl` or a `derive`), planned.

## Rules revised when built

These rules keep their text until the build lands. Then each reads as
shown here.

| Rule | Revision |
|---|---|
| `mod.std` | Every package may also name `foundation`. |
| `mod.std.builtin` | The marker classes, `Plain`, `Store`, the built-in logical types, `Ptr`, `size_of` and `align_of` are declared in `foundation` (in `foundation::marker`, `foundation::logical` and `foundation::mem`). `std` re-exports them at their current paths, `Plain` and `Store` included. `Val` is private to `foundation`. The primitive types stay in `std::prim`. "That module" for `mod.coherence` is the `foundation` one. |
| `mod.std.trusted` | "a function of `std`" reads "a function of `foundation` or `std`", and "outside `std`" reads "outside them". |
| `mod.std.pending` | Applies to `foundation` as to `std`. |
| `mod.prelude` | The "Declared in" column names `foundation` for moved names, and the prelude inside `foundation` is defined. |
| `core.check.bound` | "a readable declaration in `std`" and "only `std` declares language items" both read "`foundation` or `std`". `Val`, `Val::of`, `Val::decode` and `Val::decode_of` join the bound declarations. |
| `types.logical.snapshot` | "`std::logical` declares" reads "`foundation::logical` declares". |
| `logic.index.list` | "`std`'s `get`" reads "`foundation`'s `get`". |
| `life.rules` | The lifetime rules are trusted declarations of `foundation`. |
| `core.sound.trusted` | The trusted rules are those of `foundation` and `std`. `design/TRUST.md` names their new home, `Share` (its `Deed` entry is stale since PR 305) and `trusted.val-encoding` (`Val::of_inj` and the closure facts). `assumed.logic` names the model with the extra inaccessible. |
| `mach.model`, `mach.value` (RFC 0082) | A ghost record is a `Rec`: the encoding of the value's snapshot, whether it is copyable, and the Shares it holds. Typed memory's operations take `T: Store`. |
| `corp.trait` (RFC 0082) | `type Stake: Charter + Store`. |
| `types.logical.model` | `type M: Logical + Plain`: every model is plain. |
| `heap.grant` (RFC 0082) | `Grant<T, a, f>`'s value type is storable by the implicit `Store(T)` of every runtime type parameter; no bound is written. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Each moved basic has one declaration with two paths. Two new marker classes, `Plain` and `Store`, decided by the type's structure. |
| Contracts, logic and proofs | One new trusted law, `Val::decode_of` (with the opaque `Val::decode`), restricted to storable types, and the closure facts that prove storability in the kernel. Every type stays in the first universe, and `Val` is an ordinary generic argument. Neither `decode` nor `choose` gives back a permission from a `Val`. |
| Ownership and permissions | References, `Asset`, `Charter` and `Share` live in `foundation`. The root permissions stay in `std`. RFC 0082's Heap keeps one stake type holding `Val`, and `Grant<T, ..>` needs `T: Store`. |
| Erasure and runtime behavior | None. `Val` is logical and erases. |
| Modules, compilation and caching | `foundation` is checked before `std`, per the decision `foundation-is-its-own-crate` (built as PR 300). Moving declarations changes `std`'s checked Core and the sysroot. |
| C interoperability | None. |
| Diagnostics | P0291, planned. |
| Trust model and Lean model | The share rules' and the lifetime rules' trusted declarations move. `TRUST.md` says so and gains `trusted.val-encoding`. The Lean kernel's prelude gains `Val`, `Plain`, `Store`, `Val::of`, the lemma and the closure facts first, then the Rust kernel. Today the Lean proof kernel admits no axioms, so this is a new kind of prelude declaration there. |

## Alternatives

- **`Dyn` one universe up, with large types second-class.** This was this
  RFC's draft, chosen on 2026-12-19 at 02:42Z and 04:07Z. It trusts
  nothing, but the Heap's single stake would hold `Dyn` and be large, so
  `Grant`, `Box` and `Vec` could not be declared without per-type stakes,
  which need generic associated types (`gen.assoc` rules them out). The
  owner chose the trusted encoding instead (06:51Z).
- **Full universe polymorphism.** Lean's way. It is the most general and
  touches every generic declaration in Core, both kernels and elaboration.
  On its own it does not fix the Heap: a Heap stake of `Dyn` puts `Grant`
  one level up, and storing a `Box` needs memory a level higher again.
- **No restriction on the encoding.** It is simpler, but inconsistent:
  `litmus/foundation/val-predicate.reject.prvb` would derive `false`.
- **Step-indexing (Iris).** Iris breaks the same circularity with a
  "later" modality. That is a different logic and a research project for
  Proverb.
- **Keep the basics in `std`, with `foundation` as a module of `std`.**
  The owner rejected this (2026-12-19 01:00Z).

## Prior art

- Rust's `core` and `std`. `std` re-exports `core`'s items at the same
  paths, so `core::option::Option` and `std::option::Option` are one type,
  and `core` has no prelude of `std`'s.
- Lean 4. `Sigma` and `PSigma` live one universe above their components.
  Inductive types take their level from their fields, and propositions are
  impredicative.
- Iris. `gen_heap` keeps a heap of one fixed value type, the language's
  values, and higher-order ghost state is step-indexed.
- The Lean model of RFC 0082 (`lean/Proverb/Machine`) is written over one
  abstract value type `Values.V` with a typing relation. It does not
  encode Proverb's types, so it neither assumes nor checks `Val::decode_of`.
  Step 2 of the build adds that check of the closure facts' shapes.

## Unresolved questions

- Q1 (which basics move), Q2 (the spelling of `Val`, `Plain` and `Store`)
  Q4 (storability by construction, so user code writes no bound) and Q5
  (storable trait values) are in
  [issues/foundation-basics.md](../../issues/foundation-basics.md), with
  recommendations. Q3 (how the Heap keeps its stakes small) is decided.
- Build order. The move needs only Q1.
  1. Move the basics with `std` re-exports: the Lean reference first, then
     the resolver, sysroot and std. Verified by `lean-compare resolve` and
     `types` and by the moved litmus.
  2. Lean kernel: `Val`, `Plain`, `Store`, `Val::of`, the lemma and the
     closure facts in the prelude, with the per-inductive closure facts
     computed at admission; the class check in the Lean reference, which
     builds the proofs.
  3. The Rust kernel, then the class check and P0291 in the compiler.
     Verified by this RFC's litmus and the kernel litmus.
  4. RFC 0082's layer 1 in `foundation`.
