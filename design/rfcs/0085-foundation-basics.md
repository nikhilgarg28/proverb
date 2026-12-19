# RFC 0085: The basics in `foundation`, and one value type for memory

- **Status:** draft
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
   encodes a value into it. One trusted lemma, `Val::of_inj`, says that
   the encoding is injective at each type. It holds only for *storable*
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
criteria.

## Motivation

Layer 1 of RFC 0082, written in `foundation`, starts like this:

```proverb
// foundation/memory/typed.prvb
use foundation::logical::{Nat, Val};
use foundation::option::Option;

#[derive(Logical)]
pub struct Mem {
    bytes: foundation::bytes::Mem,      // layer 0
    records: Loc -> Option<Val>,       // one ghost record per location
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
own code needs: what Option's and the comparison traits' signatures
mention, references for `&self`, and `Ptr` for RFC 0082's `via`.

| From | To | Items |
|---|---|---|
| `std::marker` | `foundation::marker` | `Copy`, `Discard`, `Logical`, `Closed`, `Phantom`, `Drop` |
| `std::logical` | `foundation::logical` | `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `List`, `False`, `Model`, `ModelOf`, `PartialEquiv`, `Equiv` |
| `std::option` | `foundation::option` | `Option` |
| `std::cmp` | `foundation::cmp` | `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Ordering` |
| `std::lifetime` | `foundation::lifetime` | `Lifetime`, the reference types, the lifetime rules |
| `std::perm` | `foundation::perm` | `Asset` (RFC 0082 already places `Charter` and `Share` there) |
| `std::mem` | `foundation::mem` | `Ptr`, `size_of`, `align_of` |

The following move with the declarations they serve:

- every implementation of a moved trait for a moved type, including the
  generated ones for `()` and tuples;
- the language items elaboration inserts, such as `unreachable`, the list
  items, `int.to_nat`, `logic.pow`, and the operator traits with `Widen`.

The primitive types and their implementations stay in `std`. `std` owns the
primitive types, so the orphan rule allows it to implement `foundation`'s
traits for them. The root permissions (`Abort`, `Heap`, `Globals`) also stay
in `std`.

Each `std` module keeps a `pub use` of what left it, variants included.
Re-exports preserve identity (`mod.coherence`), so an `impl` written
through either path is one implementation, and two of them overlap
(`litmus/foundation/basics-one-declaration-overlap.reject.prvb`). Every
package may name `foundation`. Inside `foundation` the prelude is the part
of the prelude that `foundation` declares, and elsewhere it is unchanged.

### `Val` and the encoding

```proverb
use foundation::logical::{Val, Plain, Store};

logic fn same<T: Logical + Store>(a: T, b: T, h: @(Val::of(a) === Val::of(b))) -> @(a === b) {
    Val::of_inj(a, b, h)
}
```

- **`logic.val`.** `Val` is a small logical type with no constructors and
  no operations of its own, so two `Val`s can only be compared. `Val::of`
  encodes a value of any storable type. `Val::of_inj` is the one trusted
  lemma: at one type, equal encodings mean equal values. Encodings of
  values of two different types are unrelated, and nothing says whether
  they are equal. `Val`, `Val::of` and `Val::of_inj` are declarations of
  the kernel's prelude. `foundation` binds them by language item, as `List`
  and `Charter` are bound (`core.check.bound`). A load gets its value back
  by `choose` from a proof that a record is `Val::of(v)` for some `v` of
  the load's type. The load's permission names that type.
- **`logic.store`** defines two marker classes structurally, as `Copy` is
  defined. Neither can be implemented by hand.
  - A type is **plain** (`Plain`) when it does not mention `Val`.
  - A type is **storable** (`Store`) when `Val` occurs in it only in
    positive positions. Concretely, the argument of every function type in
    it is plain, and `Set<A>` counts as a function from `A` to `Prop`.

  Every plain type is storable. `Val` itself is storable but not plain.
  So are `Option<Val>`, a `Share` whose stake holds a `Val`, a `Grant`, a
  `Box`, and a function `Loc -> Option<Val>`. `Val -> Prop`, `Set<Val>`
  and `Set<Box<u32>>` are not storable. A proposition and a proof type are
  plain whatever they mention. A type parameter is plain or storable only
  when its bound says so. A trait value type (RFC 0012) is neither, for
  now (Q5).

Memory's operations are generic over `T: Store`, and so are the Heap's
`Grant<T, a, f>`, `Box<T>` and `Vec<T>` that build on them. Everything else
about `Val` is ordinary: it is small, so `Option<Val>`, `Share<HeapStake,
..>` and `Mem` are ordinary types and ordinary generic arguments. RFC
0082's Heap keeps its one stake type, which holds each cell's `Val`. A
retype (transmute) needs no exchange between charters.

### Why it is consistent

`Val::of_inj` is trusted. When the build lands, `design/TRUST.md` lists it
as `trusted.val-encoding`, with this argument. The argument is a model. It
is not proved in Lean.

The usual set model of the kernel's logic interprets the first universe
as the sets of rank below an inaccessible cardinal κ₂. Choose a smaller
inaccessible κ₁ (the model of Lean with two universes already assumes two).
Then:

1. Interpret every plain type as a set of rank below κ₁. This is possible
   because the sets below κ₁ are closed under every type former of the
   first universe, and a plain type mentions neither `Val` nor a type
   parameter that might.
2. Interpret `Val` as a set of cardinality κ₁. It is not plain, and its
   rank is below κ₂, so it is in the first universe.
3. Every storable type then has at most κ₁ elements.
   - Finite products and sums keep the bound.
   - A function from a plain `A` (fewer than κ₁ elements) to a type with
     at most κ₁ has at most κ₁^|A| = κ₁ elements, because κ₁ is
     inaccessible.
   - An inductive type whose fields are storable has at most κ₁
     elements, because its branching is plain and κ₁ is regular.
   - Propositions have at most one proof.
4. For each storable type choose an injection into `Val` (the metatheory
   has choice), and interpret `Val::of` as that injection. `Val::of_inj`
   then holds.

Without the restriction there is no such model: `Val -> Prop` has 2^κ₁
elements, more than `Val`. That is the same reason Cantor's argument
derives `false` inside the logic. A type that is not storable is therefore
rejected wherever `Store` is needed, with code P0291.

### The cost

Code generic over the heap's types writes `T: Store`, as it writes
`T: Copy`. A value whose logical part is a predicate over heap-bearing
types cannot be stored, for example a struct with a logical field
`seen: Snap<Set<Box<u32>>>`. The same limit holds in Lean, where memory at
one universe level cannot hold predicates over itself. Iris lifts it with
step-indexing, a different logic.

## Rules

| Rule | Examples |
|---|---|
| `mod.foundation.basics` | `litmus/foundation/basics-one-declaration.accept.prvb`, `litmus/foundation/basics-one-declaration-overlap.reject.prvb` |
| `logic.val` | `litmus/foundation/val-of-injective.accept.prvb`, `litmus/foundation/val-across-types.reject.prvb`, `litmus/foundation/val-in-option.accept.prvb` |
| `logic.store` | `litmus/foundation/val-of-injective.accept.prvb`, `litmus/foundation/val-in-option.accept.prvb`, `litmus/foundation/val-predicate.reject.prvb`, `litmus/foundation/store-plain-domain.accept.prvb`, `litmus/foundation/store-generic-domain.reject.prvb`, `litmus/foundation/store-generic-plain.accept.prvb`, `litmus/foundation/store-by-hand.reject.prvb` |

One new code: P0291 (a type that is not storable where `Store` is needed),
planned.

## Rules revised when built

These rules keep their text until the build lands. Then each reads as
shown here.

| Rule | Revision |
|---|---|
| `mod.std` | Every package may also name `foundation`. |
| `mod.std.builtin` | The marker classes, `Plain`, `Store`, the built-in logical types, `Val`, `Ptr`, `size_of` and `align_of` are declared in `foundation` (in `foundation::marker`, `foundation::logical` and `foundation::mem`). `std` re-exports them at their current paths, `Val`, `Plain` and `Store` included. The primitive types stay in `std::prim`. "That module" for `mod.coherence` is the `foundation` one. |
| `mod.std.trusted` | "a function of `std`" reads "a function of `foundation` or `std`", and "outside `std`" reads "outside them". |
| `mod.std.pending` | Applies to `foundation` as to `std`. |
| `mod.prelude` | The "Declared in" column names `foundation` for moved names, and the prelude inside `foundation` is defined. |
| `core.check.bound` | "a readable declaration in `std`" and "only `std` declares language items" both read "`foundation` or `std`". `Val`, `Val::of` and `Val::of_inj` join the bound declarations. |
| `types.logical.snapshot` | "`std::logical` declares" reads "`foundation::logical` declares". |
| `logic.index.list` | "`std`'s `get`" reads "`foundation`'s `get`". |
| `life.rules` | The lifetime rules are trusted declarations of `foundation`. |
| `core.sound.trusted` | The trusted rules are those of `foundation` and `std`. `design/TRUST.md` names their new home, `Share` (its `Deed` entry is stale since PR 305) and `trusted.val-encoding`. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Each moved basic has one declaration with two paths. Two new marker classes, `Plain` and `Store`, decided by the type's structure. |
| Contracts, logic and proofs | One new trusted lemma, `Val::of_inj`, restricted to storable types. Every type stays in the first universe, and `Val` is an ordinary generic argument. |
| Ownership and permissions | References, `Asset`, `Charter` and `Share` live in `foundation`. The root permissions stay in `std`. RFC 0082's Heap keeps one stake type holding `Val`, and `Grant<T, ..>` needs `T: Store`. |
| Erasure and runtime behavior | None. `Val` is logical and erases. |
| Modules, compilation and caching | `foundation` is checked before `std`, per the decision `foundation-is-its-own-crate` (built as PR 300). Moving declarations changes `std`'s checked Core and the sysroot. |
| C interoperability | None. |
| Diagnostics | P0291, planned. |
| Trust model and Lean model | The share rules' and the lifetime rules' trusted declarations move. `TRUST.md` says so and gains `trusted.val-encoding`. The Lean kernel's prelude gains `Val`, `Val::of` and the axiom first, then the Rust kernel. The Lean machine model's abstract value type (`Vs.V`) already assumes the same lemma. |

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
- The Lean model of RFC 0082 (`lean/Proverb/Machine`) is written over an
  abstract value type with an injective encoding as a hypothesis. This RFC
  makes that hypothesis the kernel's, for storable types.

## Unresolved questions

- Q1 (which basics move), Q2 (the spelling of `Val`, `Plain` and `Store`)
  Q4 (whether `Store` is written or implied on type parameters) and Q5
  (whether trait values can be storable) are in
  [issues/foundation-basics.md](../../issues/foundation-basics.md), with
  recommendations. Q3 (how the Heap keeps its stakes small) is decided.
- Build order. The move needs only Q1.
  1. Move the basics with `std` re-exports: the Lean reference first, then
     the resolver, sysroot and std. Verified by `lean-compare resolve` and
     `types` and by the moved litmus.
  2. Lean kernel: `Val`, `Val::of` and the axiom in the prelude; `Plain`
     and `Store` in the Lean reference's class check.
  3. The Rust kernel, then the class check and P0291 in the compiler.
     Verified by this RFC's litmus and the kernel litmus.
  4. RFC 0082's layer 1 in `foundation`.
