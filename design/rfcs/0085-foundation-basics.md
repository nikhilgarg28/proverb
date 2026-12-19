# RFC 0085: The basics in `foundation`, and large logical types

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
2. **A type that holds a value of any type.** A ghost record holds the
   logical part of whatever was stored at a location. This RFC adds `Dyn`,
   which pairs a type with a value of it and sits one universe above the
   types it holds. `Dyn::of` is injective. A type that holds a `Dyn` is
   *large*. Large types are logical only and are never generic arguments,
   so they never reach memory.

Accepting it authorizes the move with `std` re-exports, and the kernel and
elaboration work for small and large types. Each is a build PR, with the
Lean model first where Core's logic is affected. The owner decided the
substance on cards in the thread "Build the sequential machine model up to
Heap" (2026-12-19, 01:00Z to 04:07Z). Q3 in the issue is still open: how
RFC 0082's Heap keeps its stakes small. Nothing in this RFC has run, and its
litmus examples are its acceptance criteria.

## Motivation

Layer 1 of RFC 0082, written in `foundation`, starts like this:

```proverb
// foundation/memory/typed.prvb
use foundation::logical::{Nat, Dyn};

#[derive(Logical)]
pub struct Mem {
    bytes: foundation::bytes::Mem,     // layer 0
    records: Records,                  // one per location
}

#[derive(Logical)]
pub enum Slot { Empty, Holds(Dyn) }    // not Option<Dyn>: see below
```

Today `Nat` and `Option` exist only under `std`, and nothing can hold "the
logical part of a value of whatever type was stored here". A record field
of type `Snap<T>` fixes `T` for the whole memory. A user-visible `Any`
(RFC 0012) holds a trait value: it can be compared, but the value inside
cannot be recovered, and recovery is exactly what a load needs.

The obvious `Dyn` is inconsistent. If `Dyn` lived in the universe of the
types it holds, `Dyn::of` at the type `Dyn -> Prop` would inject a type's
predicates into the type itself, and Cantor's argument derives `false` from
that (`litmus/foundation/dyn-of-dyn.reject.prvb` is that case). Lean avoids
it by putting `Σ α : Type u, α` in `Type (u+1)` and making every definition
universe-polymorphic. Proverb's kernel fixes every generic parameter to the
first universe. This RFC takes Lean's levels but not its polymorphism: one
level up, used only inside `foundation`'s memory.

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

### Small and large types

```proverb
use foundation::logical::Dyn;

#[derive(Logical)]
struct Record { at: Nat, held: Dyn }            // large: fine as a logical type

logic fn none() -> Option<Dyn> { Option::None } // error[P0291]: large type as a generic argument
struct Tagged { n: u32, rec: Dyn }              // error[P0291]: a runtime type is never large
```

- **`logic.large`** defines size structurally, as Lean does. `Dyn` is
  large. A struct, enum or tuple with a large field is large, but its
  parameters' types do not count. A function type is large when its result
  is large, or when an argument is large and the result is not a
  proposition. Propositions and proofs are small, because propositions are
  impredicative. A runtime type is never large, so no value of a large type
  has a run-time representation.
- **`logic.dyn`**. `Dyn`, `Dyn::of` and `Dyn::of_inj` are declarations of
  the kernel's prelude, bound in `foundation` by language item as `List`
  and `Charter` are (`core.check.bound`). `Dyn` is the kernel's dependent
  pair over the first universe. The proof of `of_inj` is a kernel term,
  checked when the prelude is admitted: it projects both sides and casts
  along the equality of the first components, using `Eq.rec`'s reduction.
  Nothing about `Dyn` is assumed. A load gets its value back by `choose`
  from a proof that a record is `Dyn::of(v)` for a `v` of the load's type.
- **`logic.large.generic`**. A large type is never a generic argument,
  whether written or inferred. That covers `Self`, associated types, hole
  search, `exists` and `choose`, the equality lemmas, and trait-value
  bodies. A logical parameter of large type is allowed, as are `===` at a
  large type and membership in a marker class. Together with "a runtime
  type is never large", this keeps large values out of memory, whose
  operations are generic over the value's type.

In the kernel a small type is in `Sort 1` and a large one in `Sort 2`.
The Lean model already has a `PSigma` at level 2 (`Pointers.lean`). What is
new on both kernels is admitting inductive declarations in `Sort 2`.
Elaboration infers each declaration's level from its fields, and no
declaration has a universe parameter.

### What the Heap needs (Q3, open)

RFC 0082's `Corp` has one stake type. The Heap's stake has to record each
cell's value so that `reads` can say what a load returns. With cells of
every type, that stake holds `Dyn`, which makes it large, and then
`Share<HeapStake, ..>` would be a large generic argument. So, as RFC 0082
stands, `Grant`, `Box` and `Vec` could not be declared. Q3 holds the
options. The recommendation is that a Corp's Shares come in one charter per
value type (`CellStake<T>` for the Heap). Every charter, and so `Grant`,
stays small. A retype is then an exchange between two charters. A Lean
spike would check this before RFC 0082's `corp.trait` is amended. RFC
0082's `Snap<Mem<Self>>` in `books` becomes `Mem<Self>`, which is already
logical.

## Rules

| Rule | Examples |
|---|---|
| `mod.foundation.basics` | `litmus/foundation/basics-one-declaration.accept.prvb`, `litmus/foundation/basics-one-declaration-overlap.reject.prvb` |
| `logic.large` | `litmus/foundation/large-logical-struct.accept.prvb`, `litmus/foundation/large-value-stored.reject.prvb` |
| `logic.dyn` | `litmus/foundation/dyn-of-injective.accept.prvb`, `litmus/foundation/dyn-across-types.reject.prvb`, `litmus/foundation/dyn-of-dyn.reject.prvb` |
| `logic.large.generic` | `litmus/foundation/dyn-of-injective.accept.prvb`, `litmus/foundation/large-generic-argument.reject.prvb`, `litmus/foundation/large-inferred-argument.reject.prvb`, `litmus/foundation/large-self.reject.prvb`, `litmus/foundation/large-value-stored.reject.prvb`, `litmus/foundation/dyn-of-dyn.reject.prvb` |

One new code: P0291 (a large type where a small one is needed), planned.

## Rules revised when built

These rules keep their text until the build lands. Then each reads as
shown here.

| Rule | Revision |
|---|---|
| `mod.std` | Every package may also name `foundation`. |
| `mod.std.builtin` | The marker classes, the built-in logical types, `Ptr`, `size_of` and `align_of` are declared in `foundation` (in `foundation::marker`, `foundation::logical` and `foundation::mem`) and re-exported by `std` at their current paths. The primitive types stay in `std::prim`. "That module" for `mod.coherence` is the `foundation` one. |
| `mod.std.trusted` | "a function of `std`" reads "a function of `foundation` or `std`", and "outside `std`" reads "outside them". |
| `mod.std.pending` | Applies to `foundation` as to `std`. |
| `mod.prelude` | The "Declared in" column names `foundation` for moved names, and the prelude inside `foundation` is defined. |
| `core.check.bound` | "a readable declaration in `std`" and "only `std` declares language items" both read "`foundation` or `std`". `Dyn`, `Dyn::of` and `Dyn::of_inj` join the bound declarations. |
| `types.logical.snapshot` | "`std::logical` declares" reads "`foundation::logical` declares". |
| `logic.index.list` | "`std`'s `get`" reads "`foundation`'s `get`". |
| `life.rules` | The lifetime rules are trusted declarations of `foundation`. |
| `core.sound.trusted` | The trusted rules are those of `foundation` and `std`. `design/TRUST.md` names their new home and `Share` (its `Deed` entry is stale since PR 305). |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Each moved basic has one declaration with two paths. Runtime types never hold large logical fields. |
| Contracts, logic and proofs | A new size of logical type, large, one universe up. `Dyn::of_inj` is a theorem of the kernel prelude, not an axiom. Large types are never generic arguments, so `exists` over a large type is written `!forall .. !`. |
| Ownership and permissions | References, `Asset`, `Charter` and `Share` live in `foundation`. The root permissions stay in `std`. RFC 0082's Heap needs Q3. |
| Erasure and runtime behavior | None. `Dyn` and every large type are logical and erase. |
| Modules, compilation and caching | `foundation` is checked before `std`, per the decision `foundation-is-its-own-crate` (built as PR 300). Moving declarations changes `std`'s checked Core and the sysroot. |
| C interoperability | None. A runtime type is never large, so no C signature can carry a large value. |
| Diagnostics | P0291, planned. |
| Trust model and Lean model | The share rules' and the lifetime rules' trusted declarations move. `TRUST.md` says so. The Lean kernel gains `Sort 2` inductives and the `Dyn` lemma first, then the Rust kernel. |

## Alternatives

- **A trusted injectivity lemma over one fixed value type.** This is the
  Lean machine model's choice. It needs no universe work, but it is an
  assumption about memory, and the owner chose "no trusted memory lemmas"
  (2026-12-19 01:00Z). It is also Q3's second option.
- **Full universe polymorphism.** Every generic declaration takes a
  universe parameter, and `Option<Dyn>` works. This is the most general
  option, as in Lean. It touches every generic declaration in Core, both
  kernels and elaboration. It would widen this RFC later, since it only
  removes the limit of `logic.large.generic`. On its own it does not fix
  Q3: a Heap stake of `Dyn` would still put `Grant` a level up, and storing
  a `Box` would then need memory a level higher again.
- **Step-indexing (Iris).** Iris breaks the same circularity with a
  "later" modality. That is a different logic and a research project for
  Proverb.
- **Keep the basics in `std`, with `foundation` as a module of `std`.**
  The owner rejected this (2026-12-19 01:00Z).

## Prior art

- Rust's `core` and `std`. `std` re-exports `core`'s items at the same
  paths, so `core::option::Option` and `std::option::Option` are one type,
  and `core` has no prelude of `std`'s.
- Lean 4. `Sigma` and `PSigma` live one universe above their components,
  and `Sigma.mk.inj` gives injectivity (heterogeneously, then `eq_of_heq`).
  Universe levels of inductives come from their fields, and propositions
  are impredicative.
- Iris. `gen_heap` keeps a heap of one fixed value type, and higher-order
  ghost state is step-indexed.

## Unresolved questions

- Q1 (which basics move), Q2 (the spelling of `Dyn`'s operations) and Q3
  (how the Heap keeps its stakes small; blocks RFC 0082's Heap and every
  step after it) are in
  [issues/foundation-basics.md](../../issues/foundation-basics.md), with
  recommendations.
- Build order. The move needs only Q1. The rest needs Q3.
  1. Move the basics with `std` re-exports: the Lean reference first, then
     the resolver, sysroot and std. Verified by `lean-compare resolve` and
     `types` and by the moved litmus.
  2. Lean kernel: `Sort 2` inductives, and `Dyn` with `of_inj` proved.
  3. The Rust kernel, then elaboration's size inference and P0291.
     Verified by this RFC's litmus and the kernel litmus.
  4. Q3's spike in the Lean model, then RFC 0082's layer 1 in
     `foundation`.
