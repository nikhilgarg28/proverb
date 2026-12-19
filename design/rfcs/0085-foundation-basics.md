# RFC 0085: The basics in `foundation`, and large logical types

- **Status:** draft
- **Issue:** issues/foundation-basics.md
- **Supersedes:** none

## Summary

RFC 0082 puts typed memory, Corps and places in a crate below `std`
called `foundation`. Written in Proverb logic, that crate needs two things
the language does not give it today:

1. **The basics.** `Option`, `Nat`, `Snap`, the marker classes and the share
   rules are declared in `std` (or by the specification "in `std`"), and
   `foundation` cannot import from the crate above it. This RFC declares
   them in `foundation`. `std` re-exports them at their current paths, so
   every `std::` path keeps working and names the same declaration.
2. **A type that holds a value of any type.** A ghost record holds the
   logical part of whatever was stored at a location. This RFC adds `Dyn`,
   a type paired with a value of it, one universe above the types it holds,
   with an injective `Dyn::of`. A type that holds a `Dyn` is *large*. Large
   types are never generic arguments, and so they are never stored in
   memory.

Accepting it authorizes the move, with `std` re-exports, and the kernel and
elaboration work for small and large types. Each is a build PR with the
Lean model first, where Core's logic is affected. The owner has decided the
substance on cards in the thread "Build the sequential machine model up to
Heap" (2026-12-19: 01:00Z, 02:25Z, 02:27Z, 02:42Z, 04:07Z). Nothing in this
RFC has run. The litmus examples are its acceptance criteria.

## Motivation

Layer 1 of RFC 0082, written in `foundation`, starts like this:

```proverb
// foundation/memory/typed.prvb
use foundation::logical::{Nat, Snap, Dyn};
use foundation::option::Option;

pub struct Mem {
    bytes: foundation::bytes::Mem,     // layer 0
    records: Records,                  // one per location
}

pub enum Record { Empty, Holds(Dyn) }  // not Option<Dyn>: see below
```

Today `Nat`, `Snap` and `Option` exist only under `std`, and nothing can
hold "the logical part of a value of whatever type was stored here". A
record field of type `Snap<T>` fixes `T` for the whole memory. A
user-visible `Any` (RFC 0012) holds a trait value: it can be compared, but
the value inside cannot be recovered, and recovery is exactly what a load
needs.

The obvious `Dyn` is inconsistent. If `Dyn` lived in the same universe as
the types it holds, `Dyn::of` at the type `Dyn -> Prop` would inject a
type's predicates into the type itself, and Cantor's argument derives
`false` from that. Lean avoids this by putting `Σ α : Type u, α` in
`Type (u+1)` and making every definition universe-polymorphic. Proverb's
kernel fixes every generic parameter to the first universe. This RFC takes
Lean's level structure but not its polymorphism: one level up, used only
where it is needed.

## Design

### Basics in `foundation`

```proverb
use foundation::option::Option as Base;
use std::option::Option;

fn pick(o: Base<u32>) -> Option<u32> { o }   // one declaration, two paths
```

`mod.foundation.basics` lists what moves:

| From | To | Items |
|---|---|---|
| `std::marker` | `foundation::marker` | `Copy`, `Discard`, `Logical`, `Closed`, `Phantom`, `Drop` |
| `std::logical` | `foundation::logical` | `Nat`, `Int`, `Seq`, `Set`, `Prop`, `Snap`, `Held`, `List`, `ModelOf`, `PartialEquiv`, `Equiv` |
| `std::option` | `foundation::option` | `Option` and its implementations |
| `std::cmp` | `foundation::cmp` | `PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Ordering` |
| `std::perm` | `foundation::perm` | `Charter`, `Asset`, `Share` and the share rules |

The `cmp` and `perm` rows go beyond the owner's list. They are Q1 in the
issue: `Option`'s comparison implementations need the `cmp` traits, and
RFC 0082's Corps are built on `Share`. The root permissions (`Abort`,
`Heap`, `Globals`) stay in `std`. RFC 0082 makes the root `Heap` std's
Corp.

Each `std` module keeps a `pub use` of what left it. Re-exports preserve
identity (`mod.coherence`), so an `impl` written through either path is
the same implementation. Two such `impl`s overlap
(`litmus/foundation/basics-one-declaration-overlap.reject.prvb`). Language
items may now be declared in `foundation`, and `core.check.bound`'s "only
`std` declares language items" reads "only `foundation` and `std`". The
share rules stay trusted declarations, now in `foundation`
(`mod.std.trusted` gains `foundation`). The prelude is unchanged.

### Small and large types

```proverb
use foundation::logical::Dyn;

#[derive(Logical)]
struct Record { at: Nat, held: Dyn }            // large: fine as a type

logic fn none() -> Option<Dyn> { Option::None } // error[P0291]: large type as a generic argument
```

- **`logic.large`.** `Dyn` is large. A type that names a large type is
  large. Every other type is small, as every type is today.
- **`logic.dyn`.** `Dyn::of(v)` takes `v: T` with `T` small. The lemma
  `Dyn::of_inj` gives `a === b` from `Dyn::of(a) === Dyn::of(b)` at one
  type. It is proved in `foundation` from the kernel's dependent pair
  (`PSigma`) and proof irrelevance, so nothing about it is trusted. Nothing
  compares or recovers a type. A load gets its value back through the
  permission that names the type it was made at.
- **`logic.large.generic`.** A large type is never a generic argument,
  written or inferred (P0291). Because `store<T>`, `alloc<T>` and their
  kin are generic, no large value reaches memory
  (`litmus/foundation/large-value-stored.reject.prvb`). Memory and ghost
  records are large, as are a Corp's books where they mention them.
  `foundation` declares the non-generic containers it needs, such as
  `Record` above and a record map.

In the kernel a small type is in `Sort 1` and a large one in `Sort 2`.
`Dyn` is `PSigma (fun (T : Sort 1) => T)`. Elaboration infers each type's
size from its fields: a declaration is checked once, at the level it
needs, and no declaration has a universe parameter. Lean's universe
polymorphism would let `Option<Dyn>` work. It is a larger change to every
generic declaration in Core, and it can come later without changing
anything this RFC accepts (see Alternatives).

## Rules

| Rule | Examples |
|---|---|
| `mod.foundation.basics` | `litmus/foundation/basics-one-declaration.accept.prvb`, `litmus/foundation/basics-one-declaration-overlap.reject.prvb` |
| `logic.large` | `litmus/foundation/large-logical-struct.accept.prvb`, `litmus/foundation/large-generic-argument.reject.prvb` |
| `logic.dyn` | `litmus/foundation/dyn-of-injective.accept.prvb`, `litmus/foundation/dyn-across-types.reject.prvb` |
| `logic.large.generic` | `litmus/foundation/dyn-of-injective.accept.prvb`, `litmus/foundation/large-generic-argument.reject.prvb`, `litmus/foundation/large-value-stored.reject.prvb` |

One new code: P0291 (a large type as a generic argument), planned.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Each moved basic has one declaration with two paths. `mod.std.builtin` names `foundation` as the declaring crate when built; its `std` paths stay. |
| Contracts, logic and proofs | A new kind of logical type, large, one universe up. `Dyn::of_inj` is a lemma, not an axiom. Large types are never generic arguments. Nothing else about the logic changes. |
| Ownership and permissions | `Share`, `Charter` and `Asset` live in `foundation`. The root permissions stay in `std`. |
| Erasure and runtime behavior | None: `Dyn` and every large type are logical and erase. |
| Modules, compilation and caching | `foundation` is checked before `std`, as `mod.std` already orders them (RFC 0082 step 1c). Moving declarations changes `std`'s checked Core and the sysroot. |
| C interoperability | None. |
| Diagnostics | P0291, planned. |
| Trust model and Lean model | The share rules' trusted declarations move with `Share`. `TRUST.md` names their new home. The Lean kernel gains `Sort 2` declarations and the `Dyn` lemma first, then the Rust kernel. |

## Alternatives

- **A trusted injectivity lemma over one fixed value type** (the Lean
  machine model's choice). It needs no universe work, but it is an
  assumption about memory, and the owner chose "no trusted memory lemmas"
  (2026-12-19 01:00Z).
- **Full universe polymorphism.** Every generic declaration takes a
  universe parameter, and `Option<Dyn>` works. This is the most general
  option, as in Lean, but it touches every generic declaration in Core, both
  kernels and elaboration. It can widen this RFC later, since it only
  removes the limit `logic.large.generic` imposes. The limit that a value
  mentioning memory cannot be stored in memory stays under any
  consistent design.
- **Step-indexing (Iris).** Iris breaks the same circularity with a
  "later" modality. That is a different logic and a research project for
  Proverb.
- **Keep the basics in `std`, with `foundation` as a module of `std`.**
  The owner rejected this (2026-12-19 01:00Z).

## Prior art

- Rust's `core` and `std`: `std` re-exports `core`'s items at the same
  paths, and `core::option::Option` and `std::option::Option` are one
  type.
- Lean 4: `Sigma` and `PSigma` live one universe above their components,
  and `Sigma.mk.inj` gives injectivity (heterogeneously, then
  `eq_of_heq`).
- Iris: `gen_heap` keeps a heap of one fixed value type, and higher-order
  ghost state is step-indexed.

## Unresolved questions

- Q1 (which basics move) and Q2 (spelling of `Dyn`'s operations) are in
  [issues/foundation-basics.md](../../issues/foundation-basics.md).
  Recommendations are given there.
- Build order:
  1. Move the basics with `std` re-exports. Lean reference first, then the
     resolver, sysroot and std, verified by `lean-compare resolve` and
     `types` and by the moved litmus.
  2. Lean kernel: `Sort 2` declarations and `Dyn` with `of_inj` proved.
  3. Rust kernel, then elaboration's size inference and P0291, verified by
     this RFC's litmus and the kernel litmus.
  4. Layer 1 of RFC 0082 in `foundation`.
