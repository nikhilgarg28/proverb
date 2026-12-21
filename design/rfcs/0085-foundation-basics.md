# RFC 0085: The basics in `foundation`

- **Status:** draft
- **Issue:** issues/foundation-basics.md
- **Supersedes:** none

## Summary

RFC 0082 puts typed memory, Corps and places in a crate below `std`
called `foundation`. Written in Proverb logic, that crate depends on basic declarations.

`Option`, `Nat`, `Snap`, `Ptr` and the
marker classes are declared in `std`, or by the specification "in
`std`", and `foundation` cannot import from the crate above it. This
RFC declares them in `foundation`. `std` re-exports them at their current
paths, so every `std::` path keeps working and names the same
declaration.

## Motivation

The machine library must be usable without importing its clients in the standard library. Moving the existing declarations also preserves coherence across both paths.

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
| `std::ops` | `foundation::ops` | `unreachable`, used by `List.get` and `Option` |
| `std::mem` | `foundation::mem` | `Ptr`, `size_of`, `align_of` |

The following move with the declarations they serve:

- every implementation of a moved trait for a moved type, including the
  generated ones for `()` and tuples;
- the implementations of `PartialEquiv` and `Equiv` for `bool`;
- the language items `asset`, `charter`, `cmp.eq`, `cmp.partial_eq`, `drop`, `fungible`,
  `int.to_bits`, `int.to_nat`, `list`, `list.get`, `list.len`, `logic.equiv`,
  `logic.partial_equiv`, `logic.pow`, `model`, `option` and `unreachable`.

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

## Rules

| Rule | Examples |
|---|---|
| `mod.foundation.basics` | `litmus/foundation/basics-one-declaration.accept.prvb`, `litmus/foundation/basics-one-declaration-overlap.reject.prvb` |

## Rules revised when built

These rules keep their text until the build lands. Then each reads as
shown here.

| Rule | Revision |
|---|---|
| `mod.std` | Every package other than `foundation` may name `std`. Reserve `foundation` for the lower library. |
| `pkg.crate.dependencies` | A normalized dependency alias cannot shadow `foundation`. |
| `mod.dependency.visibility` | Ordinary packages have implicit public dependencies on both libraries. Only `foundation` is implicit for `std`. Neither is implicit for `foundation`. |
| `mod.dependency.exposure` | Follow those public edges for both libraries, including `std` re-exports of `foundation` declarations. `foundation` cannot expose `std`. |
| `mod.std.builtin` | The marker classes, the built-in logical types, `Ptr`, `size_of` and `align_of` are declared in `foundation` (in `foundation::marker`, `foundation::logical` and `foundation::mem`). `std` re-exports them at their current paths. The primitive types stay in `std::prim`. "That module" for `mod.coherence` is the `foundation` one. |
| `mod.std.trusted` | "a function of `std`" reads "a function of `foundation` or `std`", and "outside `std`" reads "outside them". |
| `mod.std.pending` | Applies to `foundation` as to `std`. |
| `mod.prelude` | The "Declared in" column names `foundation` for moved names, and the prelude inside `foundation` is defined. |
| `core.check.bound` | "a readable declaration in `std`" and "only `std` declares language items" both allow either library. Only declarations in these two libraries may be bound. |
| `types.logical.snapshot` | "`std::logical` declares" reads "`foundation::logical` declares". |
| `logic.index.list` | "`std`'s `get`" reads "`foundation`'s `get`". |

## Interactions

This proposal preserves existing declaration identities. It introduces no
storage marker classes, inferred bounds, universal encoding, or kernel axioms.
The next memory change needs a separate review of typed claims under
`mach.model`, `corp.trait` and `place.trait`. See the
[claim design review](../../issues/typed-claim-interpretation.md).

## Alternatives

Keeping these declarations in std would make foundation depend on its own
client. Duplicating them would make an Option crossing that boundary
require conversion and give the two types separate implementations.

## Prior art

Rust's core and std share declarations through re-exports. Proverb also
uses the same identity for coherence and logical equality.

## Unresolved questions

The scope of the move follows the owner's minimum list. The representation
of memory is tracked separately. The narrower draft awaits review.
