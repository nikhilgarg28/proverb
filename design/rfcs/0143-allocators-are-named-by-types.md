# RFC 0143: C allocators are named by types

- **Status:** draft
- **Issue:** issues/c-allocators-by-type.md
- **Supersedes:** none

## Summary

The origin of a block, which says whose `free` takes it back, is named by a
type: `AllocId::of<Mimalloc>()`. It replaces the number in
`AllocId::named(7)` (RFC 0090, `env.fresh`), because two packages that pick
the same number could free each other's memory.

As a separate choice, `Vec::push` works over every allocator, not over
`Malloc` alone. This changes `mem.alloc.failure`.

A trial of both in the compiler and `std` checks, and the examples below give
the results that they state. The trial is not part of this change.

## Motivation

Two packages, each correct by itself:

```
// package mimalloc
const MI: AllocId = AllocId::named(7);
trusted "mi_free: .." fn mi_free<a: Loc>(p: Ptr<c_void>, f: Fresh<a, 64, 16, MI>) ..;

// package pool
const POOL: AllocId = AllocId::named(7);
trusted "pool_get: .." fn pool_get() -> (a: Loc, p: Ptr<c_void>, f: Fresh<a, 64, 16, POOL>) ..;
```

`MI` and `POOL` are the same value, so a block of `pool_get` is accepted by
`mi_free`, and both heaps are corrupted. Neither author wrote anything false,
and neither can see the other's number.

## Design

```
pub struct Mimalloc {}
pub const MI: AllocId = AllocId::of<Mimalloc>();
```

The compiler already gives each type a key that no other type has
(`typeid`, `logic.typeid`). `AllocId` holds that key in place of a number.

A C declaration that takes a `Fresh` already has to name its origin with a
constant. The type in that constant must now be a struct or an enum of the
constant's own crate. Otherwise two packages could both write
`AllocId::of<u32>()`, or name an allocator of their own by `Malloc`.

A package that binds another function of the same C library uses the public
constant. A program that calls C's `free` itself writes `SYS`, which is
`AllocId::of<Malloc>()`:

```
use std::alloc::SYS;

use "stdlib.h" {
    trusted "free(3): takes back a block that malloc gave"
    fn free<a: Loc>(p: Ptr<c_void>, f: Fresh<a, 64, 16, SYS>) needs(@(p.loc() === a));
}
```

The bytes of a `MemBlock` keep an origin that no C function takes. It is
named by a private type of `std`.

### `push` over every allocator

`mem.alloc.failure` lets only a type bound to the system allocator end the
program when memory runs out. `Vec::push` therefore exists for
`Vec<T, Malloc>`, and code over any allocator has only `try_push`. The reason
for the rule was that running out must not end a program silently. `push` asks
for `&Abort`, so its signature, and that of each caller, already says it.

```
impl<T: ?Discard, A: ?Discard + Allocator> Vec<T, A> {
    pub fn push(&mut self, x: T) needs(&Heap, &Abort, alloc: &mut A) ..;
}
```

`Box::new(x)` stays with `Malloc`. In `let b = Box::new(x);` nothing could say
another allocator, so a general one would make each such line an error
(`gen.infer.known`). `Box::try_new_in` takes any allocator.

## Rules

| Rule | Examples |
|---|---|
| `mem.alloc.origin` | `litmus/allocator/id-of-libc.accept.prvb`, `litmus/allocator/id-of-two-types.reject.prvb`, `litmus/allocator/id-of-other-crates-type.reject.prvb`, `litmus/allocator/id-of-primitive.reject.prvb` |
| `mem.alloc.abort` | `litmus/mem-containers/push-over-any-allocator.accept.prvb`, `litmus/mem-containers/push-without-abort.reject.prvb` |

Four examples of RFC 0090 write `AllocId::of` in place of `AllocId::named`.
What each shows is unchanged.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `AllocId::named` goes away. `push` moves to the general `impl` of `Vec`. |
| Contracts, logic and proofs | Two origins of different types are not equal, by `typeid`. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None: an `AllocId` is logical. |
| Modules, compilation and caching | The check reads the constant's initializer, as today, and the crate that declares the type. |
| C interoperability | A binding of a C allocator declares a type for it. Allocators written in Proverb keep their own ledger and are not affected. |
| Diagnostics | `P0290` gains the case of a type that the crate does not declare. |
| Trust model and Lean model | Less is trusted: that two numbers differ was an unstated assumption. No new trusted declaration. |

## Alternatives

**Keep numbers and add a registry.** Packages from different authors have no
common registry, and a mistake would be silent.

**Let the constant itself be the name,** so that each declaration is a new
origin. Two constants with equal initializers would then differ, which no other
constant does.

**Allow any type in `AllocId::of`.** The accident comes back for primitive
types and for the types of `std`.

**Keep `push` with `Malloc`.** Each library over any allocator would write its
own `push` from `try_push` and `abort`.

## Prior art

Rust's `TypeId` gives each type a unique key in the same way, and its rule for
trait implementations asks that a crate own the type or the trait. In Rust an
allocator that a block goes back to is the type parameter of `Box` or `Vec`,
and `dealloc` trusts its caller to give the right one.

## Unresolved questions

Whether `push` works over every allocator is the owner's to choose, in
`issues/c-allocators-by-type.md`. The recommendation is yes. An independent
review of this text is still to be made.

The build changes `foundation::corp`, `std::alloc`, `std::mem`, `std::vec` and
the check behind `P0290`, and runs the examples above.
