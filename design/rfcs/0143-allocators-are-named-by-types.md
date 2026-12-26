# RFC 0143: C allocators are named by types

- **Status:** accepted
- **Issue:** issues/c-allocators-by-type.md
- **Supersedes:** none

## Summary

The origin of a block, which says whose `free` takes it back, is named by a
type: `AllocId::of<Mimalloc>()`. It replaces the number in
`AllocId::named(7)` (RFC 0090, `env.fresh`), because two packages that pick
the same number could free each other's memory.

Running out of memory is always a value. `Vec::push` and `Box::new` return a
`Result`, over every allocator, and `or_abort()` is the one way to end the
program instead. This changes `mem.alloc.failure`.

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

### Running out of memory

Today `Vec::push` and `Box::new` end the program when memory runs out and exist
for `Malloc` alone, and `try_push` and `Box::try_new_in` return a `Result`. So
the short name is the dangerous one, and code over any allocator has only the
long one. Both short names now return a `Result`, and the `try_` names go away:

```
impl<T: ?Discard, A: ?Discard + Allocator> Vec<T, A> {
    pub fn push(&mut self, x: T) -> (r: Result<(), T>) needs(&Heap, alloc: &mut A) ..;
}

v.push(40).or_abort();       // needs(&Abort)

match v.push(40) {
    Ok(_) => ..,
    Err(x) => ..,            // the value comes back
}
```

`Result::or_abort` exists. It needs `&Abort`, and says at the call that the
program may end there. `unwrap` would be the wrong word: in `std` it needs a
proof that the result is `Ok`.

`Box::new(x)` takes its allocator from the type that is wanted, as `Vec::new()`
does: `let b: Box<u32, Malloc> = Box::new(5).or_abort();`. If nothing says it,
the call is an error (`gen.infer.known`).

A statement `v.push(40);` that ignores the result is accepted today, for an
element type that may be discarded. RFC 0146 is to make a statement that
ignores a value an error.

## Rules

| Rule | Examples |
|---|---|
| `mem.alloc.origin` | `litmus/allocator/id-of-libc.accept.prvb`, `litmus/allocator/id-of-two-types.reject.prvb`, `litmus/allocator/id-of-other-crates-type.reject.prvb`, `litmus/allocator/id-of-primitive.reject.prvb` |
| `mem.alloc.failure` | `litmus/mem-containers/push-or-abort.accept.prvb`, `litmus/mem-containers/or-abort-without-abort.reject.prvb`, `litmus/mem-containers/push-gives-the-value-back.accept.prvb`, `litmus/mem-containers/box-new-any-allocator.accept.prvb` |

Decided examples change in two ways, and what each shows is unchanged. Four
write `AllocId::of` in place of `AllocId::named`. Those that push or make a box
write `.or_abort()`, or the new name in place of a `try_` one.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `AllocId::named` goes away. `push` and `Box::new` return a `Result`; `try_push` and `try_new_in` go away. |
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

**A second function for each, such as `push_abort`.** Every function that can
run out of memory would need a twin. `or_abort` serves them all.

**Keep `push` ending the program.** Its signature asks for `&Abort`, so a caller's
signature says it, but the call itself does not.

## Prior art

Rust's `TypeId` gives each type a unique key in the same way, and its rule for
trait implementations asks that a crate own the type or the trait. In Rust an
allocator that a block goes back to is the type parameter of `Box` or `Vec`,
and `dealloc` trusts its caller to give the right one. Rust's `Vec::push` ends the
program when memory runs out, and the version that returns a `Result` has the
longer name.

## Unresolved questions

None. The owner chose names by type on 2026-12-25 20:57Z, accepted this RFC at
21:36Z, and at 21:37Z and 21:43Z chose that `push` returns a `Result`, with
`or_abort` for the rest.

The build changes `foundation::corp`, `std::alloc`, `std::mem`, `std::vec`, `std::boxed` and
the check behind `P0290`, and runs the examples above.
