# RFC 0139: Allocators are named, with no global one

- **Status:** accepted
- **Issue:** issues/allocators-feed-the-heap.md
- **Supersedes:** none

## Summary

This replaces the allocator that a program names, `Global`, of RFC 0082
(D168) and RFC 0090.

`std` has one general allocator, `Malloc`, the C library's. It replaces both
`System` and `Global`. Its name needs no import, as `Vec` and `Box` need none.
There is no allocator of the whole program, and no item that picks one. A
program that wants another allocator names it in its types, such as
`Vec<u32, Mimalloc>` from the package `mimalloc`.

A new rule, `gen.infer.known`, says what already had to hold: every type in
runtime code is known when its function has been read. Without a default
allocator, `Vec::new()` alone no longer says its type, so this needs an error
of its own.

## Motivation

RFC 0090 had `System`, the C library's allocator, and `Global`, which stood
for the allocator that the program picks. Nothing could pick one yet, so
`Global` was always `System`. Two names for one allocator cost a wrapper
whose blocks need a proof before they are known to be `System`'s.

Since types of `std` have no default generic argument, every `Vec` and `Box`
names its allocator. A name that says which allocator it is tells a reader
more than one that says it is the program's. `Global` was also one letter from
`Globals`, the permission to use static memory, which every file knows too.

## Design

```
use std::perm::{Abort, Heap};

fn main() needs(Heap, Abort) {
    let mut v: Vec<u32, Malloc> = Vec::new();
    v.push(7);
    v.clear();
    v.deinit();
}
```

`Malloc` is what `System` was: a block it hands out goes back to C's `free`.
It is ambient (`fn.contract.ambient`), as `Global` was, so a call that needs
`&mut Malloc` finds one without the caller holding it. `push`, `Box::new` and
the other methods that abort when memory runs out exist over `Malloc`.

Library code should accept any allocator:

```
fn total<A: ?Discard + Allocator>(v: &Vec<u32, A>) -> usize { v.len() }
```

A type that leaves its allocator out is an error (`P0201`), whose help shows
this general form first. A call whose type nothing says is an error too
(`P0334`, `gen.infer.known`):

```
let mut v = Vec::new();
let _pushed = v.try_push(40u32);   // says `T`, and not which allocator
```

A stated type, an argument or a later use in the same function is enough.

`Mimalloc` and `Jemalloc` are packages outside `std`, one for each library
they link. Each is an ordinary implementation of `Allocator` over trusted C
declarations. This RFC does not fix their contents.

## Rules

| Rule | Examples |
|---|---|
| `mem.alloc.malloc` | `litmus/allocator/malloc-needs-no-import.accept.prvb`, `litmus/allocator/no-global-allocator.reject.prvb` |
| `mem.containers.allocator` | `litmus/gen-infer/allocator-from-stated-type.accept.prvb`, `litmus/mem-containers/vec-without-allocator.reject.prvb` |
| `gen.infer.known` | `litmus/gen-infer/allocator-from-later-call.accept.prvb`, `litmus/gen-infer/none-then-some.accept.prvb`, `litmus/gen-infer/allocator-nothing-says.reject.prvb`, `litmus/gen-infer/unused-parameter-of-call.reject.prvb`, `litmus/gen-infer/none-alone.reject.prvb` |

`mod.prelude` gains the name `Malloc`. The examples of RFC 0090 and of the
chapters before it now name `Malloc`; what each shows is unchanged.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Global` and `System` go away. Two libraries that name different allocators have different types, and a signature shows it. |
| Contracts, logic and proofs | `Malloc::id()` is `Issuer::Direct(SYS)`. The step from `Global`'s identity to `System`'s is gone. A type argument of a logic call is still read from the proofs given (`logic.call.infer`). |
| Ownership and permissions | None. `Malloc` is `Fungible` and ambient, as `Global` was. |
| Erasure and runtime behavior | One call less in a build that does not inline. |
| Modules, compilation and caching | `Malloc` joins the names every file knows. A file's own `Malloc` hides it (`mod.prelude`). |
| C interoperability | `SYS` keeps its name: it says that a block belongs to C's `free`. |
| Diagnostics | `P0334` replaces a message that called these programs unsupported. |
| Trust model and Lean model | No new trusted declaration. The Lean reference resolver gains the name. |

## Alternatives

**Keep `Global`, or call it `GlobalAlloc`, and let a program pick what it is.**
A program could then change every container at once without touching a
library. Libraries that take any allocator give the same freedom, and the
choice stays in the types. An item that picks one would also have to be
settled before any library is checked.

**Keep a default argument.** `Vec<T>` would be shorter, and people would write
functions over it that refuse every other allocator.

## Prior art

Rust has a `Global` allocator, a `#[global_allocator]` item, and
`Vec<T, A = Global>`; most Rust libraries accept only `Vec<T>`. Zig has no
global allocator, and passes one to each call.

## Unresolved questions

None that blocks the build. The packages `mimalloc` and `jemalloc` come after
it. A shorter way to write `A: ?Discard + Allocator` is not decided.
