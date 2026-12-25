# 137. Proposed: permissions that can be copied (RFC 0137)

**Every rule in this chapter is proposed by
[RFC 0137](../design/rfcs/0137-copy-permissions.md). None binds until the
owner accepts it.** The build then moves them to chapters 8 and 18.

r[perm.copy]
A permission type is `Copy` if its declaration says so,
`#[derive(Phantom, Copy)]`, and each of its fields is `Copy`. Using a value of
it by value then leaves the original in place, as for any `Copy` type. A
permission type whose declaration does not say `Copy` is move-only, or linear
if declared `!Discard`, as before. `Share`, `Alive<k>` and the permissions over
memory are not `Copy`.

Two things have to be true of a permission before its author can safely make it
`Copy`. What it says stays true for as long as the program runs, because
nothing can take a copy back. And no code relies on being its only holder. The
compiler cannot check either: the module that declares a permission is trusted
for what the permission means (`perm.struct`).

| Permission | Why it is `Copy`, or not |
|---|---|
| `Abort`, `Heap`, `Globals` | `Copy`: "this program may do this" is true for the whole run |
| `Alive<k>` | Not: it stops being true at the end of a `using` block, which takes the only one back |
| A `Grant` or `Share` over memory | Not: its holder may write, because nobody else holds it |

r[perm.root.copy]
`Abort`, `Heap` and `Globals` are `Copy`. A copy of a root permission is one
that was given: copies, and the ones that `fn.entry.roots` grants, are the only
root permissions that exist. So a program whose `main` lists no `Abort` has
none anywhere, and cannot call the function of `std` that makes them for the host. `abort`, `assert`, `acquire` and every other function of `std`
that needs a root takes it by value, `needs(Abort)`. In an implementation of a
trait whose entry is `&Self::Needs`, or another associated type, the entry stays
a borrow, as in the trait.

r[fn.contract.find.copy]
An entry that is taken by value, and whose type is `Copy`, is also satisfied by a
value that is held only by `&` or `&mut`, which is then copied. This holds for an
entry of a call's `needs`, for one of `gives` where a function returns, and for one
that a closure lists by its type (`fn.capture.by-type`). It holds for a value that is
found by its type and for one written after `#`, as it does for an argument between
the parentheses. An entry by value whose type is not `Copy` needs a value that is
owned.

A borrowed value is taken only if no owned one is eligible. Within each of the two
groups `fn.contract.find.choice` decides. A copy leaves its place as free for the
other entries as it was, whichever comes first in the signature. A tuple of
permissions is put together from its components only for an entry by `&`, as before
(`perm.tuple`).

```
fn stop_if(bad: bool) needs(Abort) { if bad { abort!() } }
fn old(bad: bool) needs(&Abort) { stop_if(bad) }        // accept: a copy
fn keep() needs(&Abort) gives(Abort) {}                 // accept: a copy
fn both() needs(Abort, &Abort) {}                       // accept a call with one `Abort`
fn spend() needs(Once) {}                               // `Once` is not `Copy`
fn lent() needs(&Once) { spend() }                      // reject
```

## Existing rules this chapter would revise

| Rule | Revision |
|---|---|
| `types.class.copy` | "All its fields must be `Copy` and none may be a permission" becomes "All its fields must be `Copy`" |
| `types.class.perms` | "A permission is move-only or linear, never `Copy`" becomes "A permission is move-only, unless its declaration says that it is `Copy` or `!Discard`" |
| `perm.value` | "It is never `Copy`: it is move-only, or linear if declared `!Discard`" becomes "It is move-only, unless its declaration says that it is `Copy` or `!Discard`". That a permission may be used at most once holds for those that are not `Copy` |
| `perm.root` | "It is never `Copy`, it is `Discard`, it is borrowed by `&`, and it may be a field" becomes "It is `Copy`, and it may be a field" |
| `fn.entry.roots` | "A root permission comes to exist in no other way" becomes "A root permission comes to exist in no other way, except as a copy of one" |
| `ops.abort.authority` | `fn abort() -> ! needs(Abort)`, and `assert` needs `Abort` |
| `core.check.abort` | `abort` takes a value of the type `Abort`, not a borrow. As a primitive of `std` (RFC 0080, D24) its signature is `abort(Abort) -> !` |
| `fn.contract.find`, `fn.contract.find.choice` | Eligibility for an entry by value, and what an earlier entry leaves free, are as `fn.contract.find.copy` says |
| `fn.contract.modes` | "Unmarked is consumed" becomes "unmarked is consumed, or copied if its type is `Copy`" |
| `core.ctx`, `core.ctx.own`, `core.entry.held` | That a permission is used at most once, has exactly one home, and is not duplicated holds for those that are not `Copy`. One that is `Copy` is a plain value. An opaque entry `held T` may be copied where a bound says `T: Copy` |
| The grammar of statements in chapter 13 | `abort &k` becomes `abort k` |
| `trust.import.roots` | "Unless its `needs` block borrows that root" becomes "unless its `needs` block lists that root", by value or borrowed |
| `trust.import.roots.give` | "Unless its `needs` block takes that root by value" becomes "unless its `needs` block lists that root", by value or borrowed |
| `static.mut.globals`, `static.mut.acquire` | `acquire` needs `Globals` |
| `mem.alloc.sys`, `mem.alloc.failure` | The trusted declaration of the allocating function needs `Heap`; `or_abort` needs `Abort` |
| `test.termination`, `builtin.assert` | `report` has `needs(Abort)`; the diagnostic needs no root beyond `Abort` |
| The definitions of *plain* and *Copy* in chapter 13 | A permission declared `Copy` is both |

In [TRUST.md](../design/TRUST.md), `trusted.roots` says that nothing else creates a
root, "except as a copy of one", and `assumed.c-contracts` speaks of a root that the
`needs` block "does not list".

In chapters 18 and 93, a signature of `std` that says `&Abort`, `&Heap` or
`&Globals` says `Abort`, `Heap` or `Globals`.
