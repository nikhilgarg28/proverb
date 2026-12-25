# RFC 0137: The permissions that a program starts with are `Copy`

- **Status:** draft
- **Issue:** issues/copy-permissions.md
- **Supersedes:** none

## Summary

```
fn check(x: u32) needs(Abort) { assert(x < 9); }     // today: needs(&Abort)
```

`Abort`, `Heap` and `Globals` become `Copy`, and functions take them by value.
Today they are lent by `&` from `main` down. A program may declare a permission
of its own `Copy` too.

One general rule is needed with it: a call that takes a `Copy` permission by
value may copy one that its caller only borrows, as an argument between
parentheses can be copied today. With that rule every program that uses
`&Abort` still checks, so signatures can change one at a time.

This changes RFC 0003 and RFC 0080 (D24), both accepted, where these permissions
are never `Copy` and are lent by `&`. Accepting this RFC authorizes the build.
Nothing is built on `main`. A local trial compiler has the change; what ran on it
is under Unresolved questions.

## Motivation

`main` lists the permissions that it starts with and lends them down. A thread
doesn't fit that:

```
fn start(doc: Doc) -> Thread<usize> needs(&Spawn, &Heap) {
    spawn([doc, &Heap] || index(doc))     // the thread may outlive `start`
}
```

`&Heap` ends when `start` returns, and the thread may still be running. Then
either `spawn` has a rule of its own for such permissions, or the type of the
handle says what is lent, `Thread<k, usize>`, and so does each struct that holds
one. For `&doc` that is worth it, because it stops the owner from changing `doc`
while the thread reads it. For `Heap` it protects nothing: all it says is that
the program may allocate.

A closure that is stored has the same trouble. It can't hold `&Abort`, since a
value holds no borrows, so `Map` has to be lent it at each call of `next`.

By value, both are ordinary:

```
fn start(doc: Doc) -> Thread<usize> needs(Spawn, Heap) {
    spawn([doc, Heap] || index(doc))      // a copy
}
```

(`Spawn` and `Thread` belong to the design of threads, RFC 0134, which is not
written yet. They are here as the reason, and this RFC doesn't define them.)

## Design

**What is `Copy`.** A permission type is `Copy` when its declaration says so and
its fields are. A permission should say so only if what it states stays true for
the whole run and nobody has to be its only holder. "This program may abort" is
like that. "`k` is alive" is not: it ends with the `using` block, which takes the
only `Alive<k>` back. With a copy, this would check:

```
let saved;
using buf.lend() as r { saved = (r, Alive<k>); }      // if `Alive` were `Copy`
free(buf);
saved.0.get()                                          // reads freed memory
```

**Where they come from.** As today, only from the list of `main`, or of a test.
A copy needs an original, so a program whose `main` doesn't list `Abort` has none
anywhere, in any thread.

**How they are passed.** By value, in `std` and in new code. `needs(&Abort)` stays
legal and means the same, since whoever borrows one can copy it. It is what an
implementation writes for a trait whose entry is `&Self::Needs`.

**Lookup.** `needs(Abort)` is found by its type, as before, and now also in a
value held by `&` or `&mut`. Today `f(a)` copies out of `a: &Abort`, while
`f() # (a)` and `f()` are refused. That difference between entries and arguments
goes, for every `Copy` type.

### What is lost

A value can carry a permission without the signature naming it:

```
#[derive(Copy)]
struct Db { rows: u32, abort: Abort }

fn find(db: Db) -> u32                    // may abort
```

Today a struct may hold `Abort` too, and `find` compiles and aborts. But there is
one `Abort`, so whoever stores it gives it up, and in practice nobody does. With
copies it is easy. To know that a function can't abort, a reader has to look at
the types of its arguments and not only at its `needs`. That is the same for every
permission that is kept in a field.

Owning an `Abort` also stops proving that nobody else can abort. No rule and no
function of `std` relies on that today: each use of the three is by `&`, except in
what `main` lists and in `start`, which makes them.

## Rules

| Rule | Examples |
|---|---|
| `perm.copy` | `litmus-packages/copy-permissions/own-permission.accept.json`, `litmus-packages/copy-permissions/move-only-field.reject.json`, `litmus-packages/copy-permissions/alive-is-not-copy.reject.json` |
| `perm.root.copy` | `litmus-packages/copy-permissions/used-twice.accept.json`, `litmus-packages/copy-permissions/every-root.accept.json`, `litmus-packages/copy-permissions/kept-in-a-copy-struct.accept.json`, `litmus-packages/copy-permissions/stored-closure.accept.json`, `litmus-packages/copy-permissions/main-without-root.reject.json`, `litmus-packages/copy-permissions/gives-without-taking.reject.json` |
| `trust.import.roots` | `litmus-packages/copy-permissions/import-takes-root.accept.json`, `litmus-packages/copy-permissions/call-import-without-root.reject.json` |
| `fn.contract.find.copy` | `litmus-packages/copy-permissions/found-through-a-borrow.accept.json`, `litmus-packages/copy-permissions/written-through-a-borrow.accept.json`, `litmus-packages/copy-permissions/through-an-associated-type.accept.json`, `litmus-packages/copy-permissions/move-only-through-a-borrow.reject.json` |

[Chapter 137](../../spec/137-proposed-copy-permissions.md) lists how the
existing rules read afterwards. Their text is changed by the build. No existing
example changes its outcome.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `std`'s signatures take the roots by value. A bound `T: Copy` now accepts them. |
| Contracts, logic and proofs | One more way to satisfy an entry, `fn.contract.find.copy`. The proofs that entries carry are copied today already. |
| Ownership and permissions | The three roots stop being move-only. Everything about `Share`, `Alive<k>` and memory stays as it is. |
| Erasure and runtime behavior | None: a copy of a permission has no bytes. |
| Modules, compilation and caching | No new work. Elaboration asks once per looked-up entry by value whether its type is `Copy`. |
| C interoperability | An import that ends the process may take `Abort` either way. Under RFC 0115, not accepted, a C caller lends a root to an exported function for the call. The function could then keep a copy in what it returns, and use it in a later call. For these three that is harmless in the sense above, but the header no longer shows it. |
| Diagnostics | No new one. P0224 is given in fewer cases. |
| Trust model and Lean model | Nothing new is trusted. In the model, `std`'s `Abort` is declared `Copy` and the primitive `abort` takes it by value. |
| RFC 0123 (accepted) | `[Abort]` in a closure's list is a copy that the closure owns, so the closure can be stored. |
| RFC 0133 (draft) | A stored closure that aborts or allocates no longer needs anything lent at each call. One that reads through a `Ref` still needs `&Alive<k>`. |
| RFC 0090, RFC 0128 (accepted, not merged) | `System` takes `Heap`, and `acquire` takes `Globals`. An allocator is still lent as `&mut A`: it is not a root. |
| Later roots | A root that a later RFC adds says whether it is `Copy`. For the right to start threads the owner has the name `Spawn` in mind, and it would be. |

## Alternatives

- **Keep them lent by `&`.** Starting a thread then needs a rule of its own, or
  the handle's type names each loan. A struct that holds a handle has to repeat it.
- **`Clone` in place of `Copy`.** An explicit `heap.clone()` before a thread
  starts. It loses the same guarantee, costs a line, and leaves two forms: lent in
  signatures, owned in threads. An explicit copy is worth its line when copying
  costs something, and this costs nothing.
- **`Copy`, but not allowed in a field.** `find` above could not hide its `Abort`.
  But a closure and a thread's job are structs with fields, so the rule would
  forbid what this RFC is for.
- **No permission in a new thread's list, all roots granted to each thread.** A
  function without `Abort` could then start a thread that aborts the process.

## Prior art

Rust has no such permissions: any function may allocate or panic. Tokens of size
zero that are `Copy` are common in its embedded libraries, for instance
[`CriticalSection`](https://docs.rs/critical-section/latest/critical_section/struct.CriticalSection.html),
which is `Copy` and says for a lifetime that interrupts are off.

## Unresolved questions

Whether to accept, in [copy-permissions](../../issues/copy-permissions.md). It
blocks how threads get their permissions. Accepting is recommended.

What has been run, on 2026-12-25, on a trial compiler that is `main` of that day
with four changes: the three declarations, the signatures of `std`, the lookup, and
how `main` and `abort` are given their values.

- `std` builds for its four targets.
- Of the examples in the repository, 109 use one of these permissions, `abort` or
  `assert`. All 109 give the same result as on `main`, with their source unchanged.
- The same 109 with each `&Abort`, `&Heap` and `&Globals` written by value: 107
  give the same result. One implements a trait whose entry is `&Self::N`, and has
  to keep the borrow. The other asks whether `main` may borrow a root, which it
  then doesn't.
- The 15 examples of this RFC give their stated outcome. On `main`, 7 of the 9
  accepted ones are refused.

It was not tried on the pull requests that add `Box`, `Vec` and `static mut`, and no
part of the Lean model was changed.

Implementation, after the pull request that adds `Box` and `Vec` (463): the Lean
model first (`Abort` is `Copy`, `abort` takes it by value), then the lookup, the
checker's signature of `abort` and the entry of `main`, then `std`, and last the
examples and tests that write `&Abort`. Verification: the examples above, the
comparisons with the Lean model, and `xtask bench`.
