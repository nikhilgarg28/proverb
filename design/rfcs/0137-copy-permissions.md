# RFC 0137: The permissions that a program starts with are `Copy`

- **Status:** proposed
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
parentheses can be copied today. With it, a caller that lists `&Abort` can call a
function that has changed to `Abort`, so signatures can change one at a time. Only a
call that writes the permission out, `f() # (&a)`, changes together with `f`.

This changes three accepted RFCs: 0003, where these permissions are never `Copy` and
are lent by `&`, 0080 (D24), and 0004, where no `Copy` type has a permission inside.
RFC 0082 lends `&Heap` and `&Abort` in the signatures it shows. Accepting this RFC authorizes the build.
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
value holds no borrows, so `Map` has to be lent it at each call of `next`. The draft
RFC 0133 looks for a way to store such closures. If it finds one, this second reason
is weaker, and the one about threads stays.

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
anywhere, in any thread. One hole in this is open on `main` today and has to be closed
first: `std::perm::start`, which makes the three for the host, can be called by any
program ([start-makes-root-permissions](../../issues/start-makes-root-permissions.md)).

**How they are passed.** By value, in `std` and in new code. `needs(&Abort)` stays
legal and means the same, since whoever borrows one can copy it. It is what an
implementation writes for a trait whose entry is `&Self::Needs`.

**Lookup.** `needs(Abort)` is found by its type, as before, and now also in a
value held by `&` or `&mut`. Take a permission `Audit` that a program declares `Copy`,
which it can today. With `a: &Audit` and `fn f(x: Audit)`, the call `f(a)` copies it.
With `fn f() needs(Audit)`, both `f()` and `f() # (a)` are refused. That difference
between entries and arguments goes, for every `Copy` type.

A borrowed value is taken only where no owned one fits, so a call that finds its
permission today finds the same one. A copy takes nothing, so the place it came from
still serves the call's other entries, in any order: `needs(Abort, &I::Needs)` works
where `I::Needs` is `Abort` as well.

### What is lost

**A loan of one of the three no longer ends.** Today `needs(&Abort)` lets a function
abort until it returns. Afterwards it may keep a copy:

```
struct Plugin { abort: Abort }

fn init() -> Plugin needs(a: &Abort) { Plugin { abort: a } }   // refused today
fn later(p: Plugin)                                            // may abort
```

This also holds for signatures that nobody changes. No way remains to lend one of them
for a single call. A program that wants that declares a permission of its own that is
not `Copy`, and lends it.

**More functions can abort without saying so in `needs`.** RFC 0003 calls what a
function can get at its *reach*: its `needs`, but also the fields of its arguments, the
closures it is passed, and `static mut` storage if it has `Globals`. This is so today,
and a struct with an `Abort` field compiles and can be used to abort. But there is one
`Abort`, so whoever stores it gives it up, and in practice nobody does. With copies it
is easy. What a signature alone guarantees stays as in RFC 0003: a function whose
parameters hold no permission, take no closure and grant no storage can do what its
`needs` lists and nothing more.

**Owning an `Abort` stops proving that nobody else can abort.** No rule and no
function of `std` relies on that: each use of the three is by `&`, except in what
`main` lists and in `start`.

## Rules

| Rule | Examples |
|---|---|
| `perm.copy` | `litmus-packages/copy-permissions/own-permission.accept.json`, `litmus-packages/copy-permissions/move-only-field.reject.json`, `litmus-packages/copy-permissions/alive-is-not-copy.reject.json` |
| `perm.root.copy` | `litmus-packages/copy-permissions/used-twice.accept.json`, `litmus-packages/copy-permissions/every-root.accept.json`, `litmus-packages/copy-permissions/kept-in-a-copy-struct.accept.json`, `litmus-packages/copy-permissions/stored-closure.accept.json`, `litmus-packages/copy-permissions/kept-after-the-loan.accept.json`, `litmus-packages/copy-permissions/main-without-root.reject.json`, `litmus-packages/copy-permissions/gives-without-taking.reject.json`, `litmus-packages/copy-permissions/calls-start.reject.json` |
| `trust.import.roots` | `litmus-packages/copy-permissions/import-takes-root.accept.json`. Nothing checks what the rule says, which the author of a trusted declaration asserts. `litmus-packages/copy-permissions/call-import-without-root.reject.json` shows what a caller needs |
| `fn.contract.find.copy` | `litmus-packages/copy-permissions/found-through-a-borrow.accept.json`, `litmus-packages/copy-permissions/written-through-a-borrow.accept.json`, `litmus-packages/copy-permissions/through-an-associated-type.accept.json`, `litmus-packages/copy-permissions/copied-then-lent.accept.json`, `litmus-packages/copy-permissions/lent-then-copied.accept.json`, `litmus-packages/copy-permissions/given-from-a-borrow.accept.json`, `litmus-packages/copy-permissions/listed-by-a-closure.accept.json`, `litmus-packages/copy-permissions/move-only-through-a-borrow.reject.json` |

[Chapter 137](../../spec/137-proposed-copy-permissions.md) lists how the
existing rules read afterwards. Their text is changed by the build. No existing
example changes its outcome.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `std`'s signatures take the roots by value. A bound `T: Copy` now accepts them, and generic code may then copy a `T` that it finds as an entry. |
| Contracts, logic and proofs | One more way to satisfy an entry, `fn.contract.find.copy`, in `needs`, in `gives`, and in the list of a closure. The proofs that entries carry are copied today already. |
| Ownership and permissions | The three roots stop being move-only. Everything about `Share`, `Alive<k>` and memory stays as it is. |
| Erasure and runtime behavior | None: a copy of a permission has no bytes. |
| Modules, compilation and caching | No new work. Elaboration asks once per looked-up entry by value whether its type is `Copy`. |
| C interoperability | An import that ends the process may take `Abort` either way. Under RFC 0115, not accepted, an exported function has to borrow its roots, `needs(&Abort)`, so that spelling stays there. The function could keep a copy in what it returns and use it in a later call, which the header would not show. |
| Diagnostics | No new one. P0224 is given in fewer cases. |
| Trust model and Lean model | Nothing new is trusted. `trusted.roots` reads "nothing else creates one, except as a copy". In the model, `std`'s `Abort` is declared `Copy` and the primitive `abort` takes it by value. |
| RFC 0123 (accepted) | `[Abort]` in a closure's list is a copy that the closure owns, so the closure can be stored. |
| RFC 0133 (draft) | A stored closure that aborts or allocates no longer needs anything lent at each call. One that reads through a `Ref` still needs `&Alive<k>`. |
| RFC 0090, RFC 0128 (accepted, not merged) | `System` takes `Heap`, and `acquire` takes `Globals`. An allocator is still lent as `&mut A`: it is not a root. |
| Later roots | A root that a later RFC adds says whether it is `Copy`. For the right to start threads the owner has the name `Spawn` in mind, and it would be. |

## Alternatives

- **Keep them lent by `&`.** Starting a thread then needs a rule of its own, or
  the handle's type names each loan. A struct that holds a handle has to repeat it.
- **`Copy`, with signatures left at `&Abort`.** Threads and stored closures work, by
  listing `Abort`, and no signature changes. But `&` would then promise a loan that the
  callee can keep. By value, the signature says what happens. Both spellings remain
  legal in any case, because entries of traits and exports to C keep `&`.
- **`Clone` in place of `Copy`.** An explicit `heap.clone()` before a thread
  starts. It loses the same guarantee, costs a line, and leaves two forms: lent in
  signatures, owned in threads. An explicit copy is worth its line when copying
  costs something, and this costs nothing.
- **`Copy`, but not allowed in a field.** `Plugin` above could not keep an `Abort`.
  But a closure and a thread's job are structs with fields, so the rule would
  forbid what this RFC is for.
- **No permission in a new thread's list, all roots granted to each thread.** A
  function without `Abort` could then start a thread that aborts the process.

- **An allocator that holds its `Heap`.** RFC 0003 turned down a `System` that owns
  `Heap`, because there is one `Heap` and two threads could then not both allocate.
  With copies that reason goes. A function that allocates would then no longer say
  so in its signature, so this RFC keeps `needs(Heap)`.

## Prior art

[Austral](https://github.com/austral/austral) gives `main` a `RootCapability`, from
which others are made, and all of them are linear: a function that wants to pass one on
twice borrows it or gets it back. That is close to what Proverb has now. Rust has no
such permissions, and any function may allocate or panic. Its embedded libraries have
`Copy` tokens of size zero, such as
[`CriticalSection`](https://github.com/rust-embedded/critical-section), which says that
interrupts are off. That one ends, so its type has a lifetime. The three roots do not
end and need none.

## Unresolved questions

Whether to accept, in [copy-permissions](../../issues/copy-permissions.md). It
blocks how threads get their permissions. Accepting is recommended.

What has been run, on 2026-12-25, on a trial compiler that is `main` of that day
with four changes: the three declarations, the signatures of `std`, the lookup, and
how `main` and `abort` are given their values.

- `std` builds for its four targets.
- The files in `litmus/` and the packages in `litmus-packages/` whose text names one
  of the three, `abort!` or `assert` number 109. All give the same result as on `main`,
  with their source unchanged. None of them writes a borrowed root after `#`, except
  one that is rejected.
- The same 109 with each `&Abort`, `&Heap` and `&Globals` written by value: 107
  give the same result. One implements a trait whose entry is `&Self::N`, and has
  to keep the borrow. The other asks whether `main` may borrow a root, which it
  then doesn't.
- Of the 21 examples of this RFC, 19 give their stated outcome. `calls-start` is still
  accepted (see above), and `listed-by-a-closure` needs RFC 0123, whose lists by type
  are not built. On `main`, 13 of the 14 accepted ones are refused.

It was not tried on the pull requests that add `Box`, `Vec` and `static mut`, and no
part of the Lean model was changed. A separate review tried about 80 programs of its own
on the trial and found none that broke memory safety. The trial still refuses a call
that takes one root both by value and by `&mut`.

Implementation, after the pull request that adds `Box` and `Vec` (463): the Lean
model first (`Abort` is `Copy`, `abort` takes it by value), then `start`, the lookup, the
checker's signature of `abort` and the entry of `main`, then `std`, and last the
examples and tests that write `&Abort`. Verification: the examples above, the
comparisons with the Lean model, and `xtask bench`.
