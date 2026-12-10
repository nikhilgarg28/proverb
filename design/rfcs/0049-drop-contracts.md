# RFC 0049: `drop` with a contract

- **Status:** draft
- **Issue:** issues/drop-needs-and-gives.md
- **Supersedes:** none

## Summary

`Drop::drop` gets a contract. `Drop` gains three associated permission
types: `Needs`, borrowed shared; `NeedsMut`, borrowed mutably; and
`Gives`, what `drop` gives. An implicit drop is checked as the call it
is, so a value is dropped only where its `drop`'s needs are in scope.

Accepting it would change the meaning of `Discard` (a type that implements
`Drop` is no longer `Discard` unless its `drop` needs and gives nothing),
replace `types.class.discard.fields` with a three-way rule, and allow
`Drop` in a derive list. It adds no new kind of declaration: an
associated permission type borrowed by a method is `gen.trait.perm`, as
`Iterator` and `Allocator` use it today. It keeps RFC 0003's decision
that no container implements `Drop`.

An earlier draft of this RFC also proposed *needs lists*, a new trait
member that named a list of borrowed permissions with mixed modes. The
owner cut it on 2026-12-10 as not worth a language feature. It is
recorded under Alternatives with what it would have bought.

This is a specification proposal. Nothing here has been run: every
example is a paper example. It depends on RFC 0003 (accepted) for
`Fungible`, lookup by type and roots.

## Motivation

`drop` today has no contract: `trait Drop { fn drop(&mut self); }`. Since
RFC 0003 a signature says what a function may do to the world, and `drop`
is the one function that is called without being written. Three programs
show what that costs.

A file handle. Closing it is an operation of a host root. With no `needs`
on `drop`, either the handle is linear and every path closes it by hand, or
its `drop` does file I/O that no signature shows:

```
fn save(path: &str, bytes: &[u8]) -> Result<(), IoError> needs(&Fs, &Abort) {
    let f = File::create(path)?;
    f.write_all(bytes)?;          // early return: f must be closed here too
    f.close();
    Ok(())
}
```

A value that borrows. A Rust iterator held through the bridge (RFC 0016
draft) reads through its borrows in its destructor, so it must be dropped
while they are alive. Nothing can say so.

A guard. Releasing a lock should give back the permission the lock
protects. A `drop` that gives nothing cannot. The owner also plans an
asynchronous drop, whose `drop` must borrow the permission to suspend.

## Design

```
trait Drop {
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives);
}

impl Drop for File {
    type Needs = (Fs, Abort);
    type NeedsMut = ();
    type Gives = ();
    fn drop(&mut self) needs(&Fs, &Abort) { close_fd(self.fd) }
}

fn save(path: &str, bytes: &[u8]) -> Result<(), IoError> needs(&Fs, &Abort) {
    let f = File::create(path)?;
    f.write_all(bytes)?;          // f is dropped on this path
    Ok(())                        // and on this one
}

fn sneaky(f: File) {}             // rejected: f is dropped here and its drop needs &Fs
```

- **Two modes, two types.** A mode is not part of a type in Proverb, so
  one associated type cannot say "this shared, that mutably". `Needs` is
  borrowed `&` and may be a tuple, which `perm.tuple` lets a caller
  satisfy from separate permissions. `NeedsMut` is borrowed `&mut` as one
  place (`perm.tuple.mut`), so in practice it is one permission or `()`.
  Whether a `&mut` tuple of permissions may be assembled from its parts
  is decision N3; this RFC does not need it.
- **An implicit drop is a call.** Elaboration already inserts a drop at the
  end of a scope, on overwrite, for a temporary and on each early exit.
  Each is checked as a call written there. In the core it is an ordinary
  call with its permissions passed, so the core checker gains no rule.
- **What `drop` gives enters scope at the drop.** It is unnamed there. To
  name it, call `std::mem::drop(x)` and bind the result. A linear
  permission given by an implicit drop must then be consumed, by the
  ordinary rule. `Gives` is declared `?Discard`, so in generic code
  `T::Gives` must be consumed, as any associated type so marked
  (`gen.assoc.discard`); a bound `T: Drop<Gives = ()>` leaves nothing to
  consume. A function's parameters and locals are dropped before its
  `gives` block is checked, so what a guard's drop gives can be what the
  function gives.
- **`drop` is not called by name.** `x.drop()` would leave `x` to be
  dropped again. `std::mem::drop(x)` takes the value and lets it go, with
  `needs(&T::Needs, &mut T::NeedsMut) gives(T::Gives)`.
- **Three cases where there were two.**

  | A value of the type | When | In generic code |
  |---|---|---|
  | may be dropped anywhere (`Discard`) | no `Drop`, or `Drop` that needs and gives nothing | the default bound |
  | may be dropped where its needs are met | `Drop` with a `Needs`, `NeedsMut` or `Gives` other than `()` | `T: ?Discard + Drop`, with `needs(&T::Needs, &mut T::NeedsMut)` |
  | must be consumed (linear) | declared `!Discard`, or not `Discard` and no `Drop` | `T: ?Discard` |

  Every `Discard` type satisfies the bound `Drop` with all three types
  `()`, through its own implementation or one the compiler supplies, so
  the middle row's code accepts all of the first row's types too. A
  tuple, an array or a closure has no declaration to say what it is: it
  is `Discard` when every component is, and otherwise linear. A
  `(File, File)` is taken apart before its parts are dropped.
- **Nothing is inferred from fields.** This keeps
  `types.class.discard.fields`: a type with a field that is not `Discard`
  says what it is. It declares `!Discard`, writes `impl Drop`, or derives
  `Drop`, and the derive writes the types out:

  ```
  #[derive(Drop)]
  enum Option<T: ?Discard> { Some(T), None }
  // impl<T: ?Discard + Drop<NeedsMut = (), Gives = ()>> Drop for Option<T> {
  //     type Needs = T::Needs; type NeedsMut = (); type Gives = (); ..
  // }
  ```

  So adding a private `File` field to a type cannot silently change what
  dropping it needs. A derived `drop` borrows nothing mutably and gives
  nothing, so a field whose drop does either rejects the derive; such a
  type writes its `drop`. The reason is `perm.tuple.mut`: two fields'
  `NeedsMut` cannot be combined into one borrow (N3).
- **A written `drop` covers its fields.** Fields left at the end of the
  body are dropped there, each as a call, from what the body holds. An
  implementation that does not borrow what a field's drop needs is
  rejected at the end of its body.
- **The bound rule relaxes.** `Box<T: ?Discard>` must hold a linear value,
  and dropping a box drops its `T`, so its implementation is
  `impl<T: ?Discard + Drop> Drop for Box<T>`. The core-conformance build
  added a check that a `drop` function's type parameters carry exactly the
  bounds the type declares (note R1g of `witness-table-dictionaries`, for
  owner review). This RFC asks for one addition to "exactly": a `Drop`
  bound on a parameter the type marks `?Discard`. Rust needs the strict
  rule because an implementation that applies to some instances would
  silently not run for the others. Here the others are linear.
- **A borrowing value is dropped while its lifetime is alive.** `Needs`
  may hold `Alive(k)`. A value of such a type that is still held when
  `Alive(k)` is gone cannot be dropped, and the error says so.
- **Containers.** `mem.alloc.heap` (RFC 0003) says no container implements
  `Drop`: it is ended by a call that takes the allocator. An allocator is
  a runtime value, and `drop` takes none, so this RFC does not change
  that (N1).

## Rules

The proposed text is [chapter 49](../../spec/49-proposed-drop-contracts.md).
All 21 cases are paper examples. 17 parse today and 4 await an associated-type equality in a bound (`Drop<Gives = ()>`), and none has been checked for its verdict.
`values.drop.before-gives` only permits, so it has no rejected case of its own.

| Rule | Examples |
|---|---|
| `values.drop.contract` | `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/mut-need-held.accept.json`, `litmus-packages/drop-contracts/impl-omits-gives.reject.json` |
| `values.drop.call` | `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/mut-need-held.accept.json`, `litmus-packages/drop-contracts/guard-gives.accept.json`, `litmus-packages/drop-contracts/need-not-held.reject.json`, `litmus-packages/drop-contracts/mut-need-shared-held.reject.json`, `litmus-packages/drop-contracts/lifetime-ended.reject.json`, `litmus-packages/drop-contracts/generic-gives-abandoned.reject.json` |
| `values.drop.before-gives` | `litmus-packages/drop-contracts/guard-gives.accept.json` |
| `values.drop.discard` | `litmus-packages/drop-contracts/empty-drop-is-discard.accept.json`, `litmus-packages/drop-contracts/discard-meets-drop-bound.accept.json`, `litmus-packages/drop-contracts/file-as-discard-argument.reject.json`, `litmus-packages/drop-contracts/tuple-of-file.reject.json` |
| `values.drop.fields` | `litmus-packages/drop-contracts/written-drop-covers-field.accept.json`, `litmus-packages/drop-contracts/field-not-declared.reject.json`, `litmus-packages/drop-contracts/written-drop-misses-field.reject.json` |
| `values.drop.derive` | `litmus-packages/drop-contracts/derived-option.accept.json`, `litmus-packages/drop-contracts/derive-linear-gives.reject.json`, `litmus-packages/drop-contracts/derive-field-needs-mut.reject.json` |
| `values.drop.param` | `litmus-packages/drop-contracts/generic-drop-bound.accept.json`, `litmus-packages/drop-contracts/generic-without-needs.reject.json`, `litmus-packages/drop-contracts/conditional-impl-linear.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Drop` gains three associated types. `Discard` is redefined by `values.drop.discard`. `Drop` may be derived. The compiler supplies `Drop` for every `Discard` type that writes none, a second exception to `gen.impl.no-blanket`. A trait value (RFC 0012, not accepted) hides its type, so its type would have to bound what the hidden type's `drop` needs; that belongs to RFC 0012's review |
| Contracts, logic and proofs | None new. A drop's needs are found by type as RFC 0003 finds any entry. What an implicit drop gives is in scope unnamed; naming it takes an explicit `drop` call, so every fact stays nameable |
| Ownership and permissions | `perm.tuple` and `perm.tuple.mut` are unchanged |
| Erasure and runtime behavior | None at run time. The three types are permissions and erase. A drop is the call it was |
| Modules, compilation and caching | The three types are part of an implementation's signature. The lookup at an inserted drop is the lookup at a call |
| C interoperability | None directly. An `extern fn` definition still has no `needs` block, so a value whose drop needs something cannot go out of scope in one |
| Diagnostics | One new error: a value is dropped where a need of its `drop` is not in scope. It names the value, the drop point and the need, and where the permission was given away if it was. It is raised by elaboration, where drops are inserted |
| Trust model and Lean model | No new trust. The Lean model gains the three-way `Discard` rule; `drop` is checked as a call with the judgement it has |

## Alternatives

- **Keep `drop` without a contract.** Types whose cleanup touches a root
  stay linear with a `close` method. Sound, and the reason RFC 0003 left
  containers that way, but every early exit closes by hand.
- **Needs lists** (the earlier draft, commit `4cd6029e` of this pull
  request). A trait member `needs Needs;`, defined per implementation as
  `needs Needs = (&Fs, &mut Journal);` and written bare as one entry of a
  `needs` block. Over two associated types it bought three things: one
  member where there are two; several `&mut` permissions; and merging
  when lists are combined, so that an adapter over two parts that both
  borrow one permission, or one shared and one mutably, could still be
  called. It cost a new member kind, a new item kind, eight rules and a
  notion of list equality, and it could hold nothing by value. The owner
  judged that not worth it. The third point is the reason to return to
  it: with two types, `type NeedsMut = (A::NeedsMut, B::NeedsMut)` cannot
  be satisfied at all (N3), and even with N3 it asks for two permissions
  where both are the same.
- **One `Needs`, shared only.** The form `Iterator` has. A `drop` that
  must mutate a permission, such as one that appends to a journal or
  suspends, could not be written.
- **A structural `Drop` whose needs are the union of the fields'.** Less
  to write, but a private field would change a type's public requirements
  with no declaration saying so. The owner chose the explicit form.
- **Defaults for associated types**, so that an implementation writes only
  the types it uses. The language has none today. It would shorten every
  implementation here and is a separate proposal (N4).

## Prior art

- Rust's `Drop::drop(&mut self)` takes nothing else. Types that need a
  context to clean up either store it (an allocator inside `Vec<T, A>`) or
  expose an explicit `close`. Its async-drop work is still unstable.
- Linear types with explicit destruction (Austral, and Rust's proposed
  linear types) make the caller pass what cleanup needs. This RFC keeps
  the implicit call and checks it.
- `gen.trait.perm` is the existing Proverb form it uses, and RFC 0015's
  draft already paired `Needs` with `NeedsMut`.

## Unresolved questions

The owner's choices are in
[drop-needs-and-gives](../../issues/drop-needs-and-gives.md): N1
(containers stay as RFC 0003 left them), N2 (the relaxed bound rule), N3
(assembling a `&mut` tuple of permissions, deferred) and N4 (defaults for
associated types, deferred). Each says what it blocks.

Not decided by this RFC, and to be settled before it is accepted or
listed as out of scope by the owner:

- A static whose type's `drop` has needs. Statics are not dropped today,
  so nothing changes, but a value moved out of one is.
- A closure that captures a value whose `drop` has needs. By
  `values.drop.discard` the closure is linear. Whether a closure should
  instead get a derived `Drop` is open.
- Drop order against permission locals. Locals are dropped newest first.
  A permission bound after the value that needs it is still in scope at
  the value's drop only if permissions are not "dropped" in that order.
  The chapter assumes a `Discard` permission stays usable to the end of
  its scope.
- Destructuring a value of a type that implements `Drop` only for some
  instances.
- A `Discard` permission given by an implicit drop goes unused without a
  word. That is the ordinary rule for `Discard`, but here the giver is a
  call nobody wrote. A lint is possible.

Implementation sequence after acceptance, each step in the Lean model
first: `Drop`'s contract and the check at inserted drops; the three-way
`Discard` rule; `derive(Drop)`. Verification is by the package cases
here, by differential tests of the model against the compiler, and by
weakening each rule to see its rejected case pass.

An adversarial review was done on 2026-12-10 by a separate agent, on the
earlier draft that included needs lists. It reported fifteen findings;
the issue's log lists them and what was done with each. Its findings on
`drop` are answered in this text. This rewrite, which replaces the list
by two associated types, has not been reviewed afresh, so the RFC is
`draft` again until it has. The review was a
reading, with no model and no implementation behind it.
