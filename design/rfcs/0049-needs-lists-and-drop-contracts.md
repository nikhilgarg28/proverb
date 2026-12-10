# RFC 0049: Needs lists, and `drop` with a contract

- **Status:** draft
- **Issue:** issues/drop-needs-and-gives.md
- **Supersedes:** none

## Summary

Two changes, the first in service of the second.

1. A *needs list* is a named list of borrowed permissions and proofs. A
   trait declares one as a member (`needs Needs;`), each implementation
   defines it (`needs Needs = (&Fs, &mut Journal);`), and a `needs` block
   names it bare, as one entry (`needs(Self::Needs)`). A module may also
   declare one as an item, which gives a name to a set of permissions that
   are needed together.
2. `Drop::drop` gets a contract. `Drop` has a needs list and a type for
   what `drop` gives. An implicit drop is checked as the call it is, so a
   value is dropped only where its `drop`'s needs are in scope.

Accepting it would change the meaning of `Discard` (a type that implements
`Drop` is no longer `Discard` unless its `drop` needs and gives nothing),
replace `types.class.discard.fields` with a three-way rule, allow `Drop` in
a derive list, and revise four rules that today state a borrowed permission
through an associated type (`gen.trait.perm`, `gen.std.iter`,
`fn.closure.move.needs`, `mem.alloc.heap`). It keeps RFC 0003's decision
that no container implements `Drop`.

This is a specification proposal. Nothing here has been run: every example
is a paper example whose source does not parse yet. It depends on RFC 0003
(accepted) for `Fungible`, lookup by type and roots. Its notes on the core
depend on RFC 0024 (tuples of places), which is proposed.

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
protects. A `drop` that gives nothing cannot.

Stating what `drop` borrows needs a way for a trait to leave a set of
borrowed permissions to each implementation. Today that is an associated
type borrowed in one fixed mode, `type Needs` with `needs(&Needs)`. It
cannot mix modes: RFC 0015's draft needed `Needs` and `NeedsMut` side by
side, and `perm.tuple.mut` forbids assembling a `&mut` tuple from separate
permissions. A mode is not part of a type in Proverb, so no associated
type can carry it. A needs list can, because it is a piece of a `needs`
block and not a type.

## Design

### Needs lists

```
trait Sink {
    needs Needs;
    fn put(&mut self, b: u8) needs(Needs);
}

impl Sink for Log {
    needs Needs = (&Fs, &mut Journal);
    fn put(&mut self, b: u8) needs(&Fs, &mut Journal) { .. }
}

fn fill<S: Sink>(s: &mut S, n: u32) needs(S::Needs) {
    put_n(s, n);                  // passes S::Needs on, as often as it likes
}

fn main() needs(Fs, Abort) {
    let mut j: Journal = Journal::new();
    let mut log = Log::open("a.log");
    fill(&mut log, 3);            // finds &Fs and &mut j, each by its type
}
```

- **What a list holds.** Borrowed permissions, each `&` or `&mut`, proofs,
  and other lists. Every type in it is logical and `Fungible`, which is
  what a `needs` block already requires, so the word `needs` on the member
  states the bound and nothing more is written.
- **No permission by value.** A generic function forwards an abstract list
  to several calls. Borrowed entries are back with the caller after each
  call (`fn.contract.modes`), so that is sound. A consumed entry would
  make an abstract list usable once, and every generic caller would have
  to assume so. A permission that a method consumes or gives stays an
  associated type, as `Scope`'s `Deed<k>` is. This narrows what was
  discussed with the owner, who agreed to "`&`, `&mut` or by value"; it is
  decision N1 in the issue.
- **Written bare, one entry.** `needs(Self::Needs, &Abort)`. No `..`: the
  list is not spliced into the block. It is one entry and one `#` position
  whatever it holds, so the shape of a call in generic code does not
  depend on the implementation. This follows the owner's 2026-12-06
  decision that a tuple requirement counts as one argument and a `()`
  entry keeps its position (`fn.contract.unit`).
- **Found entry by entry.** Where the list is known, each entry is found
  by its type in its mode, as `perm.tuple` does today for a shared tuple.
  Two `&mut` entries of one type need two permissions.
- **Forwarded whole.** Where the list is abstract, only the same list in
  the caller's own `needs` block discharges it.
- **As an item.** `pub needs HostIo = (&Fs, &Net, &Clock);` names a set of
  permissions, and `needs(HostIo)` asks for all of them. RFC 0019 leaves a
  function that touches the whole host with eleven roots to list; this is
  the bundle.

A needs list is not a type. It cannot be a field, a parameter's type or a
generic argument, and `&(A, B)` keeps its meaning. Whether a function may
take a needs list as a generic parameter, and whether a function type may
carry one, are left out (N3).

### `drop` with a contract

```
trait Drop {
    needs Needs;
    type Gives: ?Discard + Fungible;
    fn drop(&mut self) needs(Needs) gives(Gives);
}

impl Drop for File {
    needs Needs = (&Fs, &Abort);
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

- **An implicit drop is a call.** Elaboration already inserts a drop at the
  end of a scope, on overwrite, for a temporary and on each early exit.
  Each is checked as a call written there. In the core it is an ordinary
  call with its permissions passed, so the core checker gains no rule.
- **What `drop` gives enters scope at the drop.** It is unnamed there. To
  name it, call `std::mem::drop(x)` and bind the result. A linear
  permission given by an implicit drop must then be consumed, by the
  ordinary rule.
- **Three cases where there were two.**

  | A value of the type | When | In generic code |
  |---|---|---|
  | may be dropped anywhere (`Discard`) | no `Drop`, or `Drop` that needs and gives nothing | the default bound |
  | may be dropped where its needs are met | `Drop` with a nonempty `Needs` or a `Gives` other than `()` | `T: ?Discard + Drop`, with `needs(T::Needs)` |
  | must be consumed (linear) | declared `!Discard`, or not `Discard` and no `Drop` | `T: ?Discard` |

  Every `Discard` type satisfies the bound `Drop` with an empty list, so
  the middle row's code accepts all of the first row's types too.
- **Nothing is inferred from fields.** This keeps
  `types.class.discard.fields`: a type with a field that is not `Discard`
  says what it is. It declares `!Discard`, writes `impl Drop`, or derives
  `Drop`, and the derive writes out the list:

  ```
  #[derive(Drop)]
  enum Option<T: ?Discard> { Some(T), None }
  // impl<T: ?Discard + Drop> Drop for Option<T> { needs Needs = (T::Needs); type Gives = (); .. }
  ```

  So adding a private `File` field to a type cannot silently change what
  dropping it needs.
- **A written `drop` covers its fields.** Fields left at the end of the
  body are dropped there, each as a call, from what the body holds. An
  implementation whose list lacks what a field's drop needs is rejected at
  the end of its body.
- **The bound rule relaxes.** `Box<T: ?Discard>` must hold a linear value,
  and dropping a box drops its `T`, so its implementation is
  `impl<T: ?Discard + Drop> Drop for Box<T>`. The core-conformance build
  added a check that a `drop` function's type parameters carry exactly the
  bounds the type declares (note R1g of `witness-table-dictionaries`, for
  owner review). This RFC asks for one addition to "exactly": a `Drop`
  bound on a parameter the type marks `?Discard`. Rust needs the strict
  rule because an implementation that applies to some instances would
  silently not run for the others. Here the others are linear.
- **A borrowing value is dropped while its lifetime is alive.** A list may
  hold `&Alive(k)`. A value of such a type that is still held when
  `Alive(k)` is gone cannot be dropped, and the error says so.
- **Containers.** `mem.alloc.heap` (RFC 0003) says no container implements
  `Drop`: it is ended by a call that takes the allocator. An allocator is
  a runtime value, and a needs list holds none, so this RFC does not
  change that (N4).

### What moves to a needs list

The owner asked that the feature be used throughout. The four revised
rules are in the chapter's table: `gen.trait.perm`, `gen.std.iter`
(`Iterator`, and so `for`), `fn.closure.move.needs` (`Pred` and closures)
and `mem.alloc.heap` (`Allocator`). Their meaning does not change: each
borrowed `&Needs` becomes `needs(Needs)` with every entry `&`. The
library, the examples and the decided litmus cases that spell
`type Needs` are migrated with the build, each named in its pull request
as an expectation change that this RFC authorizes.

## Rules

The proposed text is [chapter 49](../../spec/49-proposed-needs-lists-and-drop.md).
All cases are paper examples; 28 of the 30 await the grammar, and none has been checked for its verdict.

| Rule | Examples |
|---|---|
| `fn.needs.list` | `litmus-packages/needs-lists/mixed-modes.accept.json`, `litmus-packages/needs-lists/by-value-entry.reject.json`, `litmus-packages/needs-lists/not-fungible.reject.json` |
| `fn.needs.list.member` | `litmus-packages/needs-lists/trait-member.accept.json`, `litmus-packages/needs-lists/impl-omits-list.reject.json` |
| `fn.needs.list.item` | `litmus-packages/needs-lists/root-bundle.accept.json`, `litmus-packages/needs-lists/names-itself.reject.json` |
| `fn.needs.list.entry` | `litmus-packages/needs-lists/root-bundle.accept.json`, `litmus-packages/needs-lists/mode-on-list.reject.json` |
| `fn.needs.list.find` | `litmus-packages/needs-lists/mixed-modes.accept.json`, `litmus-packages/needs-lists/entry-missing.reject.json`, `litmus-packages/needs-lists/two-mut-one-permission.reject.json` |
| `fn.needs.list.abstract` | `litmus-packages/needs-lists/forward-twice.accept.json`, `litmus-packages/needs-lists/abstract-not-held.reject.json` |
| `fn.needs.list.slot` | `litmus-packages/needs-lists/explicit-group.accept.json`, `litmus-packages/needs-lists/explicit-spliced.reject.json` |
| `fn.needs.list.same` | `litmus-packages/needs-lists/trait-member.accept.json`, `litmus-packages/needs-lists/restated-mode-differs.reject.json` |
| `values.drop.contract` | `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/impl-omits-gives.reject.json` |
| `values.drop.call` | `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/need-not-held.reject.json`, `litmus-packages/drop-contracts/lifetime-ended.reject.json`, `litmus-packages/drop-contracts/guard-gives.accept.json` |
| `values.drop.before-gives` | `litmus-packages/drop-contracts/guard-gives.accept.json`, `litmus-packages/drop-contracts/gives-without-drop.reject.json` |
| `values.drop.discard` | `litmus-packages/drop-contracts/empty-drop-is-discard.accept.json`, `litmus-packages/drop-contracts/file-as-discard-argument.reject.json` |
| `values.drop.fields` | `litmus-packages/drop-contracts/written-drop-covers-field.accept.json`, `litmus-packages/drop-contracts/field-not-declared.reject.json`, `litmus-packages/drop-contracts/written-drop-misses-field.reject.json` |
| `values.drop.derive` | `litmus-packages/drop-contracts/derived-option.accept.json`, `litmus-packages/drop-contracts/derive-linear-field.reject.json` |
| `values.drop.param` | `litmus-packages/drop-contracts/generic-drop-bound.accept.json`, `litmus-packages/drop-contracts/generic-without-needs.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new kind of trait member and module item, the needs list. `Drop` gains two members. `Discard` is redefined by `values.drop.discard`. `Drop` may be derived. A trait value (RFC 0012, not accepted) hides its type, so its type would have to bound what the hidden type's `drop` needs; that belongs to RFC 0012's review |
| Contracts, logic and proofs | A list is one entry of a `needs` block. Entries are found by type as RFC 0003 finds any entry. What an implicit drop gives is in scope unnamed; naming it takes an explicit `drop` call, so every fact stays nameable |
| Ownership and permissions | `perm.tuple` and `perm.tuple.mut` are unchanged: a list is not a tuple type. A `&mut` entry of a known list is found on its own, which a `&mut` tuple is not |
| Erasure and runtime behavior | None at run time. Every entry of a list is a permission or a proof and erases. A drop is the call it was |
| Modules, compilation and caching | A list item has a visibility and is part of its module's signature. A trait's list member is part of the trait's. The lookup at an inserted drop is the lookup at a call: one per drop per entry |
| C interoperability | None directly. An `extern fn` definition still has no `needs` block, so a value whose drop needs something cannot go out of scope in one |
| Diagnostics | One new error: a value is dropped where a need of its `drop` is not in scope. It names the value, the drop point and the need, and where the permission was given away if it was. It is raised by elaboration, where drops are inserted |
| Trust model and Lean model | No new trust. The Lean model gains the member kind and the three-way `Discard` rule. In the core a list can be a pair of associated tuple types, one borrowed shared and one borrowed as a tuple of places (RFC 0024), so that the core checker needs no new judgement; this is to be confirmed against the model before the build |

## Alternatives

- **Keep `drop` without a contract.** Types whose cleanup touches a root
  stay linear with a `close` method. Sound, and the reason RFC 0003 left
  containers that way, but every early exit closes by hand.
- **`Needs` and `NeedsMut` as two associated types.** No new member kind.
  It fixes two modes in every trait that wants them, cannot be extended to
  proofs, and still cannot assemble a `&mut` tuple from separate
  permissions.
- **A general named parameter list (`params`)**, usable for runtime
  parameters too. That is variadic generics: it touches the shared-body
  ABI and needs a bound to say "logical and fungible". The owner left
  variadics open. A needs list is the special case whose entries all
  erase, and `params` stays free for the general one.
- **Splicing with `..Self::Needs`.** The number of entries of a call would
  then depend on the implementation, which generic code is checked
  without.
- **An associated borrow mode** (`borrow<Self::Access> Self::Authority`,
  from `scope-hook-receiver-mode`). It abstracts one mode for one
  permission. A tuple under it still has a single mode.
- **A structural `Drop` whose needs are the union of the fields'.** Less
  to write, but a private field would change a type's public requirements
  with no declaration saying so. The owner chose the explicit form.
- **Allowing permissions by value in a list.** See N1.

## Prior art

- Rust's `Drop::drop(&mut self)` takes nothing else. Types that need a
  context to clean up either store it (an allocator inside `Vec<T, A>`) or
  expose an explicit `close`. Its async-drop work is still unstable.
- Linear types with explicit destruction (Austral, and Rust's proposed
  `#[must_use]`-style linear types) make the caller pass what cleanup
  needs. This RFC keeps the implicit call and checks it.
- Effect rows (Koka, Effekt) abstract over a set of effects in a
  signature. A needs list is a row of borrowed capabilities with modes,
  named and nominal, with no row variables or inference.
- `fn.closure.move.needs` and `gen.trait.perm` are the existing Proverb
  forms it generalizes.

## Unresolved questions

The owner's choices are in
[drop-needs-and-gives](../../issues/drop-needs-and-gives.md): N1 (no
by-value entries), N2 (list items), N3 (lists as generic parameters and in
function types, deferred), N4 (containers stay as RFC 0003 left them), N5
(the relaxed bound rule) and N6 (closures that borrow mutably, deferred).
Each says what it blocks.

Implementation sequence after acceptance, each step in the Lean model
first: the member kind and the lookup through a list; `Drop`'s contract
and the check at inserted drops; the three-way `Discard` rule and
`derive(Drop)`; then the migration of `Iterator`, `Pred`, `Allocator` and
their examples. Verification is by the package cases here once the
grammar exists, by differential tests of the model against the compiler,
and by weakening each rule to see its rejected case pass.

No adversarial review has been done. The RFC stays `draft` until one has.
