# RFC 0049: Borrowed permissions in two modes, and `drop` with a contract

- **Status:** proposed
- **Issue:** issues/drop-needs-and-gives.md
- **Supersedes:** none

## Summary

Three changes, the first two in service of the third.

1. A `&mut` tuple of permissions in a `needs` block may be satisfied from
   separate permissions, one for each component. Today it must be one
   place of the tuple type.
2. A trait whose method borrows permissions chosen by the implementation
   states them in two associated types, `Needs` borrowed shared and
   `NeedsMut` borrowed mutably. `Iterator`, the closure traits and
   `Allocator`, which have only `Needs` today, gain `NeedsMut`.
3. `Drop::drop` gets a contract in that form, with a third type `Gives`
   for what `drop` gives. An implicit drop is checked as the call it is,
   so a value is dropped only where its `drop`'s needs are in scope.

Accepting it would change the meaning of `Discard` (a type that implements
`Drop` is no longer `Discard` unless its `drop` needs and gives nothing),
replace `types.class.discard.fields` with a three-way rule, and allow
`Drop` in a derive list, replace `perm.tuple.mut`, and revise the rules
that declare `Iterator`, closures and `Allocator`. It adds no new kind of
declaration: an associated permission type borrowed by a method is
`gen.trait.perm`. It keeps RFC 0003's decision that no container
implements `Drop`.

An earlier draft of this RFC also proposed *needs lists*, a new trait
member that named a list of borrowed permissions with mixed modes. The
owner cut it on 2026-12-10 as not worth a language feature. It is
recorded under Alternatives with what it would have bought.

This is a specification proposal. Nothing here has been run: every
example is a paper example. It depends on RFC 0003 for `Fungible`, lookup by type and
roots; the owner accepted RFC 0003 on 2026-12-08, and the pull request
that records it (#114) has not merged, so this tree still shows it as a
draft. In the core, lending several places
as one argument depends on RFC 0024's tuples of places (proposed).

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

Stating that takes two modes. `Iterator`, closures and `Allocator` state
borrowed permissions today with one associated type borrowed shared, so
none of them can mutate a permission it is lent, and each would grow its
own answer. And a second type borrowed `&mut` is of little use while
`perm.tuple.mut` stands, because an adapter's `(I::NeedsMut, F::NeedsMut)`
could only be satisfied by a place of exactly that tuple type.

## Design

### A `&mut` tuple from its parts

```
fn both() needs(&mut (Journal, Cache)) { .. }

fn main() {
    let mut j = Journal::new();
    let mut c = Cache::new();
    both();                        // finds &mut j and &mut c, each by its type
}
```

`perm.tuple.mut` required one place of type `(Journal, Cache)`. That was
not a soundness limit: the core had no way to lend two places as one
argument and write both back. RFC 0024 gives it one. The rule now: each
component is found by its type, by a distinct permission, and the entry
stays one argument. `&mut (Journal, Journal)` therefore needs two
journals. One permission cannot serve two components, because the callee
may use both at once.

### Two types for two modes

```
trait Iterator {
    type Item;
    type Needs: ?Discard + Fungible;
    type NeedsMut: ?Discard + Fungible;
    fn next(&mut self) -> Option<Item> needs(&Needs, &mut NeedsMut);
}

impl<I: Iterator, F: Pred<I::Item>> Iterator for Filter<I, F> {
    type Item = I::Item;
    type Needs = (I::Needs, F::Needs);
    type NeedsMut = (I::NeedsMut, F::NeedsMut);
    ..
}

fn total<I: Iterator<Item = u32>>(it: I) -> u32 needs(&I::Needs, &mut I::NeedsMut) { .. }
```

A mode is not part of a type in Proverb, so one associated type cannot
say "this shared, that mutably". Two can. The same shape is used by every
trait that leaves borrowed permissions to its implementations:
`Iterator`, `Allocator`, `Drop`, and the one-method traits the library
declares for closures to implement, such as `Pred`. A closure may now
borrow a permission mutably; it is passed at each call, not captured, so
the closure's own receiver mode does not matter. A permission its body
uses both ways goes in `NeedsMut` only.

Tuples of permissions are equal up to their parts: `(A)` is `A`, nesting
does not count and `()` components vanish. Otherwise an adapter over two
parts that need nothing would have `Needs = ((), ())`, which is not `()`,
and a bound such as `F::Needs = ()` would fail for it.

An implementation restates the trait's contract exactly, as
`gen.trait.contract` already requires: `needs(&Needs, &mut NeedsMut)`,
by those names or with its definitions in their place. Nothing is left
out and nothing is flattened, so a positional `#` list has the same
shape at every call. In the body the parts are separate permissions.

Costs, stated plainly:

- Every implementation writes both types, usually `type NeedsMut = ();`.
  The language has no defaults for associated types (N4).
- Every generic function over such a trait writes both entries.
- A combination whose parts borrow one permission mutably, or one shared
  and the other mutably, cannot be called: the tuple asks for two
  permissions, or for `&` and `&mut` of one at once. Generic code cannot
  merge them, because it does not know they collide. The user writes the
  loop by hand. This is what needs lists (Alternatives) would have fixed.

### `drop` with a contract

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
    fn drop(&mut self) needs(&Needs, &mut NeedsMut) gives(Gives) { close_fd(self.fd) }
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
  ordinary rule. `Gives` is declared `?Discard`, so in generic code
  `T::Gives` must be consumed, as any associated type so marked
  (`gen.assoc.discard`); a bound `T: Drop<Gives = ()>` leaves nothing to
  consume. A function's parameters and locals are dropped before its
  `gives` block is checked, so what a guard's drop gives can be what the
  function gives.
- **Order.** Runtime values are dropped newest first, as today.
  Permissions are not in that order: at a scope's end the runtime values
  go first and each drop may use any permission still in scope, including
  one bound after the value. Only then are the scope's leftover
  permissions let go. Without this, `let e = entry(); let mut j =
  journal();` would lose `j` before `e`'s drop could borrow it. What a
  drop gives at the end of an inner block belongs to the enclosing scope
  (`values.drop.order`, decision N5).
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
  // impl<T: ?Discard + Drop<Gives = ()>> Drop for Option<T> {
  //     type Needs = T::Needs; type NeedsMut = T::NeedsMut; type Gives = (); ..
  // }
  ```

  So adding a private `File` field to a type cannot silently change what
  dropping it needs. The derive takes each distinct field type once, so
  two `File` fields need `&Fs` once and two `Entry` fields need one
  `&mut Journal`, since the fields are dropped one after the other. Two
  parameters that are instantiated alike still count twice. A derived
  `drop` gives nothing, so a field whose drop gives a linear permission
  rejects the derive; such a type writes its `drop`.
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
  silently not run for the others. Here the others are linear. For that
  to hold, the added bound may constrain the parameter's three types only
  to `()`: with `Drop<Needs = Fs>` an instance at `u32` would miss the
  implementation and still be `Discard` by its fields, which is an
  implementation chosen by an associated type.
- **A borrowing value is dropped while its lifetime is alive.** `Needs`
  may hold `Alive(k)`. A value of such a type that is still held when
  `Alive(k)` is gone cannot be dropped, and the error says so.
- **Containers.** `mem.alloc.heap` (RFC 0003) says no container implements
  `Drop`: it is ended by a call that takes the allocator. An allocator is
  a runtime value, and `drop` takes none, so this RFC does not change
  that (N1). The owner raised the route by which a container could get
  one: let `needs` carry a runtime value found by type, so that the
  compiler passes `&mut arena` to `drop`. With the allocator's type
  indexed by its identity the lookup is unambiguous. It changes the rule
  that contracts erase and gives drop functions hidden runtime arguments,
  so it is left to the container design.

## Rules

The proposed text is [chapter 49](../../spec/49-proposed-drop-contracts.md).
All 36 cases are paper examples. 31 parse today and 5 await an associated-type equality in a bound (`Drop<Gives = ()>`), and none has been checked for its verdict.
`values.drop.before-gives` only permits, so it has no rejected case of its own.

| Rule | Examples |
|---|---|
| `perm.tuple.parts` | `litmus-packages/permission-modes/mut-tuple-from-parts.accept.json`, `litmus-packages/permission-modes/mut-tuple-abstract-forwarded.accept.json`, `litmus-packages/permission-modes/mut-tuple-one-for-two.reject.json`, `litmus-packages/permission-modes/shared-and-mut-collide.reject.json`, `litmus-packages/permission-modes/adapter-parts-collide.reject.json` |
| `gen.trait.perm.modes` | `litmus-packages/permission-modes/iterator-mutates.accept.json`, `litmus-packages/permission-modes/closure-borrows-mut.accept.json`, `litmus-packages/permission-modes/generic-omits-mut.reject.json`, `litmus-packages/permission-modes/impl-omits-entry.reject.json` |
| `values.drop.contract` | `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/mut-need-held.accept.json`, `litmus-packages/drop-contracts/gives-not-restated.reject.json`, `litmus-packages/drop-contracts/drop-by-name.reject.json` |
| `values.drop.call` | `litmus-packages/drop-contracts/file-dropped.accept.json`, `litmus-packages/drop-contracts/mut-need-held.accept.json`, `litmus-packages/drop-contracts/guard-gives.accept.json`, `litmus-packages/drop-contracts/need-not-held.reject.json`, `litmus-packages/drop-contracts/mut-need-shared-held.reject.json`, `litmus-packages/drop-contracts/lifetime-ended.reject.json`, `litmus-packages/drop-contracts/generic-gives-abandoned.reject.json` |
| `values.drop.order` | `litmus-packages/drop-contracts/permission-bound-later.accept.json`, `litmus-packages/drop-contracts/need-given-away.reject.json` |
| `values.drop.before-gives` | `litmus-packages/drop-contracts/guard-gives.accept.json` |
| `values.drop.discard` | `litmus-packages/drop-contracts/empty-drop-is-discard.accept.json`, `litmus-packages/drop-contracts/discard-meets-drop-bound.accept.json`, `litmus-packages/drop-contracts/file-as-discard-argument.reject.json`, `litmus-packages/drop-contracts/tuple-of-file.reject.json` |
| `values.drop.fields` | `litmus-packages/drop-contracts/written-drop-covers-field.accept.json`, `litmus-packages/drop-contracts/field-not-declared.reject.json`, `litmus-packages/drop-contracts/written-drop-misses-field.reject.json` |
| `values.drop.derive` | `litmus-packages/drop-contracts/derived-option.accept.json`, `litmus-packages/drop-contracts/derive-forwards-mut.accept.json`, `litmus-packages/drop-contracts/derive-same-type-fields.accept.json`, `litmus-packages/drop-contracts/derive-linear-gives.reject.json` |
| `values.drop.param` | `litmus-packages/drop-contracts/generic-drop-bound.accept.json`, `litmus-packages/drop-contracts/generic-without-needs.reject.json`, `litmus-packages/drop-contracts/conditional-impl-linear.reject.json`, `litmus-packages/drop-contracts/impl-bound-equality.reject.json`, `litmus-packages/drop-contracts/impl-adds-other-bound.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Iterator`, the closure traits and `Allocator` gain `NeedsMut`; every implementation and every generic use of them changes, which the build does as expectation changes this RFC authorizes. `Drop` gains three associated types. `Discard` is redefined by `values.drop.discard`. `Drop` may be derived. The compiler supplies `Drop` for every `Discard` type that writes none, a second exception to `gen.impl.no-blanket`. A trait value (RFC 0012, not accepted) hides its type, so its type would have to bound what the hidden type's `drop` needs; that belongs to RFC 0012's review |
| Contracts, logic and proofs | None new. A drop's needs are found by type as RFC 0003 finds any entry. What an implicit drop gives is in scope unnamed; naming it takes an explicit `drop` call, so every fact stays nameable |
| Ownership and permissions | `perm.tuple.mut` is replaced by `perm.tuple.parts`: a `&mut` tuple of permissions is found part by part, by distinct permissions. A whole place of the tuple type may still be lent |
| Erasure and runtime behavior | None at run time. The three types are permissions and erase. A drop is the call it was |
| Modules, compilation and caching | The three types are part of an implementation's signature. The lookup at an inserted drop is the lookup at a call |
| C interoperability | None directly. An `extern fn` definition still has no `needs` block, so a value whose drop needs something cannot go out of scope in one |
| Diagnostics | One new error: a value is dropped where a need of its `drop` is not in scope. It names the value, the drop point and the need, and where the permission was given away if it was. It is raised by elaboration, where drops are inserted |
| Trust model and Lean model | No new trust. The Lean model gains the three-way `Discard` rule; `drop` is checked as a call with the judgement it has. Lending a tuple of places as one `&mut` argument uses RFC 0024's place tuples, and that the parts are distinct is checked where the call is elaborated; this is to be confirmed against the model before the build |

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
  it: with two types, `type NeedsMut = (A::NeedsMut, B::NeedsMut)` asks
  for two permissions where both parts name the same one.
- **One `Needs`, shared only.** The form `Iterator` has today. A `drop`
  that must mutate a permission, such as one that appends to a journal or
  suspends, could not be written.
- **`NeedsMut` on `Drop` alone**, leaving `perm.tuple.mut` and the other
  traits as they are. Smaller, but `derive(Drop)` could not forward a
  field's `NeedsMut`, and the language would state borrowed permissions
  in two shapes. The owner chose one shape.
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
(containers stay as RFC 0003 left them, decided), N2 (the relaxed bound
rule), N3 (a `&mut` tuple from its parts, decided: yes), N4 (defaults
for associated types, deferred), N5 (drop order against permissions) and
N6 (permission tuples equal up to their parts). Each says what it
blocks.

Not decided by this RFC, and to be settled before it is accepted or
listed as out of scope by the owner:

- A closure that captures a value whose `drop` has needs. By
  `values.drop.discard` the closure is linear. Whether a closure should
  instead get a derived `Drop` is open.
- `derive(Drop)` merges by field type, not by permission. Two fields of
  different types whose drops borrow one permission mutably derive an
  implementation nobody can call, and the type writes its `drop` by
  hand. A derive that merged by permission would need the set rule of
  needs lists.
- Destructuring a value of a type that implements `Drop` only for some
  instances.
- A `Discard` permission given by an implicit drop goes unused without a
  word. That is the ordinary rule for `Discard`, but here the giver is a
  call nobody wrote. A lint is possible.

Implementation sequence after acceptance, each step in the Lean model
first: `perm.tuple.parts`; `NeedsMut` on `Iterator`, the closure traits
and `Allocator`, with the migration of the library and of the decided
examples that spell their contracts; `Drop`'s contract and the check at
inserted drops; the three-way `Discard` rule; `derive(Drop)`. Verification is by the package cases
here, by differential tests of the model against the compiler, and by
weakening each rule to see its rejected case pass.

Two adversarial reviews were done on 2026-12-10, each by a separate agent
that read the proposal and the affected rules: one of the earlier draft
with needs lists (fifteen findings) and one of this text (eleven). The
issue's log lists the findings and what was done with each. Both were
readings, with no model and no implementation behind them. The fixes to
the second review's findings, among them `values.drop.order` and the
equality of permission tuples, have not themselves been reviewed. The
soundness of lending a tuple of places rests on RFC 0024, which is not
in this tree.
