# RFC 0012: Trait values

- **Status:** draft
- **Issue:** issues/trait-values.md
- **Supersedes:** none

## Summary

A trait value is a value of some type that implements a bound, together
with that implementation, where the type itself is not known statically.
This RFC adds:

- trait value types `dyn<S: B> F`;
- the form `pack!(e)`, which makes a trait value;
- three `using` scopes, `unpack`, `unpack_mut` and `unpack_owned`, which
  open a trait value and name its hidden type for a block.

It revises four existing rules:

- `gen.no-dyn`, which today excludes trait values from the language;
- `ops.using`, so that it accepts the unpack scopes;
- `core.syntax.none`, so that the core has an existential type;
- `builtin.syntax`, so that `pack!` is a compiler-known form.

Accepting it authorizes the rules of [chapter 23](../../spec/23-trait-values.md)
and the marked revisions. It does not settle the questions in
[issues/trait-values.md](../../issues/trait-values.md). Nothing here has
been parsed, checked or run: the examples are paper fixtures. They assume
the `Box` declaration given under "Assumed library".

## Motivation

A program that keeps handlers of different types in one collection cannot
be written today. Each `move` closure and each handler struct is its own
type, and `Vec<T>` holds one type.

```
trait Handler {
    type Needs;
    fn handle(&mut self, ev: u32) needs(&Needs);
}

struct Logger { lines: u32 }
struct Latest { last: u32 }
impl Handler for Logger { type Needs = (); fn handle(&mut self, ev: u32) { self.lines = self.lines + 1; } }
impl Handler for Latest { type Needs = (); fn handle(&mut self, ev: u32) { self.last = ev; } }

fn setup() -> Vec<dyn<S: Handler<Needs = ()>> Box<S>> {
    let mut hs: Vec<dyn<S: Handler<Needs = ()>> Box<S>> = Vec::new();
    hs.push(pack!(Box::new(Logger { lines: 0 })));
    hs.push(pack!(Box::new(Latest { last: 0 })));
    hs
}

fn dispatch(hs: &mut Vec<dyn<S: Handler<Needs = ()>> Box<S>>, ev: u32) {
    for h in &mut hs {
        using b = h.unpack_mut<T>();         // T: Handler<Needs = ()>, new and local to the loop body
        b.handle(ev);
    }
}
```

The repository already pays for this absence in three places:

- The design of owning closures records that a `Vec` of callbacks with
  different bodies needs trait values.
- The asynchronous runtime design moves a scheduler's queue of tasks with
  different result types into the trusted fiber layer for the same reason.
  The absence therefore enlarges the trusted base.
- A library that wants to avoid a copy of its code for every type it is
  used with has no way to ask for that in a release build, which
  specializes everything. Other languages pass an allocator by dictionary
  for this reason.

## Design

### The type

`dyn<S: B> F` binds the runtime type name `S` in `F`.

- `B` is a bound as written on a type parameter: at least one trait, with
  associated-type equalities and `?Discard`.
- `F` is a runtime type that mentions `S` at least once outside a
  projection.
- A value of the type is a value of `F[S := C]` for some sized type `C`
  that satisfies `B`, together with `C`'s implementations.

```
dyn<S: Handler<Needs = ()>> Box<S>          // an owned handler on the heap
dyn<S: Show> Ref<k, S>                      // a borrowed one, valid while k is alive
dyn<S: Ord + ?Discard> BoxIn<a, S>          // possibly linear, in allocator a
dyn<S: Read + Write> Box<S>                 // two traits, one dictionary each
```

A bare `dyn Show` is not a type. The binder is written because `F` is an
arbitrary type expression, which needs no type constructors as arguments.
The alternative, `Box<_>`, would be the first type with a hole in it.

Two trait value types are equal when their bounds name the same traits,
with the same associated-type equalities and `?Discard`, in any order, and
their `F`s are equal up to the name of `S`. Supertraits are not added.
`dyn<S: Ord> Box<S>` and `dyn<S: Ord + Eq> Box<S>` are different types, and
`pack!` converts between them.

**Layout.** Every occurrence of `S` in `F` is an argument of `Ptr`, `Box`,
`BoxIn`, `Ref` or `RefMut`. The erased layout of `F` is then the same for
every hidden type. The list is explicit so that a library's private
representation never decides which programs are accepted.

- `Option<Box<S>>` and `(Box<S>, u32)` are trait value bodies.
- `dyn<S: Show> S`, `dyn<S: Show> (S, u32)` and `dyn<S: Show> Vec<S>` are
  rejected.
- A hidden type is sized. `[T]`, `str` and structs that are unsized by
  their last field are never hidden types, so a `Ref<k, S>` is always one
  word.

**Classes.** A trait value type has the classes `F` has when `S` is a type
parameter bounded by `B`. `S` is `Discard` unless `B` says `?Discard`. So
`dyn<S: Show> Box<S>` may be dropped, and `dyn<S: Show + ?Discard> Box<S>`
is linear and must be unpacked and consumed. A trait value is `Copy` only
if `F` is `Copy` for every such `S`.

**Snapshot, model and `Held`.** Every type has a snapshot
(`types.logical.snapshot`), one model (`types.logical.model`) and a `Held`
used for ownership accounting. For a trait value all three are values of
opaque logical types that depend only on the trait value type.

- Equal snapshots have equal models. Nothing else is known.
- After a `pack!`, and after an `unpack_mut` or `unpack_owned` scope, the
  trait value's content is a new term with no facts about it.
- A shared unpack leaves the content as it was, because a `&` access
  returns what went in.
- From outside an unpack, a `Vec` of trait values has a sequence of opaque
  values as its model: its length is known, its elements are not.

The object logic sees only opaque types. To show that they are sound, the
semantics in the Lean model must interpret the snapshot type as a
dependent pair of a type and a snapshot of `F`. That pair lives one
universe up in the metatheory, not in the logic programs use.

### Pack

`pack!(e)` is a compiler-known form, as `prove!` is (`builtin.syntax`), so
an ordinary function named `pack` is unaffected. It needs an expected trait
value type. The expected type comes from one of:

- a type annotation;
- a declaration;
- the type of a parameter at a call;
- the result type of the enclosing function.

The rest of the check:

- The type of `e` is matched against `F` to find `C`, using only the
  occurrences of `S` outside projections. A projection is never reversed,
  for the reason `ops.try.target` gives.
- `C` must satisfy `B` where `pack!` is written: its implementations, its
  associated-type equalities, and `Discard` unless `B` says `?Discard`.
  Without the last condition, a linear value could be packed into a trait
  value that may be dropped.
- `C` may be a type parameter, whose implementations are the ones its bound
  supplies, or a type introduced by an unpack.

```
fn wrap<C: Show>(c: C) -> dyn<S: Show> Box<S> { pack!(Box::new(c)) }
```

**What a hidden type mentions.** Every `using` key and every unpacked
type that `C` mentions must also be mentioned by the trait value type. The
escape rules (`ops.using.key`, `gen.dyn.unpack.escape`) are checked on
types, so a key that only the hidden type mentions would leave its block as
soon as the value passed through a signature that does not show it:

```
fn store(v: &mut Vec<dyn<S: Show> Box<S>>, d: dyn<S: Show> Box<S>) { v.push(d); }

fn leak(v: &mut Vec<dyn<S: Show> Box<S>>, set: &Set<u32>) {
    using r = set.lend();
    store(v, pack!(Box::new(Keep { r, n: 0 })));    // rejected: Keep<k> mentions k, the trait value type does not
}
```

A trait value type mentions a key through its bound, for example
`Handler<Needs = Alive(k)>`, and is then confined to that key's block by
the ordinary rule. A capture list in the binder, after Scala's capture
checking, would let a type mention keys without a bound that needs them;
it is left for later.

**Permissions and lifetimes.** A hidden type that must be *given* `Alive(k)`
to use what it holds says so in `Needs`. Only a trait value type that fixes
`Needs = Alive(k)` accepts it, so the lifetime is in the trait value's
type. A hidden type may instead *own* the permissions it uses, as any
struct may. It then needs nothing from its caller, and the permission
travels with it.

```
use std::lifetime::{Alive, Lifetime, Ref};

struct Peek<k: Lifetime> { r: Ref<k, u32> }
impl<k: Lifetime> Handler for Peek<k> {
    type Needs = Alive(k);
    fn handle(&mut self, ev: u32) needs(&Alive(k)) { .. }
}

let a: dyn<S: Handler<Needs = ()>> Box<S> = pack!(Box::new(p));         // rejected: Needs differs
let b: dyn<S: Handler<Needs = Alive(k)>> Box<S> = pack!(Box::new(p));   // accepted
```

### Unpack

A trait value is opened by a `using` statement with one of three
compiler-known scopes. Each names a new type, written in the position of a
type argument:

| Scope | Holds the trait value | Binds the name to |
|---|---|---|
| `d.unpack<T>()` | Shared, for the block | A read-only place of type `F[S := T]` |
| `d.unpack_mut<T>()` | Exclusively, for the block | An exclusive place of type `F[S := T]` |
| `d.unpack_owned<T>()` | Moves it in | A local of type `F[S := T]` |

These scopes are not implementations of `Scope`:

- A `Scope` names a logical key and holds its place shared. An unpack
  introduces a type, may hold its place exclusively or move it, and calls
  no `enter` or `exit`.
- `ops.using` is revised to admit them by name.
- They may be used as `using name = ..;` and in the block form, but not
  inside a pattern of several scopes. A trait value enters only by its own
  `using`.

Inside the block, `T` is a type satisfying `B`, exactly as a type parameter
bounded by `B` is inside a generic body. Its methods, contracts, laws,
associated types and logic functions are all available, and generic code
may be called with it. `<T>` here introduces a name, so a name already in
scope as a type cannot be used. It is the one place where a type argument
position binds, and `using` is the one statement where it may appear.

`T` is new: distinct from every other type, including the type that
another unpack of the same trait value introduces. Two trait values of the
same type therefore cannot be compared by a method that takes another
`Self`. A method taking `Self` twice works inside one unpack.

**Scope.** `T` is in scope only in the block, as a `using` key is.

- After the block, no type, term, fact, capture or inferred type mentions
  `T`.
- A term mentions `T` if its type does or if it uses a member of `T`. So
  `T::K()`, of type `Nat`, does.
- A `move` closure mentions `T` if a capture's type or its body does. A
  closure that calls `T`'s methods is not just an unnameable struct: it
  would need a dictionary it does not hold.
- Every linear value and permission whose type mentions `T` is consumed
  inside the block.

**Facts.** The facts known after the block are exactly these:

- the facts known before it;
- the facts established in it that mention neither `T` nor a name local to
  the block;
- the propositions of proofs that leave it.

A checker does not derive the `T`-free consequences of the facts it drops.
A conclusion leaves the block only as a proof value or as a fact that never
mentioned `T`. A `return`, or the tail of a function body, inside the block
discharges the function's `gives` before the scope ends.

```
trait Gauge {
    logic fn level(m: ModelOf<Self>) -> Nat;
    fn read(&self) -> (n: u32) gives(@(n === Self::level(self)));
}

fn twice(g: &dyn<S: Gauge> Box<S>) -> (a: u32, c: u32) gives(@(a === c)) {
    using b = g.unpack<T>();
    let a = b.read();
    let c = b.read();
    (a, c)                      // a === level(b) === c, proved before T goes out of scope
}
```

Ending the scope before the tail loses both facts, and that version of the
function is rejected.

**How each scope ends.**

- `unpack_mut` ends as any exclusive hold does: the place is whole, the
  trait value keeps the same hidden type and implementation, and its
  content becomes a new opaque term.
- `unpack_owned` leaves the local to the ordinary rules: it must be moved
  or consumed if `F[S := T]` is linear, and is dropped through the
  dictionary otherwise.
- A value of `F[S := T]` cannot leave the block, but `pack!` of it can.
  That is how upcasting is written:

```
fn widen(d: dyn<S: Ord> Box<S>) -> dyn<S: Eq> Box<S> {
    using b = d.unpack_owned<T>();
    pack!(b)                    // T: Ord gives T: Eq
}
```

A by-value method on the hidden type is called by moving the value out of
the box inside an `unpack_owned`. That is all a one-shot callback needs:

```
trait Job { fn run(self) -> u32; }

fn finish(j: dyn<S: Job> Box<S>) -> u32 {
    using b = j.unpack_owned<T>();
    let t = Box::into_inner(b);  // a local of type T, whose size is known at run time
    t.run()
}
```

**Function addresses.** A function address whose type or generic arguments
mention an unpacked type is rejected. A function pointer is one code
address (`fn.pointer`, `elab.dictionary`). Code for `show_all::<T>` exists
only in dictionary form, and needs `T`'s dictionary beside the address.

### Method calls

`d.m(args)` means `{ using x = d.unpack<T>(); x.m(args) }`, or the same
with `unpack_mut`, when all of these hold:

- `d` is a trait value place, reached directly or through `Deref` as
  `ops.deref.dot` allows;
- `m` is a method of a trait of `B` or of a supertrait;
- `m`'s receiver is `&self` or `&mut self`;
- `m`'s result has no mode.

The escape rule applies to the result, so a method returning `Self`, or an
associated type that `B` does not fix, cannot be called this way. Three
kinds of call are excluded:

- A method that returns a place (`-> &T`) is excluded, since the place
  would outlive the scope that yields it.
- A name declared by more than one trait of `B` is excluded.
- A receiver taken by value is never called this way; it needs the
  explicit form above.

```
for h in &mut hs { h.handle(ev); }   // the loop of the motivation, written with the method call
```

### Implementations of the bound

A trait value type implements only two kinds of trait:

- `Model`, with its opaque model;
- a derived trait, through that trait's one blanket implementation.

No implementation may name a trait value type, so a trait value does not
implement the traits of its bound. Generic code bounded by `Show` takes a
trait value only by unpacking it and passing the place. That gives the
generic code a real type with its full contracts. An automatic
implementation would need the bound's laws for the opaque model, which
cannot be proved.

### Compilation

A trait value is the erased value of `F` and one dictionary address for
each trait of `B`. A dictionary holds:

- the trait's members, with each generic method compiled with
  dictionaries;
- its supertraits' dictionary addresses;
- the dictionaries its associated-type bounds require;
- the layout and drop of the hidden type;
- the layout and drop of each associated type `B` leaves unfixed.

With one address per trait, upcasting to a subset or to a supertrait reads
an existing dictionary and never builds one. The dictionaries extend the
ones development builds pass to generic code (`elab.dictionary`). The
erased form there uses per-instance layout callbacks, and drop comes from
a type's class, so drop and the supertrait links are additions.

Code is compiled as follows:

- Code checked with a type introduced by an unpack is compiled with
  dictionaries in every profile. So is every generic function reached from
  it with that type among its arguments, directly or through other generic
  functions, since no single type can replace it.
- A specialized instance of a function that contains an unpack keeps the
  unpack's block in dictionary form.
- Other code is specialized in a release build as `elab.specialize` says.
- A `pack!` of a type known at compilation points at a constant
  dictionary.

The core gains an existential type, its introduction, and a statement that
eliminates it by binding a type variable for a block. The core names
`pack` and `unpack` already open and close a struct place. The core forms
for trait values take other names, chosen with the Lean model.

### Assumed library

The examples use a `Box` that `std` declares but does not yet define
(`std/boxed`). They assume all of the following:

- `Box<T: ?Discard>` is `Discard` exactly when `T` is, as `Option` is;
- `Box::new(x)` and `Box::into_inner(b)`;
- `Deref` and `DerefMut` to `T`;
- an erased layout of one address.

If `Box` is declared otherwise, these examples change with it.

## Rules

| Rule | Examples |
|---|---|
| `gen.no-dyn` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/bare-dyn.reject.json` |
| `ops.using` | `litmus-packages/trait-values/using-unpack-is-not-scope.accept.json`, `litmus-packages/trait-values/using-unpack-in-pattern.reject.json` |
| `core.syntax.none` | `litmus-packages/trait-values/using-unpack-is-not-scope.accept.json` |
| `builtin.syntax` | `litmus-packages/trait-values/user-fn-named-pack.accept.json`, `litmus-packages/trait-values/qualified-pack.reject.json` |
| `gen.dyn.type` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/bare-dyn.reject.json` |
| `gen.dyn.layout` | `litmus-packages/trait-values/borrowed-value.accept.json`, `litmus-packages/trait-values/inline-hidden-type.reject.json` |
| `gen.dyn.class` | `litmus-packages/trait-values/drop-discard.accept.json`, `litmus-packages/trait-values/drop-linear.reject.json` |
| `gen.dyn.model` | `litmus-packages/trait-values/shared-unpack-keeps-model.accept.json`, `litmus-packages/trait-values/two-packs-equal-models.reject.json` |
| `gen.dyn.pack` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/needs-names-lifetime.accept.json`, `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/pack-missing-impl.reject.json`, `litmus-packages/trait-values/needs-hides-lifetime.reject.json`, `litmus-packages/trait-values/pack-linear-into-discard.reject.json`, `litmus-packages/trait-values/pack-generic.open.json` |
| `gen.dyn.pack.keys` | `litmus-packages/trait-values/key-in-hidden-type.accept.json`, `litmus-packages/trait-values/key-in-hidden-type.reject.json`, `litmus-packages/trait-values/key-through-signature.reject.json` |
| `gen.dyn.unpack` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/one-shot-job.accept.json`, `litmus-packages/trait-values/generic-method-under-unpack.accept.json`, `litmus-packages/trait-values/unpack-outside-using.reject.json`, `litmus-packages/trait-values/using-unpack-in-pattern.reject.json` |
| `gen.dyn.unpack.fresh` | `litmus-packages/trait-values/self-twice-one-unpack.accept.json`, `litmus-packages/trait-values/two-unpacks-differ.reject.json` |
| `gen.dyn.unpack.escape` | `litmus-packages/trait-values/facts-inside-scope.accept.json`, `litmus-packages/trait-values/facts-after-scope.reject.json`, `litmus-packages/trait-values/hidden-value-escapes.reject.json`, `litmus-packages/trait-values/closure-captures-hidden.reject.json` |
| `gen.dyn.fn-address` | `litmus-packages/trait-values/fn-address-concrete.accept.json`, `litmus-packages/trait-values/fn-address-under-unpack.reject.json` |
| `gen.dyn.method` | `litmus-packages/trait-values/method-call.accept.json`, `litmus-packages/trait-values/method-call-by-value.reject.json` |
| `gen.dyn.no-impl` | `litmus-packages/trait-values/generic-after-unpack.accept.json`, `litmus-packages/trait-values/generic-takes-trait-value.reject.json` |
| `gen.dyn.compile` | `litmus-packages/trait-values/generic-method-under-unpack.accept.json`, `litmus-packages/trait-values/pack-generic.open.json`, `litmus-packages/trait-values/pack-runtime-dictionary.open.json` |

Two rules have no rejected example, for different reasons:

- `gen.dyn.compile` says how accepted programs are compiled, not which are
  accepted. Its examples will be meaningful once a runner executes package
  cases in both profiles.
- The revision of `core.syntax.none` says what the core contains. It will
  be tested by core programs exported from the Lean model.

Two cases are open:

- `pack-runtime-dictionary.open` asks the first unresolved question.
- `pack-generic.open` gets its verdict from that question's answer.

The motivation is not affected: none of its packs is generic.

`bare-dyn.reject` is a semantic rejection. The parser reads `dyn` followed
by a path, so that the type checker can say what to write instead.

`unpack-outside-using.reject` writes a new name where no `using` binds
one. The diagnostic is the misplaced unpack, not the unknown name.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new runtime type former with a binder. Traits gain no new kind of member, and no trait is excluded from bounds of trait values; what a caller can use follows from the escape rule. `dyn` is reserved; no existing example uses it as a name. |
| Contracts, logic and proofs | Under an unpack, contracts and laws apply to the new type as to a type parameter. Facts mentioning it are dropped at the end of the block, with no projection. Snapshots, models and `Held` of trait values are opaque. |
| Ownership and permissions | A hidden type may hold permissions and borrows. What it must be given is in `Needs`. A key or unpacked type the hidden type mentions must be mentioned by the trait value type, so escape checks need only types. The class follows `F` with an abstract `S`, and `pack!` requires `Discard` unless the bound says `?Discard`. |
| Erasure and runtime behavior | A boxed trait value with one trait is two words: data and dictionary. Each further trait adds one word. Dispatch is an indirect call. Values of a hidden type handled by value under an unpack have sizes known only at run time. |
| Modules, compilation and caching | Release builds keep dictionary-compiled code for what is reached under an unpack, and specialize the rest. Constant dictionaries are emitted once per implementation instance across the build. |
| C interoperability | No rule here admits a trait value into an `extern` signature, and `trust.abi` admits only the types it lists. |
| Diagnostics | Escape errors name the hidden type the programmer wrote, the block that introduced it, and the value, closure or fact that would leave. A mismatch of associated types at `pack!` shows both types, which for `Needs` is the permission the hidden type would need. |
| Trust model and Lean model | The Lean core gains an existential type, its introduction, and a statement-level elimination that binds a type variable. The soundness statement extends to them, with opaque snapshots interpreted semantically. Durable dictionaries may need a trusted runtime component (first unresolved question). |

## Alternatives

- **Keep the current design.** Mixed collections stay impossible outside
  trusted code, and release builds give no way to opt out of
  specialization.
- **Rust's form: `dyn T` as an unsized type.** It needs four things the
  sized existential does not:
  - a `Sized` class, with implicit bounds and `?Sized` opt-outs;
  - a rule that keeps generic and by-value methods out of the vtable
    (`where Self: Sized`);
  - special handling for boxed by-value callbacks;
  - an unsizing coercion between pointer types.
- **A trait value implements its bound.** Rust provides `dyn T: T`. With
  laws stated over models, an automatic implementation would need laws for
  the opaque model. Unpacking gives generic code a real type instead.
  Hand-written forwarding implementations are a later option.
- **A transparent model:** the dependent pair of a model type and a value
  of it. It would let the logic see inside a trait value, at the cost of a
  higher universe for every model that contains one.
- **One combined dictionary for all traits of `B`.** It saves a word per
  extra trait. But it makes upcasting to a subset of traits build a new
  dictionary at run time.
- **Inline storage:** `dyn<S: Show> Inline<N, S>`, with a proof at `pack!`
  that `S` fits in `N` bytes on the target. It avoids an allocation per
  element, and is left as an unresolved question.
- **A parameter mode only:** `x: &dyn Show` as an anonymous generic
  parameter compiled with dictionaries. It is the case `unpack` covers
  when `F` is a borrow, and gives no mixed collections.
- **A `pack` keyword.** Two decided examples declare a function named
  `pack`, so the form uses the bang namespace instead.
- **Enums** when the set of types is closed. They remain the better choice
  then, since matches are exhaustive and facts survive.
- **A library vtable:** function pointers over an untyped address, as in
  Zig. Proverb has no casts, so every use would be trusted code.

## Prior art

- **Rust.** Trait objects are unsized types behind pointers, with dyn
  compatibility rules
  ([reference](https://doc.rust-lang.org/reference/types/trait-object.html),
  [dyn compatibility](https://doc.rust-lang.org/reference/items/traits.html#dyn-compatibility)).
  Rust has no way to name the hidden type; `Any` gives downcasting.
- **Swift.** An existential `any P` holds a small value inline, and carries
  type metadata and witness tables.
  - All protocols can be used as existentials
    ([SE-0309](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0309-unlock-existential-types-for-all-protocols.md)).
  - Constrained existentials fix associated types
    ([SE-0353](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0353-constrained-existential-types.md)).
  - An existential passed to a generic parameter is opened implicitly
    ([SE-0352](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0352-implicit-open-existentials.md)).

  Swift's unspecialized generics use the same witness tables. Its runtime
  builds the tables of generic instances at run time and caches them, which
  is the first unresolved question here.
- **Haskell.** An existential data constructor packs a dictionary, and a
  pattern match opens it. A type variable that would leave the match is an
  error
  ([GHC guide](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/existential_quantification.html)).
  `unpack` is this elimination as a scope.
- **Go.** An interface value is a type or method table with a data pointer.
  Satisfaction is structural, and type assertions are built in
  ([spec](https://go.dev/ref/spec#Interface_types)).
- **Dafny.** Trait methods are dispatched on objects, and each
  implementation is checked against the trait's specifications. Facts come
  only through those specifications, as here outside an unpack.

## Unresolved questions

All are recorded with options and recommendations in
[issues/trait-values.md](../../issues/trait-values.md).

1. **Durable dictionaries.** A trait value keeps its dictionary addresses
   after the code that packed it returns.

   A dictionary for an implementation resolved at compilation is a
   constant. Three kinds are not:
   - one built at run time, such as the dictionary for `Pair<T>: Show`
     with a `T` from an unpack;
   - an instance in a development build's generic code;
   - an instance in a `move` closure that captures values of an unpacked
     type and is packed.

   Code that repacks in a loop, as `d = twin(d)` with `Pair<X>: Show`,
   makes a new type on every pass. That is the type growth `gen.recursion`
   rejects statically, here moved to run time.

   Options:
   - a trusted runtime cache of instantiated dictionaries (as Swift does),
     with the growth unbounded;
   - restricting `pack!` to implementations resolved at compilation, with a
     marker on generic signatures whose bodies pack;
   - storing such dictionaries in the trait value's own allocation.

   No recommendation is made in the RFC. Blocks the implementation of
   `gen.dyn.compile`, and the verdict of `pack-generic.open`.
2. **Spelling.** Alternatives to the proposed spelling, which needs the
   parser:
   - the binder form `dyn<S: B> F`;
   - `pack!(e)`;
   - `d.unpack<T>()` with a binding type argument, against
     `using <T> b = d.unpack();`;
   - the names of the three scopes.
3. **Inline storage.** Whether `F` may also be an inline buffer with a
   size proof. Blocks nothing in this RFC.
4. **Model.** Opaque, as proposed, or transparent later. Blocks nothing
   now; a transparent model would be a separate RFC.
5. **Forwarding implementations.** Whether a program may write
   `impl Show for dyn<S: Show> Box<S>` by unpacking. This needs orphan
   rules for trait value types. Blocks nothing now.
6. **Downcasting.** Out of scope. A downcast that returns a proof that the
   hidden type equals a given one needs a type identity in the dictionary,
   and a rule for it.

**Implementation sequence.**

1. The Lean core: the existential type, its introduction and elimination,
   the scope and escape checks, opaque snapshots, and soundness, with core
   litmus programs.
2. The compiler's core checker, checked against the Lean core.
3. Elaboration of the surface forms, the method call, and the class and
   layout checks.
4. Erasure and the dictionary layout for both profiles.

Each package case here becomes a compiler test once the stage it needs is
built.
