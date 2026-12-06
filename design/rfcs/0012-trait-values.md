# RFC 0012: Trait values

- **Status:** draft
- **Issue:** issues/trait-values.md
- **Supersedes:** none

## Summary

A trait value is a value of some type that implements a bound, together
with that implementation, where the type itself is not known statically.
This RFC adds trait value types `dyn<S: B> F`, the expression `pack e`
that makes one, and three `using` scopes, `unpack`, `unpack_mut` and
`unpack_owned`, that open one and name its hidden type for a block. It
revises `gen.no-dyn`, which today excludes trait values from the language.

Accepting it authorizes the rules of [chapter 23](../../spec/23-trait-values.md)
and the revised `gen.no-dyn`. It does not settle the questions in
[issues/trait-values.md](../../issues/trait-values.md). Nothing here has
been parsed, checked or run: the examples are paper fixtures.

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
struct Counter { seen: u64 }
impl Handler for Logger { type Needs = (); fn handle(&mut self, ev: u32) { self.lines += 1; } }
impl Handler for Counter { type Needs = (); fn handle(&mut self, ev: u32) { self.seen += ev as u64; } }

fn dispatch(hs: &mut Vec<dyn<S: Handler<Needs = ()>> Box<S>>, ev: u32) {
    for h in &mut hs {
        using b = h.unpack_mut<T>();         // T: Handler<Needs = ()>, new and local to the loop body
        b.handle(ev);
    }
}

fn setup() -> Vec<dyn<S: Handler<Needs = ()>> Box<S>> {
    let mut hs = Vec::new();
    hs.push(pack Box::new(Logger { lines: 0 }));
    hs.push(pack Box::new(Counter { seen: 0 }));
    hs
}
```

The repository already pays for the absence. The design of owning closures
records that a `Vec` of callbacks with different bodies needs trait values.
The asynchronous runtime design moves a scheduler's queue of tasks with
different result types into the trusted fiber layer for the same reason,
so the absence enlarges the trusted base. A library that wants to avoid a
copy of its code for every type it is used with, as an allocator passed by
dictionary does in other languages, has no way to ask for that in a
release build, which specializes everything.

## Design

### The type

`dyn<S: B> F` binds the type name `S` in `F`. `B` is a bound as written on a
type parameter: one or more traits, with associated-type equalities and
`?Discard`. `F` is a type that mentions `S`. A value of the type is a value
of `F[S := C]` for some type `C` that satisfies `B`, together with `C`'s
implementation of `B`.

```
dyn<S: Handler<Needs = ()>> Box<S>          // an owned handler on the heap
dyn<S: Show> Ref<k, S>                      // a borrowed one, valid while k is alive
dyn<S: Ord + ?Discard> BoxIn<a, S>          // possibly linear, in allocator a
dyn<S: Read + Write> Box<S>                 // two traits; one dictionary for both
```

A bare `dyn Show` is not a type. The binder is written because `F` is an
arbitrary type expression, which needs no type constructors as arguments:
`Box<_>` would be the first type with a hole in it.

**Layout.** `S` may occur in the erased form of `F` only behind an address:
as the target of `Ptr`, or inside a struct, such as `Box`, `BoxIn`, `Ref`
or `RefMut`, whose runtime fields mention it only so. The erased layout of
`F` is then the same for every `S`. A trait value is represented by that
layout and the address of a dictionary. `dyn<S: Show> S` and
`dyn<S: Show> (S, u32)` are rejected.

**Classes.** A trait value type has the classes `F` has when `S` is a type
parameter bounded by `B`. `S` is `Discard` unless `B` says `?Discard`, so
`dyn<S: Show> Box<S>` may be dropped and `dyn<S: Show + ?Discard> Box<S>`
is linear and must be unpacked and consumed. A trait value is `Copy` only
if `F` is `Copy` for every such `S`.

**Model.** Every type has one model (`types.logical.model`). The model of
a trait value is a value of an opaque logical type that depends only on
the trait value type, determined by the snapshot and related to nothing
else. From outside an unpack, a `Vec` of trait values has a sequence of
these as its model: its length is known, its elements are not. A shared
unpack keeps the model, because a `&` access returns what went in.

### Pack

`pack e` needs an expected trait value type, as a `try` block needs an
expected carrier. The type of `e` is matched against `F` to find `C`, and
`C: B`, with its associated-type equalities, must hold where `pack` is
written. `C` may be a type parameter, whose implementation is the one its
bound supplies, or a type introduced by an unpack.

```
fn wrap<C: Show>(c: C) -> dyn<S: Show> Box<S> { pack Box::new(c) }
```

A hidden type's lifetimes need no annotation. A handler that holds a
`Ref<k, u32>` needs `&Alive(k)` to read it, so its `Needs` is `Alive(k)`,
and only a trait value type that fixes `Needs = Alive(k)` accepts it. The
lifetime is visible in the type because the permission it needs is.

```
struct Peek<k: Lifetime> { r: Ref<k, u32> }
impl<k: Lifetime> Handler for Peek<k> {
    type Needs = Alive(k);
    fn handle(&mut self, ev: u32) needs(&Alive(k)) { .. }
}

let a: dyn<S: Handler<Needs = ()>> Box<S> = pack Box::new(p);         // rejected: Needs differs
let b: dyn<S: Handler<Needs = Alive(k)>> Box<S> = pack Box::new(p);   // accepted
```

### Unpack

A trait value is opened by a `using` statement (`ops.using`) with one of
three compiler-known scopes. Each names a new type, written in the place of
a type argument:

| Scope | Holds the trait value | Binds the name to |
|---|---|---|
| `d.unpack<T>()` | Shared, for the block | A read-only place of type `F[S := T]` |
| `d.unpack_mut<T>()` | Exclusively, for the block | An exclusive place of type `F[S := T]` |
| `d.unpack_owned<T>()` | Moves it in | A local of type `F[S := T]` |

Inside the block, `T` is a type satisfying `B`, exactly as a type parameter
bounded by `B` is inside a generic body: its methods, contracts, laws,
associated types and logic functions are all available, and generic code
may be called with it. `<T>` here introduces a name; a name already in
scope as a type cannot be used. It is the one place where a type argument
position binds, and `using` is the one statement where it may appear.

`T` is new: distinct from every other type, including the type that
another unpack of the same trait value introduces. Two trait values of the
same type therefore cannot be compared by a method that takes another
`Self`, while a method taking `Self` twice works inside one unpack.

The block is the extent of `T`, as it is of a `using` key (`ops.using.key`).
No value, proof or permission whose type mentions `T` leaves it, and a
fact in which any term has a type that mentions `T` is not known after it.
Conclusions that do not mention `T` survive:

```
trait Gauge {
    logic fn level(s: Self) -> Nat;
    fn read(&self) -> (n: u32) gives(@(n === Self::level(self)));
}

fn twice(g: &dyn<S: Gauge> Box<S>) -> (a: u32, c: u32) gives(@(a === c)) {
    using b = g.unpack<T>();
    let a = b.read();
    let c = b.read();
    (a, c)                      // a === level(*b) === c, proved before T goes out of scope
}
```

Ending the scope before the tail loses both facts, and the same function is
rejected. A proof `@(a === c)` built inside the block and returned from it
would carry the conclusion out, because its proposition does not mention
`T`.

`unpack_mut` ends as any exclusive hold does: the place is whole, and the
trait value keeps the same hidden type and implementation with the place's
final content. `unpack_owned` leaves the local to the ordinary rules: it
must be moved or consumed if `F[S := T]` is linear, and is dropped through
the dictionary otherwise. A value of `F[S := T]` cannot be moved out of
the block, but `pack` of it can, which is how upcasting is written:

```
fn widen(d: dyn<S: Ord> Box<S>) -> dyn<S: Eq> Box<S> {
    using b = d.unpack_owned<T>();
    pack b                      // T: Ord gives T: Eq
}
```

A by-value method on the hidden type is called by moving the value out of
the box inside an `unpack_owned`, which is all a one-shot callback needs:

```
trait Job { fn run(self) -> u32; }

fn finish(j: dyn<S: Job> Box<S>) -> u32 {
    using b = j.unpack_owned<T>();
    let t = Box::into_inner(b);  // a local of type T, of a size known at run time
    t.run()
}
```

### Method calls

`d.m(args)` on a trait value place, where the trait value type has no
method `m` and `m` belongs to a trait of `B` with receiver `&self` or
`&mut self`, means `{ using x = d.unpack<T>(); x.m(args) }` or the same
with `unpack_mut`. The ordinary escape rule applies to its result, so a
method returning `Self` or an associated type that `B` does not fix cannot
be called this way. A receiver taken by value is never called this way; it
needs the explicit form above.

```
for h in &mut hs { h.handle(ev); }   // the loop of the motivation, written with the method call
```

### No implementation of the bound

A trait value type does not implement the traits in its bound. Generic
code bounded by `Show` takes a trait value only by unpacking it and passing
the place, which gives the generic code a type with its full contracts.
An automatic implementation would need laws over the opaque model, which
cannot be proved.

### Compilation

A trait value is the erased value of `F` and the address of a dictionary.
The dictionary holds the members of `B` and its supertraits, including the
supertraits' dictionaries, the layout and drop of the hidden type, and the
layouts of the associated types `B` does not fix. It is the dictionary that
development builds already pass to generic code (`elab.dictionary`).

Code checked with a type introduced by an unpack is compiled with
dictionaries in every profile, together with the generic functions it
instantiates with that type, since no single type can replace it. Code
outside an unpack is specialized in a release build as `elab.specialize`
says, and a `pack` there points at a dictionary for a type known at
compilation.

The core gains an existential type, its introduction and an elimination
that binds a type variable in a statement. The core names `pack` and
`unpack` already open and close a struct place; the core forms for trait
values take other names, chosen with the Lean model.

## Rules

| Rule | Examples |
|---|---|
| `gen.no-dyn` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/bare-dyn.reject.json` |
| `gen.dyn.type` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/bare-dyn.reject.json` |
| `gen.dyn.layout` | `litmus-packages/trait-values/borrowed-value.accept.json`, `litmus-packages/trait-values/inline-hidden-type.reject.json` |
| `gen.dyn.class` | `litmus-packages/trait-values/drop-discard.accept.json`, `litmus-packages/trait-values/drop-linear.reject.json` |
| `gen.dyn.model` | `litmus-packages/trait-values/shared-unpack-keeps-model.accept.json`, `litmus-packages/trait-values/model-after-mut-unpack.reject.json` |
| `gen.dyn.pack` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/pack-generic.accept.json`, `litmus-packages/trait-values/needs-names-lifetime.accept.json`, `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/pack-missing-impl.reject.json`, `litmus-packages/trait-values/needs-hides-lifetime.reject.json` |
| `gen.dyn.unpack` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/one-shot-job.accept.json`, `litmus-packages/trait-values/unpack-outside-using.reject.json` |
| `gen.dyn.unpack.fresh` | `litmus-packages/trait-values/self-twice-one-unpack.accept.json`, `litmus-packages/trait-values/two-unpacks-differ.reject.json` |
| `gen.dyn.unpack.escape` | `litmus-packages/trait-values/facts-inside-scope.accept.json`, `litmus-packages/trait-values/facts-after-scope.reject.json`, `litmus-packages/trait-values/hidden-value-escapes.reject.json` |
| `gen.dyn.method` | `litmus-packages/trait-values/method-call.accept.json`, `litmus-packages/trait-values/method-call-by-value.reject.json` |
| `gen.dyn.no-impl` | `litmus-packages/trait-values/generic-after-unpack.accept.json`, `litmus-packages/trait-values/generic-takes-trait-value.reject.json` |
| `gen.dyn.compile` | `litmus-packages/trait-values/generic-method-under-unpack.accept.json`, `litmus-packages/trait-values/pack-runtime-dictionary.open.json` |

`gen.dyn.compile` says how accepted programs are compiled, not which are
accepted, so it has no rejected example. Its example will be meaningful
once a runner executes package cases in both profiles. The open case
`litmus-packages/trait-values/pack-runtime-dictionary.open.json` asks the
first unresolved question.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new type former with a binder. Traits gain no new kind of member, and no trait is excluded from bounds of trait values; what a caller can use follows from the escape rule. The type is not a type constructor applied to a hole. |
| Contracts, logic and proofs | Under an unpack, contracts and laws apply to the new type as to a type parameter. Facts mentioning it are dropped at the end of the block. The model of a trait value is opaque, so no new universe level enters the logic. |
| Ownership and permissions | A hidden type may hold permissions and borrows; what it needs to use them is in `Needs`, which a caller can only supply if the trait value type fixes it. The class follows `F` with an abstract `S`. A linear trait value must be unpacked and consumed. |
| Erasure and runtime behavior | Two words for a boxed trait value: data and dictionary. Dispatch is an indirect call through the dictionary. Values of a hidden type handled by value under an unpack have sizes known only at run time, as in development builds today. |
| Modules, compilation and caching | Release builds keep dictionary-compiled code for whatever is reached under an unpack, and specialize the rest. `pack`, `dyn` and the three scope names are reserved. |
| C interoperability | None. A trait value has no C type and cannot appear in an `extern` signature. |
| Diagnostics | Escape errors must name the hidden type the programmer wrote, the block that introduced it and the value or fact that would leave. A mismatch of associated types at `pack` shows both types, which for `Needs` is the permission the hidden type would need. |
| Trust model and Lean model | The Lean core gains an existential type, its introduction and a statement-level elimination binding a type variable, with the soundness statement extended to them. Durable dictionaries may need a trusted runtime component (first unresolved question). |

## Alternatives

**Keep the current design.** Mixed collections stay impossible outside
trusted code, and release builds give no way to opt out of specialization.

**Rust's form: `dyn T` as an unsized type.** It needs a `Sized` class with
implicit bounds and `?Sized` opt-outs, a rule keeping generic and by-value
methods out of the vtable (`where Self: Sized`), special handling for boxed
by-value callbacks, and an unsizing coercion between pointer types. The
sized existential needs none of these.

**A trait value implements its bound.** Rust provides `dyn T: T`. With
laws stated over models, an automatic implementation would need laws for
the opaque model. Unpacking gives generic code a real type instead.

**A transparent model**, the dependent pair of a model type and a value of
it. It would let logic see inside a trait value, at the cost of a higher
universe for every model that contains one.

**Inline storage**, `dyn<S: Show> Inline<N, S>` with a proof at `pack` that
`S` fits in `N` bytes on the target. It avoids an allocation per element
and is left as an unresolved question.

**A parameter mode only**, `x: &dyn Show` as an anonymous generic parameter
compiled with dictionaries. It is the case `unpack` covers when `F` is a
borrow, and gives no mixed collections.

**Enums** when the set of types is closed. They remain the better choice
then, since matches are exhaustive and facts survive.

**A library vtable** of function pointers over an untyped address, as in
Zig. Proverb has no casts, so it would be trusted code for every use.

## Prior art

- Rust's trait objects are unsized types behind pointers, with dyn
  compatibility rules ([reference](https://doc.rust-lang.org/reference/types/trait-object.html),
  [dyn compatibility](https://doc.rust-lang.org/reference/items/traits.html#dyn-compatibility)).
  Rust has no way to name the hidden type; `Any` gives downcasting.
- Swift's existentials `any P` hold small values inline, and carry type
  metadata and witness tables. Swift opened existentials for all protocols
  ([SE-0309](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0309-unlock-existential-types-for-all-protocols.md)),
  added constrained existentials that fix associated types
  ([SE-0353](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0353-constrained-existential-types.md))
  and implicit opening when an existential is passed to a generic parameter
  ([SE-0352](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0352-implicit-open-existentials.md)).
  Its unspecialized generics use the same witness tables. Swift builds the
  tables of generic instances at run time in a global cache, which is the
  first unresolved question here.
- Haskell's existential data constructors pack a dictionary, and a pattern
  match opens one; a type variable that would leave the match is an error
  ([GHC guide](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/existential_quantification.html)).
  `unpack` is this elimination as a scope.
- Go's interface values are a type or method table with a data pointer;
  satisfaction is structural, and type assertions are built in
  ([spec](https://go.dev/ref/spec#Interface_types)).
- Dafny dispatches trait methods on objects and checks each implementation
  against the trait's specifications. Facts come only through those
  specifications, as here outside an unpack.

## Unresolved questions

All are recorded with options and recommendations in
[issues/trait-values.md](../../issues/trait-values.md).

1. **Durable dictionaries.** A trait value keeps the address of its
   dictionary after the code that packed it returns. A dictionary for a
   type known at compilation is a constant. A dictionary for an instance
   built at run time, such as `Pair<T, T>: Show` for a `T` from an unpack,
   or any instance in a development build's generic code, is not. Options:
   a trusted runtime cache of instantiated dictionaries, never freed (as
   Swift does); restricting `pack` to implementations resolved at
   compilation, with a marker on generic signatures whose bodies pack; or
   storing such dictionaries in the trait value's own allocation.
   Recommendation: the runtime cache, as a named trust entry. Blocks the
   implementation of `gen.dyn.compile`.
2. **Spelling.** The binder form `dyn<S: B> F`, `pack e`, and
   `d.unpack<T>()` with a binding type argument, against
   `using <T> b = d.unpack();`. Blocks the parser.
3. **Inline storage.** Whether `F` may also be an inline buffer with a
   size proof. Blocks nothing in this RFC.
4. **Model.** Opaque, as proposed, or transparent later. Blocks nothing
   now; a transparent model would be a separate RFC.
5. **Downcasting.** Out of scope. A downcast that returns a proof that the
   hidden type equals a given one needs a type identity in the
   dictionary and a rule for it.

**Implementation sequence.** The Lean core first: the existential type,
its introduction and elimination, the escape check and soundness, with
core litmus programs. Then the compiler's core checker against it. Then
elaboration of the surface forms, the method call and the class and layout
checks, then erasure and the dictionary layout for both profiles. Each
package case here becomes a compiler test as the stage it needs lands.
