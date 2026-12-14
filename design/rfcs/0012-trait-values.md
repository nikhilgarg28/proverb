# RFC 0012: Trait values

- **Status:** accepted
- **Issue:** issues/trait-values.md
- **Supersedes:** none

## Summary

A trait value holds a value of some type that implements a bound, together
with that implementation. The type itself is hidden: it is not known
statically. This RFC adds:

- trait value types `Any<|S: B| Body>`;
- their constructor, `Any(e)`, which works like a tuple struct's constructor;
- the irrefutable pattern `Any::<T>(p)`, which takes a trait value apart
  in `let` or `match` and names its hidden type for a scope;
- a derived marker, `LayoutIndependent(T)`, for types whose runtime layout
  does not depend on a parameter;
- a class, `Prebuilt`, for type parameters whose dictionaries may be stored.

It revises `gen.no-dyn`, which today excludes trait values, and
`core.syntax.none`, so that the core has an existential type.

Accepting it authorizes the rules of [chapter 23](../../spec/23-trait-values.md)
and the two marked revisions. Questions left open are recorded in
[issues/trait-values.md](../../issues/trait-values.md). Nothing here has
been parsed, checked or run: the examples are paper fixtures. They depend on
two things not yet in Proverb:
- the `Box` declaration given under "Assumed library";
- tuple structs ([issues/tuple-structs.md](../../issues/tuple-structs.md)),
  in one example.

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

type AnyHandler = Any<|S: Handler<Needs = ()>| Box<S>>;

fn setup() -> Vec<AnyHandler> {
    let mut hs: Vec<AnyHandler> = Vec::new();
    hs.push(AnyHandler(Box::new(Logger { lines: 0 })));
    hs.push(AnyHandler(Box::new(Latest { last: 0 })));
    hs
}

fn dispatch(hs: &mut Vec<AnyHandler>, ev: u32) {
    for h in &mut hs {
        let AnyHandler(b) = h;          // b: an exclusive alias of a Box of the hidden type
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
- Release builds specialize everything, so a library that wants one copy of
  its code instead of one per type has no way to ask for it.

The same construct also covers a case no boxed design reaches: a whole
column of one hidden element type, dispatched once per column.

```
trait Column { fn sum(xs: &[Self]) -> u64; }
type AnyColumn = Any<|S: Column| Vec<S>>;      // one contiguous Vec; one hidden type for all its elements
```

## Design

### The type

`Any<|S: B| Body>` takes a function from types to types. The binder list
names the hidden types, and the body uses them.

- **Binders.** Each binder is either:
  - a runtime type with a bound, written as on a type parameter and naming
    at least one trait, with associated-type equalities and `?Discard`
    allowed; or
  - an opaque logical parameter (`a: AllocId`, `k: Lifetime`).

  A logical binder costs nothing at run time.
- **Body.** A runtime type in which every bound type name occurs at least
  once outside a projection.
- **A value** is a value of the body with each name replaced, together with
  the implementations of the bounds.

```
type AnyShow = Any<|S: Show| Box<S>>;                          // owned, on the heap
Any<|S: Show| Ref<k, S>>                                       // borrowed
Any<|S: Read + Write| Box<S>>                                  // two traits
Any<|S: Handler<Needs = Alive(k)>| Box<S>>                     // associated types fixed
Any<|S: Job + ?Discard| Box<S>>                                // a hidden type that may be linear
Any<|S: Column| Vec<S>>                                        // a column of one hidden element type
Any<|S: Show, a: AllocId| BoxIn<a, S>>                         // an allocator identity hidden too
```

**Name.** `Any` is a name in the prelude, not a keyword. In the type
namespace it is the one type former whose argument is a binder list with a
body. In the value namespace it is the constructor. A program may shadow it
as it may any prelude name.

**Equality.** Two trait value types are equal when two things hold:
- their binders have the same bounds, with the same traits, associated-type
  equalities and `?Discard`, in any order and with no supertraits added;
- their bodies are equal up to renaming the binders.

So `Any<|S: Ord| Box<S>>` and `Any<|S: Ord + Eq| Box<S>>` are different
types.

**A trait is not a type.** `Box<dyn Show>` and `Box<Show>` are rejected.

### Layout

A trait value must behave like any value without being opened: it is
stored, moved, passed and dropped. That needs one layout for every hidden
type. The rule therefore states the property directly: **the body's runtime
layout does not depend on any bound type name.** Erased parts never matter.
Moving, dropping and comparing snapshots then need nothing beyond what
follows.

The rest is declared rather than inferred. A struct or enum states, for
each parameter it keeps out of its layout, that its layout is independent
of that parameter:

```
#[derive(LayoutIndependent(T))]
struct Handle<a: AllocId, T> { at: Addr, tok: PointsTo<T>(at) }     // one address at run time
```

The compiler checks the claim against the type's own runtime fields. Each
field's type may mention the parameter only where that type is itself
`LayoutIndependent`:

- the built-in `Ptr` is;
- the standard `Box`, `BoxIn`, `Ref`, `RefMut`, `Vec` and `VecIn` declare it
  for their element parameter;
- a parameter that occurs only in erased fields may be declared.

A body meets the layout rule when every occurrence of a bound type name in
its runtime part is in such a position:

| Body | |
|---|---|
| `Box<S>`, `Ref<k, S>`, `Vec<S>` | Accepted |
| `Option<Box<S>>`, `(Box<S>, u32)` | Accepted: `Option` and tuples are laid out from their parts |
| `Holder<S>`, where `Holder` declares `LayoutIndependent(T)` | Accepted |
| `S`, `(S, u32)`, `[S; 4]` | Rejected |
| `Holder<S>`, where `Holder` declares nothing | Rejected |

The marker is a public commitment. A type that later stores its parameter
inline cannot keep it, and users' trait value types depend on it. That is
why it is declared and not inferred, and why a library's private fields
never decide which programs are accepted. Hidden types are always sized,
so a borrowed body is one address.

### Classes, snapshots and models

**Classes.** A trait value type has the classes its body has when each bound
type name is a type parameter so bounded. A bound type name is `Discard`
unless the bound says `?Discard`. So `Any<|S: Show| Box<S>>` may be dropped.
`Any<|S: Job + ?Discard| Box<S>>` is linear, and must be taken apart and
consumed.

**Snapshot, model and `Held`.** Each type has a snapshot
(`types.logical.snapshot`), one model (`types.logical.model`) and a `Held`.
For a trait value, the snapshot and the model are values of opaque logical
types that depend only on the trait value type. The `Held` is not opaque; it
is described below.

- Equal snapshots have equal models, and nothing else is known.
- After a construction, and after an exclusive or by-value destructure
  ends, the content is a new term with no facts about it. As after any
  write, facts about the earlier content, and snapshots captured before the
  destructure, stay true of that earlier content.
- A shared destructure leaves the content as it was, because a `&` access
  returns what went in.

From outside, a `Vec` of trait values has a sequence of opaque values as its
model: its length is known, its elements are not. The object logic sees
only opaque types. The Lean model's semantics interprets the snapshot type
as a dependent pair of a type and a snapshot of the body. That pair sits one
universe up in the metatheory, not in the logic programs use.

**`Held` is itself a trait value.** `Held<Any<|S: B| Body>>` is the logical
trait value type `Any<|S: B| Held<Body>>`. The `Held` of `Any(e)` is
`Any(held(e))`. Erased code builds and takes it apart with the constructor and
pattern above, under the same key, freshness and scope rules. It has no
runtime representation, so it needs no dictionary, no layout rule and no
`Prebuilt` witness. This is what lets an arena release trait values by its
erased walk (`mem.containers.release`):

```
type Node<a: AllocId> = Any<|S: Show| BoxIn<a, S>>;

logic fn dissolve_node<a: AllocId>(h: Held<Node<a>>, book: &mut Book<a>)
    gives(@(final(book).outstanding() + 1 === book.outstanding()))
{
    let Any::<S>(b) = h;                       // Held<BoxIn<a, S>>
    let inner = abandon(b.ptr) # (b.cell);     // Held<S>: S is Discard, so it may be dropped
    book.free(b.block, as_bytes(..));
}
```

At the hidden type the walk has exactly what the bound gives. Without
`?Discard`, `Held<S>` holds nothing linear and is dropped. With `?Discard`, the
bound must also give a way to end it, such as `Dissolve<a>`. A bound
`Job + ?Discard` alone cannot be released, and should not be: some of its
values hold obligations that nothing discharges.

An opaque `Held` was considered and rejected (decision 13 in the issue). It
cannot be released even for `Any<|S: Show| BoxIn<a, S>>`: the box's block
makes the `Held` linear whatever `S` is. Releasing through the dictionary
only when the bound includes `Dissolve` covers the second case and still
rejects the first. The Lean spike ([spikes/any-lean](../../spikes/any-lean/README.md))
proves all three rules sound and compares what each accepts.

The construction fact equates a destructured `S` with the witness in the
model. So a destructured type is only *not known* to equal another type
(`gen.any.destructure.fresh`). A fact that it differs from one would
contradict it.

### Construction

A trait value has exactly one constructor: the type itself, called as a
tuple struct's constructor is, with one argument. An alias of a trait value
type is its constructor too.

```
let d = AnyShow(Box::new(Point { x: 1 }));                    // the alias names the target
let e: AnyShow = Any(Box::new(Point { x: 1 }));                // bare Any takes the expected type
hs.push(AnyHandler(Box::new(Logger { lines: 0 })));
```

Bare `Any(e)` needs an expected trait value type. It can come from:
- a type annotation;
- a declaration;
- the type of a parameter at a call;
- the result type of the enclosing function.

The rest of the check:

- **Finding the witnesses.** The type of `e` is matched against the body
  to find a witness for each binder: a type `C` for a type binder, or a
  logical value for a logical binder (an `AllocId`, a `Lifetime`). Only
  occurrences outside projections are used, so a projection is never
  reversed, for the reason `ops.try.target` gives.
- **What a type witness `C` must satisfy**, where the constructor is written:
  - its implementations of the bound;
  - the bound's associated-type equalities;
  - `Discard`, unless the bound says `?Discard`. Otherwise a linear value
    could be wrapped in a value that may be dropped.
- **Ownership.** The constructor takes `e` by value.
- **What may be a witness.** Prebuilt dictionaries and the visibility of
  keys restrict this further, as set out below.

**Upcasting is construction again.** A destructured hidden type satisfies
any supertrait of its bound:

```
fn widen(d: Any<|S: Ord| Box<S>>) -> Any<|S: Eq| Box<S>> {
    let Any(b) = d;
    Any(b)
}
```

**Callbacks.** A `move` closure implements a one-method trait where a type
parameter with that bound is expected (`fn.closure.move.trait`). A small
helper with a bounded parameter therefore turns closures into trait values
under the existing rules:

```
fn handler<F: Handler<Needs = ()> + Prebuilt>(f: F) -> AnyHandler { AnyHandler(Box::new(f)) }

hs.push(handler(move |ev| { .. }));
```

### Prebuilt dictionaries

A trait value keeps the address of a dictionary for as long as it lives, so
every such dictionary must exist for the whole run. It is either a constant
in the program, or a dictionary that another trait value already refers
to. That holds when each type witness `C` given to a constructor is one of
these:

- **exactly a type introduced by a destructure**: its dictionaries are the
  ones its trait value refers to. This is how upcasting and re-wrapping
  work;
- **a type whose dictionaries are constants**: one that mentions no
  destructured type, and no type parameter except parameters bounded by
  `Prebuilt`.

Nothing else is a witness. `Pair<T>` for a destructured `T` is not, and
neither is a `move` closure that captures a value of type `T`: their
dictionaries would have to be built at run time.

**`Prebuilt` is a class for closed types.** A type has it when it mentions
no destructured type, no `using` key, and no type parameter that lacks it.
It is Rust's `T: 'static` extended to hidden types: nothing local to a
block. A bound requests it, and it is checked where a generic declaration
is instantiated:

- **Concrete types without keys** satisfy it: `Point`, `Vec<u32>`, and
  `Logged<Point>`.
- **A destructured `T` does not**, and neither does anything built around
  it.
- **A type that mentions a `using` key does not**, such as `Keep<k>`.

```
fn wrap<C: Show + Prebuilt>(c: C) -> AnyShow { AnyShow(Box::new(c)) }          // accepted
fn wrap2<C: Show>(c: C) -> AnyShow { AnyShow(Box::new(c)) }                   // rejected: C is not Prebuilt

fn logged<H: Handler<Needs = ()> + Prebuilt>(h: H) -> AnyHandler {
    AnyHandler(Box::new(Logged { inner: h, calls: 0 }))                       // accepted: Logged<H> is closed
}
```

The class closes two routes through which generic code could otherwise hide
what its callers pass in:

- **`Pair<C>` for a `C` that is secretly a destructured `T`.** A generic
  helper `pair_up<C: Prebuilt>` cannot be called with `T`, so no dictionary
  for `Pair<T>` is ever needed.
- **A caller's `using` key.** `wrap(Keep { r, .. })` is rejected, because
  `Keep<k>` is not `Prebuilt`. Without this, `wrap` would hide `k` in an
  `AnyShow`.

A destructured value can still be re-wrapped directly where it was opened:
`AnyShow(b)`.

**Compilation follows from closedness.** A generic function that builds a
trait value whose witness mentions a type parameter, such as `logged` above,
is specialized in every profile. Its witness is then a closed concrete type,
so every program constructs finitely many witness lists, and each
destructure can be compiled once for each of them (`gen.any.compile`).

**Decorators.** In generic code, a decorator wraps a `Prebuilt` parameter
(`Logged<H>`). Around an opened value, it wraps the trait value instead
(`Logged<AnyHandler>`), at the cost of one more dispatch per call.

**Why reject rather than build.** Building dictionaries at run time would
need one of two things: a runtime cache, with global state and memory that
is never freed, or a dictionary stored with each value. A loop that wraps a
value in `Pair` again on every pass would also grow types without bound,
which `gen.recursion` already rejects at compile time. The language can
relax this later without changing any accepted program. One such
relaxation is recorded as planned
([issues/frame-local-dictionaries.md](../../issues/frame-local-dictionaries.md)).
A trait value confined to a key's block in the current function cannot
outlive that frame, so it could use dictionaries built on the stack.

### Keys hidden in a type

A hidden type may mention a `using` key, for example a struct holding a
`Ref<k, ..>` lent in a `using` block. The escape rules (`ops.using.key`,
`gen.any.scope`) are checked on types. So a key that only the hidden type
mentions would leave its block as soon as the value passed through a
signature that does not show it:

```
fn store(v: &mut Vec<AnyShow>, d: AnyShow) { v.push(d); }

fn leak(v: &mut Vec<AnyShow>, set: &Set<u32>) {
    using r = set.lend();
    store(&mut v, AnyShow(Box::new(Keep { r, n: 0 })));   // rejected: Keep<k> mentions k, AnyShow does not
}
```

So every **dependency** of a witness must be mentioned by the trait value
type being constructed. The dependencies of a type are the `using` keys and
destructured types it mentions. A witness that is exactly a destructured
type is the one exception: its dependencies are those of the trait value
type it came from. Three things follow:

- **Re-wrapping and upcasting work.** The destructured type itself is being
  hidden again, so it need not appear.
- **A borrow it may carry stays visible.** Upcasting
  `Any<|S: Handler<Needs = Alive(k)> + Show| Box<S>>` to
  `Any<|S: Show| Box<S>>` inside `k`'s block is rejected, because the
  hidden value may hold `k`.
- **A `using` key cannot itself be hidden** as the witness of a logical
  binder.

A key gets into the type through the bound, as in
`Handler<Needs = Alive(k)>`, and the ordinary rule then confines the trait
value to that key's block.

**Permissions and lifetimes.** A hidden type that must be *given* `Alive(k)`
says so in `Needs`. A hidden type may instead *own* the permissions it uses,
as any struct may.

### Destructuring

The pattern `Any(p)`, or `Alias(p)`, matches every trait value, so it is
irrefutable. It may appear in `let`, in `match` and nested inside other
patterns. `Any::<T>(p)` also names the hidden types and logical values,
with one name per binder, in order. `_` leaves a binder unnamed. A named
logical value is a new logical variable, of which nothing is known beyond
its type.

```
let AnyShow(b) = &d;                     // shared: b aliases d's body; hidden type unnamed
let Any::<T>(b) = &mut d;                // exclusive; named T
let AnyShow(x) = d;                      // by value: d is consumed, x owns the body
let Any::<S, a>(x) = arena_value;        // two binders
match &s {
    Shape::Custom(Any::<T>(b)) => b.draw(),
    Shape::Circle(r) => ..,
}
```

**Modes.** The mode is the scrutinee's, as for any pattern. By value, the
trait value is consumed and nothing is restored. Under `&` or `&mut`, the
pattern binds aliases of the body, and the alias rules (`values.alias`)
govern them:
- their extent runs to the end of the block;
- exclusivity is as for any alias;
- an exclusive alias must be whole at exit.

When an exclusive or by-value destructure ends, the trait value's content
is a new opaque term.

**A hidden logical value inside the scope** works like a logical
parameter. For example, a destructured allocator identity `b` ties the
destructured allocator to the vector it allocates for:

```
type Pool = Any<|a: AllocId, A: Allocator<a>| (Box<A>, VecIn<a, u32>)>;

fn add(p: &mut Pool, x: u32) {
    let Any::<b, B>((alloc, v)) = p;     // b: a new AllocId; alloc: &mut Box<B>, B: Allocator<b>; v: &mut VecIn<b, u32>
    v.push(&mut *alloc, x);
}
```

**The hidden type inside the scope** satisfies its bound exactly as a type
parameter so bounded does inside a generic body. Its methods, contracts,
laws, associated types and logic functions are all available, and generic
code may be called with it. That includes generic methods of the bound.

**New names only.** A type a destructure introduces is not known to equal any
other type, including the one introduced by another destructure of the same
trait value. Nor is it known to differ from one. A name in `Any::<..>` always introduces a new name, and a name
already in scope as a type is rejected there. So the meaning of a pattern
never depends on whether a name happens to resolve.

**One constructor.** A trait value has exactly one constructor, so the
pattern is irrefutable and `let` works. A type with several cases, some of
them existential, is an enum with trait value payloads.

### Scope

A destructured type or logical value is in scope until the end of the block
that contains the `let`, or the end of the `match` arm.

- **Nothing mentions it afterwards:** no type, term, fact, capture or
  inferred type.
  - A term mentions it if its type does, or if it uses one of its members.
    So `T::K()`, of type `Nat`, does.
  - A `move` closure mentions it if a capture's type or its body does.
- **Linear values** and permissions whose type mentions it are consumed
  inside the scope.

**Facts.** The facts known after the scope are exactly these:
- the facts known before it;
- the facts established in it that mention neither the type nor a name
  local to the scope;
- the propositions of proofs that leave it.

No consequence of a fact that mentions the type is derived. A `return`, or
the tail of a function body, inside the scope discharges the function's
`gives` before the scope ends.

```
trait Gauge {
    logic fn level(m: ModelOf<Self>) -> Nat;
    fn read(&self) -> (n: u32) gives(@(n === Self::level(self)));
}

fn twice(g: &Any<|S: Gauge| Box<S>>) -> (a: u32, c: u32) gives(@(a === c)) {
    let Any(b) = g;
    let a = b.read();
    let c = b.read();
    (a, c)                              // a === level(b) === c, proved inside the scope
}
```

Ending the scope before the tail loses both facts, and that version of the
function is rejected. `return`, `break`, `continue` and `?` work as in any
block, because a destructure is a pattern, not a closure.

**Function addresses.** A function address whose type or generic arguments
mention a destructured type is rejected. A function pointer is one code
address (`fn.pointer`, `elab.dictionary`). Code for `show_all::<T>` exists
only in dictionary form, and needs `T`'s dictionary beside it.

### Implementations of the bound

A trait value type implements only two kinds of trait:
- `Model`, with its opaque model;
- a derived trait, through that trait's one blanket implementation.

No implementation may name a trait value type, and a trait value does not
implement its bound. So `d.show()` on a trait value is rejected. Its
methods are reached by destructuring, and generic code receives the
destructured type, which has its full contracts. An automatic
implementation would need the bound's laws for the opaque model, which
cannot be proved.

A program that wants direct calls writes a newtype with a forwarding
implementation. That is ordinary Proverb once tuple structs exist:

```
struct Shows(AnyShow);
impl Show for Shows {
    fn show(&self) -> u32 { let Shows(Any(b)) = self; b.show() }
}
```

### Compilation

**Decided strategy: specialization per witness.** A trait value is the
erased value of its body plus the identity of its witnesses, and each
destructure is compiled once for each witness list its type can hold. The
owner chose this over dictionaries for now (decision 14 in the issue). It
needs no runtime-sized storage, which the existing development compiler
never uses, and it reuses the release specializer in both profiles. The
witness lists are finite: each witness is an exact destructured type or a
`Prebuilt` type, which is closed after specialization (`mono_witness` in
the Lean spike). The cost is code size, one copy of each destructure per
witness, and the need to see the whole program.

**Dictionaries later.** The dictionary representation first proposed here
is recorded as planned work
([issues/trait-value-dictionaries.md](../../issues/trait-value-dictionaries.md)):
- one dictionary address for each trait of each binder's bound, so a boxed
  trait value with one trait is two words;
- a dictionary holding the trait's members, its supertraits' dictionaries,
  the dictionaries its associated-type bounds require, and the layout and
  drop of the hidden type and of each associated type the bound leaves
  unfixed;
- upcasting that reads an existing dictionary and never builds one;
- code checked with a destructured type compiled once, with dictionaries.

It needs runtime-sized stack slots and a mode of the generic compiler with
no per-instance adapter. The rules on witnesses (`gen.any.prebuilt`) already
make every such dictionary a constant or one another trait value refers to,
so the change would accept and reject the same programs.

**Profiles.**
- Every destructure is specialized for each witness list, in every profile.
- A generic function that builds a trait value, or that is reached with a
  destructured type among its arguments, is specialized in every profile.
- Other code is compiled as `elab.dictionary` and `elab.specialize` say.

**The core** gains three things:
- an existential type;
- its introduction;
- a statement that eliminates it by binding type variables for a block.

The pattern elaborates to that statement. The core's names `pack` and
`unpack`, which open and close a struct place, are unrelated. The core
forms for trait values get their own names with the Lean model.

### Assumed library

The examples use a `Box` that `std` declares but has not yet defined
(`std/boxed`). They assume:
- `Box<T: ?Discard>` is `Discard` exactly when `T` is, as `Option` is;
- `Box::new(x)` and `Box::into_inner(b)` exist;
- `Box` implements `Deref` and `DerefMut` to `T`;
- `Box` declares `LayoutIndependent(T)`.

If `Box` is declared otherwise, these examples change with it. One example
also uses a tuple struct (`struct Shows(AnyShow)`).

### Rule identifiers

Earlier drafts of this RFC, never accepted, used `gen.dyn.*` identifiers.
They are replaced here:

| Old | New |
|---|---|
| `gen.dyn.type` | `gen.any.type` |
| `gen.dyn.layout` | `gen.any.layout`, `gen.any.layout.marker` |
| `gen.dyn.class` | `gen.any.class` |
| `gen.dyn.model` | `gen.any.model` |
| `gen.dyn.pack` | `gen.any.construct`, `gen.any.prebuilt` |
| `gen.dyn.pack.keys` | `gen.any.keys` |
| `gen.dyn.unpack` | `gen.any.destructure` |
| `gen.dyn.unpack.fresh` | `gen.any.destructure.fresh` |
| `gen.dyn.unpack.escape` | `gen.any.scope` |
| `gen.dyn.fn-address` | `gen.any.fn-address` |
| `gen.dyn.no-impl` | `gen.any.no-impl` |
| `gen.dyn.compile` | `gen.any.compile` |
| `gen.dyn.method` | removed: no method calls on trait values |

The drafts' revisions of `ops.using` and `builtin.syntax` are withdrawn.

## Rules

| Rule | Examples |
|---|---|
| `gen.no-dyn` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/bare-dyn.reject.json` |
| `core.syntax.none` | `litmus-packages/trait-values/destructure-in-core.accept.json` |
| `gen.any.type` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/logical-binder.accept.json`, `litmus-packages/trait-values/bare-dyn.reject.json`, `litmus-packages/trait-values/body-only-projection.reject.json` |
| `gen.any.layout` | `litmus-packages/trait-values/borrowed-value.accept.json`, `litmus-packages/trait-values/column-vec.accept.json`, `litmus-packages/trait-values/user-holder.accept.json`, `litmus-packages/trait-values/inline-hidden-type.reject.json`, `litmus-packages/trait-values/holder-without-marker.reject.json` |
| `gen.any.layout.marker` | `litmus-packages/trait-values/user-holder.accept.json`, `litmus-packages/trait-values/erased-only-holder.accept.json`, `litmus-packages/trait-values/marker-false-claim.reject.json` |
| `gen.any.class` | `litmus-packages/trait-values/drop-discard.accept.json`, `litmus-packages/trait-values/drop-linear.reject.json` |
| `gen.any.model` | `litmus-packages/trait-values/shared-destructure-keeps-model.accept.json`, `litmus-packages/trait-values/two-values-equal-models.reject.json` |
| `gen.any.held` | `litmus-packages/trait-values/held-release-show.accept.json`, `litmus-packages/trait-values/held-release-dissolve.accept.json`, `litmus-packages/trait-values/held-linear-hidden.reject.json` |
| `gen.any.construct` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/needs-names-lifetime.accept.json`, `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/logical-witness-arena.accept.json`, `litmus-packages/trait-values/needs-hides-lifetime.reject.json`, `litmus-packages/trait-values/construct-missing-impl.reject.json`, `litmus-packages/trait-values/construct-linear-into-discard.reject.json`, `litmus-packages/trait-values/bare-any-without-expected-type.reject.json` |
| `gen.any.prebuilt` | `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/construct-generic-prebuilt.accept.json`, `litmus-packages/trait-values/generic-decorator.accept.json`, `litmus-packages/trait-values/construct-generic-unmarked.reject.json`, `litmus-packages/trait-values/compound-around-hidden.reject.json`, `litmus-packages/trait-values/generic-pair-around-hidden.reject.json`, `litmus-packages/trait-values/generic-wrapper-hides-key.reject.json` |
| `gen.any.keys` | `litmus-packages/trait-values/key-in-hidden-type.accept.json`, `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/key-in-hidden-type.reject.json`, `litmus-packages/trait-values/key-through-signature.reject.json`, `litmus-packages/trait-values/upcast-drops-key.reject.json`, `litmus-packages/trait-values/key-as-witness.reject.json` |
| `gen.any.destructure` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/one-shot-job.accept.json`, `litmus-packages/trait-values/nested-in-enum.accept.json`, `litmus-packages/trait-values/generic-method-under-destructure.accept.json`, `litmus-packages/trait-values/logical-witness-arena.accept.json`, `litmus-packages/trait-values/binder-count-mismatch.reject.json` |
| `gen.any.destructure.fresh` | `litmus-packages/trait-values/self-twice-one-destructure.accept.json`, `litmus-packages/trait-values/two-destructures-differ.reject.json`, `litmus-packages/trait-values/name-already-in-scope.reject.json` |
| `gen.any.scope` | `litmus-packages/trait-values/facts-inside-scope.accept.json`, `litmus-packages/trait-values/logical-witness-arena.accept.json`, `litmus-packages/trait-values/facts-after-scope.reject.json`, `litmus-packages/trait-values/hidden-value-escapes.reject.json`, `litmus-packages/trait-values/closure-captures-hidden.reject.json` |
| `gen.any.fn-address` | `litmus-packages/trait-values/fn-address-concrete.accept.json`, `litmus-packages/trait-values/fn-address-under-destructure.reject.json` |
| `gen.any.no-impl` | `litmus-packages/trait-values/generic-after-destructure.accept.json`, `litmus-packages/trait-values/newtype-forwarding.accept.json`, `litmus-packages/trait-values/generic-takes-trait-value.reject.json`, `litmus-packages/trait-values/method-call-on-trait-value.reject.json` |
| `gen.any.compile` | `litmus-packages/trait-values/column-vec.accept.json`, `litmus-packages/trait-values/generic-method-under-destructure.accept.json`, `litmus-packages/trait-values/generic-decorator.accept.json` |

Two rules have no rejected example, for different reasons:
- `gen.any.compile` says how accepted programs are compiled, not which are
  accepted. Its examples will mean something once a runner executes
  package cases in both profiles.
- The revision of `core.syntax.none` says what the core contains. It will be
  tested by core programs exported from the Lean model.

`bare-dyn.reject` is a semantic rejection. The parser reads `dyn` followed
by a path, so that the type checker can say what to write instead.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new type former with a binder, in the prelude. A new derived marker, `LayoutIndependent(P)`, checked against fields. A new class, `Prebuilt`, for closed types: nothing destructured, no `using` key. Traits gain no new kind of member. What a caller can use follows from the scope rules. |
| Patterns | One new pattern, `Any::<T..>(p)`: irrefutable, and the only pattern that binds types and hidden logical values. It works in `let`, `match` and nested patterns, with the scrutinee's mode. |
| Contracts, logic and proofs | Inside a destructure, contracts and laws apply to the hidden type as to a type parameter. Facts mentioning it end with its scope, with no projection. Snapshots and models of trait values are opaque. A trait value's `Held` is a logical trait value (`gen.any.held`). |
| Ownership and permissions | A hidden type may hold permissions and borrows. What it must be given is in `Needs`. Every dependency of a witness must be mentioned by the trait value type; a witness that is exactly a destructured type carries the dependencies of the trait value it came from. A `using` key cannot itself be hidden. The class follows the body, and construction requires `Discard` unless the bound says `?Discard`. |
| Erasure and runtime behavior | A trait value is its body and the identity of its witnesses. Each destructure is compiled once per witness list, so dispatch is a branch on that identity and there is no runtime cache or allocation (`gen.any.compile`, decision 14). Dictionaries are planned work. |
| Modules, compilation and caching | Release builds keep dictionary-compiled code for what is reached from a destructure, and specialize the rest. Generic functions that build a trait value from a witness mentioning a type parameter are specialized in every profile. Constant dictionaries are emitted once per implementation instance across the build. |
| C interoperability | No rule here admits a trait value into an `extern` signature, and `trust.abi` admits only the types it lists. An interoperability bridge would need a rule of its own, and a fixed dictionary layout. Because `gen.any.no-impl` forbids implementations naming a trait value type, a bridge's conversion traits for trait values must be derived traits with one blanket implementation, unless implementations on `Any` types are allowed later. |
| Diagnostics | Errors name the hidden type the programmer wrote, or "the hidden type of `d`" when unnamed, and the scope that introduced it. A layout error names the field or the type without the marker. A `Prebuilt` error names the destructured type or the key that makes a type not closed, and suggests decorating the trait value instead. A method call on a trait value suggests destructuring. |
| Trust model and Lean model | The Lean core gains an existential type, its introduction, and a statement-level elimination binding type variables and logical variables. The soundness statement extends to them, with opaque snapshots interpreted semantically. The first Lean slice should cover logical binders. The spike in `spikes/any-lean` already checks the release of `Held` (`gen.any.held`). No trusted runtime component is added. |

## Alternatives

**Spellings of the type.**
- `dyn<S: B> F`, with a binder in front of the type;
- `Box<dyn Show>` and `Box<any Show>`;
- `Dyn<Bound, Body>` with a hole marked by `_`, `it`, `?` or `Self`;
- `Dyn<S: Show, Box<S>>`;
- a declared `dyn struct`;
- `Dyn` paired with `Impl`.

The closure-binder form says that one binder governs the whole body. It
reads like Proverb's closure types, which already bind names, and extends
to logical binders. `Any` and `Some` (Swift's pair) say what the types
mean rather than how they are compiled.

**Ways to unpack.**
- `using` scopes with three named modes;
- a built-in `unpack!(mode d, |T, b| ..)` closure form, with literal closures
  treated as inline;
- `pack!` and `unpack!` as built-in forms or keywords;
- `pack` as an associated function.

The pattern needs no new statement, no closure rule and no named modes. It
is symmetric with the constructor, and `return`, `break` and `?` work
across it with no special rule.

**Method calls on trait values**, by a built-in rule or by implementations
of the bound on `Any` types. Either can be added later without breaking
programs. `Deref` cannot express it, because its `Target` would be the
hidden type.

**Rust's form: `dyn T` as an unsized type.** It needs four things a sized
existential does not:
- a `Sized` class, with implicit bounds and `?Sized`;
- a rule keeping generic and by-value methods out of the vtable;
- special handling of boxed by-value callbacks;
- an unsizing coercion.

**Dictionaries built at run time.**
- A global cache (Swift's approach) needs trusted global state, never frees
  memory, and contradicts the absence of ambient runtime state.
- A dictionary stored with each value needs an owning body and an allocator
  at construction.

Rejecting compound types around a hidden type avoids both. A later RFC can
add the second for owning bodies.

**Bodies restricted to a fixed list of pointer types.** That is simpler, but
it rules out columns (`Vec<S>`) and user-defined holders.

**Other names for the marker:** `Indirect`, `NonDirect`, `Uniform`,
`FixedLayout`. Each names a mechanism, reads as a negation, or needs
explaining. The marker is rarely written but often read in diagnostics, so
a self-explaining name was chosen.

**Enums** when the set of types is closed. They remain the better choice
then: matches are exhaustive, and facts survive.

**A library vtable** of function pointers over an untyped address, as in
Zig. Proverb has no casts, so every use would be trusted code.

## Prior art

- **Rust.** Trait objects are unsized types behind pointers, with dyn
  compatibility rules
  ([reference](https://doc.rust-lang.org/reference/types/trait-object.html),
  [dyn compatibility](https://doc.rust-lang.org/reference/items/traits.html#dyn-compatibility)).
  The hidden type cannot be named, and `Any` downcasting uses a hash-based
  `TypeId`.
- **Swift.** `any P` and `some P` are the dynamic and static existentials.
  An existential holds a small value inline and carries type metadata and
  witness tables.
  - [SE-0309](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0309-unlock-existential-types-for-all-protocols.md)
    opened existentials for all protocols.
  - [SE-0353](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0353-constrained-existential-types.md)
    fixes associated types.
  - [SE-0352](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0352-implicit-open-existentials.md)
    opens an existential implicitly when it is passed to a generic
    parameter. Proverb opens only explicitly.

  Swift's runtime builds the witness tables of generic instances on demand
  and caches them. Proverb rejects the programs that would need that.
- **Haskell.** An existential data constructor packs a dictionary, and a
  pattern match opens it. A type variable that would escape the match is an
  error
  ([GHC guide](https://downloads.haskell.org/ghc/latest/docs/users_guide/exts/existential_quantification.html)).
  The pattern here is that elimination, irrefutable, and allowed in `let`.
- **Scala.** Scala 2's `forSome` existentials were dropped in Scala 3. They
  combined subtyping, inference and implicit opening. Scala 3 kept type
  lambdas, polymorphic function types and `opaque` types. Proverb uses no
  subtyping, and opens and constructs only explicitly.
- **Go.** An interface value is a type or method table with a data pointer.
  Satisfaction is structural, and type assertions are built in
  ([spec](https://go.dev/ref/spec#Interface_types)).
- **Dafny.** Trait methods are dispatched on objects, and each
  implementation is checked against the trait's specifications. Facts come
  only through those specifications, as here outside a destructure.

## Unresolved questions

All are in [issues/trait-values.md](../../issues/trait-values.md).

1. **The `Prebuilt` class** (decided). It is a class for closed types,
   requested by a bound and checked where a declaration is instantiated.
   The name was chosen over `Durable`, `Static`, `Closed` and `Storable`;
   `Static` is left unclaimed for later uses.
2. **Several binders** (decided). A trait value type may have more than one
   binder, including logical ones, and the pattern names them in order.
3. **`Held` and `abandon`** (decided). A trait value's `Held` is a logical
   trait value over the body's `Held` (`gen.any.held`). It was chosen over an
   opaque `Held` and over dissolving through the dictionary, after the Lean
   spike compared the three.
4. **Dictionaries local to a frame.** A trait value whose type mentions a
   key from a block in the current function cannot outlive that frame, so
   it could use dictionaries built on the stack. That would let short-lived
   trait values hide compound types and types that are not closed. It is
   planned as a later extension
   ([issues/frame-local-dictionaries.md](../../issues/frame-local-dictionaries.md)).
5. **Inline storage.** A body that stores a small hidden type inline, with a
   proof at construction that it fits. A separate RFC.
6. **Later work that builds on this RFC**, each in its own RFC:
   - `Some<|S: B| Body>`, the static form, and how its hidden type is named
     at module level;
   - type-equality propositions with a cast along them;
   - `Typed` and `T::same::<U>()`, a `bool` whose contract gives type
     equality;
   - match guards;
   - tuple structs.

**Implementation sequence.**

1. The Lean core: the existential type, its introduction and elimination,
   the scope rules, opaque snapshots and soundness, with core litmus
   programs.
2. The compiler's core checker, checked against it.
3. Elaboration: the constructor, the pattern, the scope rules, layout and
   `Prebuilt`.
4. Erasure and the dictionary layout in both profiles.

Each package case here becomes a compiler test once the stage it needs is
built.
