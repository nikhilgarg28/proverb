# RFC 0012: Trait values

- **Status:** draft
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
- a class, `Durable`, for type parameters whose dictionaries may be stored.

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
type AnyColumn = Any<|S: Column| Vec<S>>;      // one contiguous Vec; one dictionary for all its elements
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
Any<|S: Read + Write| Box<S>>                                  // two traits: one dictionary each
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
For a trait value, all three are values of opaque logical types that depend
only on the trait value type.

- Equal snapshots have equal models, and nothing else is known.
- After a construction, and after an exclusive or by-value destructure
  ends, the content is a new term with no facts about it.
- A shared destructure leaves the content as it was, because a `&` access
  returns what went in.

From outside, a `Vec` of trait values has a sequence of opaque values as its
model: its length is known, its elements are not. The object logic sees
only opaque types. The Lean model's semantics interprets the snapshot type
as a dependent pair of a type and a snapshot of the body. That pair sits one
universe up in the metatheory, not in the logic programs use.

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

- **Finding the hidden type.** The type of `e` is matched against the body
  to find each hidden type `C`, using only occurrences outside projections.
  A projection is never reversed, for the reason `ops.try.target` gives.
- **What `C` must satisfy**, where the constructor is written:
  - its implementations of the bound;
  - the bound's associated-type equalities;
  - `Discard`, unless the bound says `?Discard`. Otherwise a linear value
    could be wrapped in a value that may be dropped.
- **Ownership.** The constructor takes `e` by value.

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
fn handler<F: Handler<Needs = ()> + Durable>(f: F) -> AnyHandler { AnyHandler(Box::new(f)) }

hs.push(handler(move |ev| { .. }));
```

### Durable dictionaries

A trait value keeps the address of a dictionary for as long as it lives.
Every such dictionary must therefore exist for the whole run. It is either
a constant in the program, or a dictionary that another trait value already
refers to. That holds when each hidden type `C` given to a constructor is
**durable**:

- a type that mentions no type introduced by a destructure is durable, and
  its dictionaries are constants;
- a type introduced by a destructure is durable as itself, and its
  dictionaries are the ones its trait value refers to;
- a type parameter is durable only when its bound includes the class
  `Durable`;
- nothing else is durable. `Pair<T>` for a destructured `T` is not, and
  neither is a `move` closure that captures a value of type `T`. Their
  dictionaries would have to be built at run time.

```
fn wrap<C: Show + Durable>(c: C) -> AnyShow { AnyShow(Box::new(c)) }    // accepted
fn wrap2<C: Show>(c: C) -> AnyShow { AnyShow(Box::new(c)) }             // rejected: C is not Durable
```

**How `Durable` is checked.** It is a class: the compiler decides
membership, and a bound requests it. It is checked where a generic function
is instantiated:
- a concrete type satisfies it;
- a destructured `T` itself satisfies it;
- `Pair<T>` does not.

A dictionary passed for a `Durable` parameter is always a constant or an
existing one, so development builds, which pass dictionaries, never store
a temporary.

**Decorators.** A decorator wraps the trait value, not its contents:
`struct Logging { inner: AnyHandler }` is a closed type with a constant
dictionary. The cost is one more dispatch per call.

**Why reject rather than build.** Building such dictionaries at run time
would need a runtime cache with global state and no way to free memory, or a
dictionary stored with each value. A loop that wraps a value in `Pair`
again on every pass would grow types without bound, which `gen.recursion`
already rejects at compile time. The language can relax this later without
changing any accepted program.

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

Every key, and every destructured type, that a hidden type mentions must
therefore be mentioned by the trait value type itself. A key gets into the
type through the bound, as in `Handler<Needs = Alive(k)>`. The ordinary
rule then confines the trait value to that key's block.

**Permissions and lifetimes.** A hidden type that must be *given* `Alive(k)`
says so in `Needs`. A hidden type may instead *own* the permissions it uses,
as any struct may.

### Destructuring

The pattern `Any(p)`, or `Alias(p)`, matches every trait value, so it is
irrefutable. It may appear in `let`, in `match` and nested inside other
patterns. `Any::<T>(p)` also names the hidden types and logical values,
with one name per binder, in order.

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

**The hidden type inside the scope** satisfies its bound exactly as a type
parameter so bounded does inside a generic body. Its methods, contracts,
laws, associated types and logic functions are all available, and generic
code may be called with it. That includes generic methods of the bound.

**New names only.** A type a destructure introduces is distinct from every
other type, including the one introduced by another destructure of the same
trait value. A name in `Any::<..>` always introduces a new name, and a name
already in scope as a type is rejected there. So the meaning of a pattern
never depends on whether a name happens to resolve.

**One constructor.** A trait value has exactly one constructor, so the
pattern is irrefutable and `let` works. A type with several cases, some of
them existential, is an enum with trait value payloads.

### Scope

A destructured type is in scope until the end of the block that contains the
`let`, or the end of the `match` arm.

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

**Representation.** A trait value is the erased value of its body plus one
dictionary address for each trait of each binder's bound. A boxed trait
value with one trait is two words. A dictionary holds:
- the members of its trait, with every generic method compiled with
  dictionaries;
- the addresses of its supertraits' dictionaries;
- the dictionaries its associated-type bounds require;
- the layout and drop of the hidden type;
- the layout and drop of each associated type the bound leaves unfixed.

**Upcasting.** With one address per trait, upcasting to a subset or a
supertrait reads an existing dictionary and never builds one.

**Relation to development builds.** These dictionaries extend the ones that
development builds pass to generic code (`elab.dictionary`). The erased form
there uses layout callbacks per instance, and drop comes from a type's
class, so drop and the supertrait links are additions.

**Profiles.**
- Code checked with a destructured type is compiled with dictionaries in
  every profile. So is every generic function reached from it with that type
  among its arguments, directly or through other generic functions. No
  single type can replace it.
- A specialized instance of a function that contains a destructure keeps
  that scope in dictionary form.
- Other code is specialized in a release build as `elab.specialize` says.
- A dictionary passed for a `Durable` parameter is a constant or an existing
  one.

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
| `gen.dyn.pack` | `gen.any.construct`, `gen.any.durable` |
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
| `gen.any.construct` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/needs-names-lifetime.accept.json`, `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/needs-hides-lifetime.reject.json`, `litmus-packages/trait-values/construct-missing-impl.reject.json`, `litmus-packages/trait-values/construct-linear-into-discard.reject.json`, `litmus-packages/trait-values/bare-any-without-expected-type.reject.json` |
| `gen.any.durable` | `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/construct-generic-durable.accept.json`, `litmus-packages/trait-values/durable-call-with-hidden.accept.json`, `litmus-packages/trait-values/construct-generic-unmarked.reject.json`, `litmus-packages/trait-values/compound-around-hidden.reject.json` |
| `gen.any.keys` | `litmus-packages/trait-values/key-in-hidden-type.accept.json`, `litmus-packages/trait-values/key-in-hidden-type.reject.json`, `litmus-packages/trait-values/key-through-signature.reject.json` |
| `gen.any.destructure` | `litmus-packages/trait-values/mixed-handlers.accept.json`, `litmus-packages/trait-values/one-shot-job.accept.json`, `litmus-packages/trait-values/nested-in-enum.accept.json`, `litmus-packages/trait-values/generic-method-under-destructure.accept.json`, `litmus-packages/trait-values/binder-count-mismatch.reject.json` |
| `gen.any.destructure.fresh` | `litmus-packages/trait-values/self-twice-one-destructure.accept.json`, `litmus-packages/trait-values/two-destructures-differ.reject.json`, `litmus-packages/trait-values/name-already-in-scope.reject.json` |
| `gen.any.scope` | `litmus-packages/trait-values/facts-inside-scope.accept.json`, `litmus-packages/trait-values/facts-after-scope.reject.json`, `litmus-packages/trait-values/hidden-value-escapes.reject.json`, `litmus-packages/trait-values/closure-captures-hidden.reject.json` |
| `gen.any.fn-address` | `litmus-packages/trait-values/fn-address-concrete.accept.json`, `litmus-packages/trait-values/fn-address-under-destructure.reject.json` |
| `gen.any.no-impl` | `litmus-packages/trait-values/generic-after-destructure.accept.json`, `litmus-packages/trait-values/newtype-forwarding.accept.json`, `litmus-packages/trait-values/generic-takes-trait-value.reject.json`, `litmus-packages/trait-values/method-call-on-trait-value.reject.json` |
| `gen.any.compile` | `litmus-packages/trait-values/column-vec.accept.json`, `litmus-packages/trait-values/generic-method-under-destructure.accept.json` |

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
| Types and interfaces | A new type former with a binder, in the prelude. A new derived marker, `LayoutIndependent(P)`, checked against fields. A new class, `Durable`, for type parameters. Traits gain no new kind of member. What a caller can use follows from the scope rules. |
| Patterns | One new pattern, `Any::<T..>(p)`: irrefutable, and the only pattern that binds types. It works in `let`, `match` and nested patterns, with the scrutinee's mode. |
| Contracts, logic and proofs | Inside a destructure, contracts and laws apply to the hidden type as to a type parameter. Facts mentioning it end with its scope, with no projection. Snapshots, models and `Held` of trait values are opaque. |
| Ownership and permissions | A hidden type may hold permissions and borrows. What it must be given is in `Needs`. Every key or destructured type it mentions must be mentioned by the trait value type. The class follows the body, and construction requires `Discard` unless the bound says `?Discard`. |
| Erasure and runtime behavior | A boxed trait value with one trait is two words, and each further trait adds one. Dispatch is an indirect call. Every dictionary is a constant or an existing one, so there is no runtime cache and no allocation of dictionaries. |
| Modules, compilation and caching | Release builds keep dictionary-compiled code for what is reached from a destructure, and specialize the rest. Constant dictionaries are emitted once per implementation instance across the build. |
| C interoperability | No rule here admits a trait value into an `extern` signature, and `trust.abi` admits only the types it lists. |
| Diagnostics | Errors name the hidden type the programmer wrote, or "the hidden type of `d`" when unnamed, and the scope that introduced it. A layout error names the field or the type without the marker. A durability error names the compound type and suggests decorating the trait value instead. A method call on a trait value suggests destructuring. |
| Trust model and Lean model | The Lean core gains an existential type, its introduction, and a statement-level elimination binding type variables. The soundness statement extends to them, with opaque snapshots interpreted semantically. No trusted runtime component is added. |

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

1. **The `Durable` class.** Its name, whether a bound should request it or
   the compiler should infer it from function bodies (which would make
   checking depend on bodies), and its exact membership rule. Blocks the
   implementation of `gen.any.durable`.
2. **Several binders.** This RFC allows more than one binder in a trait
   value type, including logical ones. Recommendation: keep them, since
   logical binders cost nothing and the pattern names them in order.
3. **Inline storage.** A body that stores a small hidden type inline, with a
   proof at construction that it fits. A separate RFC.
4. **Later work that builds on this RFC**, each in its own RFC:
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
   durability.
4. Erasure and the dictionary layout in both profiles.

Each package case here becomes a compiler test once the stage it needs is
built.
