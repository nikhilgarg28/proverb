# RFC 0053: Trait values: tables, inferred layout, and what a value may hide

- **Status:** proposed
- **Issue:** issues/trait-values-amendment.md
- **Supersedes:** none

## Summary

[RFC 0012](0012-trait-values.md) was accepted on 2026-12-07. Since then the
language gained shared bodies with type records and member tables for
generic functions, and RFC 0045 (finite types) gained a relation saying which
parameters a declaration holds inline. A review against that language found
one soundness gap and two rules that now duplicate or contradict other
mechanisms. This RFC amends three things and leaves the rest of RFC 0012 as
accepted:

1. **Compilation.** A trait value carries the addresses of its witnesses'
   member tables, and each destructure is compiled once. This replaces
   "compiled once for each witness list" (`gen.any.compile`, decision 14 of
   [issues/trait-values.md](../../issues/trait-values.md)).
2. **Layout.** The body must hold no bound type name inline, by the relation
   of RFC 0045. The marker `LayoutIndependent` and its rule
   `gen.any.layout.marker` are removed.
3. **What a value may hide.** One notion, an *open name*, replaces "`using`
   key" in `gen.any.keys` and `gen.any.prebuilt`. It closes the gap recorded
   in [issues/trait-values-amendment.md](../../issues/trait-values-amendment.md).
   RFC 0012's class `Prebuilt` is renamed `Closed`, since it now also
   bounds const parameters, logical parameters and logical results, which
   have no dictionary to build; the rule `gen.any.prebuilt` becomes
   `gen.any.closed`. Two consequences of tables are stated with it: a
   destructured type is hidden again only under its own bound's traits
   (`gen.any.construct`), and a logical trait value hides what a trait
   value may hide (`gen.any.held`).

The type, the pattern, the scope rule, the classes, the opaque model and
the absence of implementations on trait value types are unchanged.

Accepting this RFC authorizes the revisions in
[chapter 53](../../spec/53-proposed-trait-values-amendment.md) and the
changes to decided examples listed under "Changes to decided examples".
The owner chose each direction on 2026-12-10 (the issue's log); this RFC
makes them precise. A fresh adversarial review of the first draft found
that its list of local names missed closure parameters and that three
accepted programs needed tables that were not statics; this text answers
those findings. Nothing here has been parsed, checked or
run: every example is a paper fixture. RFC 0045 is accepted but is not on
this branch; this RFC depends on it.

## Motivation

### A key hidden through a generic function

`gen.any.keys` requires the trait value type to mention every `using` key
its witness mentions. Inside a generic function a lifetime parameter is not
a `using` key, so this is accepted today:

```
struct Keep<k: Lifetime> { r: Ref<k, Set<u32>>, n: u32 }
impl<k: Lifetime> Show for Keep<k> { fn show(&self) -> u32 { self.n } }
type AnyShow = Any<|S: Show| Box<S>>;

fn wrap<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShow {
    AnyShow(Box::new(Keep { r, n: 0 }))          // accepted by RFC 0012
}

fn leak(v: &mut Vec<AnyShow>, set: &Set<u32>) {
    using r = set.lend();
    v.push(wrap(r));                              // the key of r is now hidden in v
}
```

It is the decided rejection `key-through-signature.reject` with the
construction moved behind a generic function. Counting lifetime parameters
as keys would close this one program and not the problem: `Scope::Key` is
any `Logical` type (`ops.using`), and a list of the forms that bind a key
is open-ended.

A lifetime is usually introduced by a closure parameter (`life.scope`),
which is not a `using` key either:

```
fn leak(v: &mut Vec<AnyShow>, b: &Box<Set<u32>>) {
    b.shared(|k, r, alive| { v.push(AnyShow(Box::new(Keep { r, n: 0 }))); });   // accepted by RFC 0012
}
```

### A marker that restates an inferred fact

RFC 0012 has a holder declare `#[derive(LayoutIndependent(T))]`, so that a
library's private fields never decide which client programs are accepted.
RFC 0045 computes, for every declaration, which parameters it holds inline,
and uses it to accept

```
struct Boxed<T> { at: Ptr<T> }
struct Node { value: u32, children: Boxed<Node> }
```

So private fields already decide which client types are finite. The same
fact is then declared for trait values and inferred for finiteness.

### A compilation strategy chosen for a constraint that is gone

Decision 14 chose one copy of each destructure per witness list because the
development compiler had no storage of run-time size. Shared bodies now
have it. The per-witness strategy needs the whole program to compile one
destructure, which conflicts with checking and compiling a package once,
and it recompiles every destructure of a type when a program adds a
witness.

## Design

### Open names and closed types

An **open name** is a type variable, a const parameter or a logical
variable, with two exceptions: a parameter whose bound includes `Closed`,
and a logical result that its function declares `Closed`. The definition
is by exclusion, so no binding form can be missed. These are all open:

- a `using` key, and a parameter of a closure such as `k` in
  `|k, r, alive| ..`;
- a type or a logical value introduced by a destructure;
- a named logical result of a call, and a name bound by a pattern or by
  matching a proof;
- a type, const or logical parameter of an enclosing function,
  implementation or trait, and the `Self` of a trait.

`Self` in an implementation stands for the implementing type. A named
constant is not a variable, so it is not open.

A type **mentions** a name that occurs in it after aliases are expanded and
known associated types are replaced by their definitions. No rewrite is
applied first. A logical variable bound to a term mentions what the term
mentions. A closure type mentions what its captures' types and its body
mention. A type or a logical value is **closed** when it mentions no open
name.

Some open names are local to a block. The others are open in effect: a
function cannot know what its caller put in a parameter, and it cannot know
that a variable a call returned is not equal to a key.

### `Closed`

`Closed` is RFC 0012's `Prebuilt` under a new name: the class of closed
types and closed values. `Prebuilt` is no longer a name of the language.
Until acceptance the rule keeps its accepted identifier,
`gen.any.prebuilt`, in this RFC's tables and cases; on acceptance it is
renamed `gen.any.closed`. A bound requests
it on a type parameter, as in RFC 0012, or on a const or logical parameter.
A function may also declare a named logical result `Closed`:

```
fn wrap<C: Show + Closed>(c: C) -> AnyShow { AnyShow(Box::new(c)) }

fn new_arena() -> (a: AllocId + Closed, arena: Arena<a>)      // a trusted primitive: the identity is fresh

fn make<a: AllocId + Closed, A: Allocator<a> + Closed>(alloc: A) -> Pool {
    Any((Box::new(alloc), VecIn::new()))
}

fn pool() -> Pool {
    let (a, arena) = new_arena();
    make(arena)                                                 // a is closed: its function declared it so
}
```

On a parameter it is checked where the declaration is instantiated: the
argument is closed. On a result it is checked in the function's body: each
value returned for it is closed. A trusted declaration that declares one is
trusted for it, like the rest of its contract. A trait method's own
parameters are not bounded `Closed`: a method reached through a member
table has one compiled body, so it could not be compiled once per argument.
A trait's parameters, an implementation's and a function's may be.

A type witness is exactly a type introduced by a destructure, or mentions
no open name that is a type variable or a const parameter. This is RFC
0012's rule with `Self` and const parameters now covered.

### What a trait value may hide

Every open logical name a type witness mentions is mentioned by the trait
value type being constructed. When a type witness is exactly a type
introduced by a destructure, the open names it stands for are those of the
trait value type it came from, as before.

The witness of a logical binder is exactly a logical value introduced by a
destructure, or a closed logical value.

```
fn wrap<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShow { .. }            // rejected: k is open, AnyShow does not mention it
b.shared(|k, r, alive| { v.push(AnyShow(Box::new(Keep { r, n: 0 }))); })  // rejected: the closure's k
trait Show { fn erase(self) -> AnyShow { AnyShow(Box::new(self)) } }    // rejected: Self is an open type name
type AnyShowK<k: Lifetime> = Any<|S: Show| Box<S>>;
fn alias<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShowK<k> { .. }        // rejected: the expanded type does not mention k
fn keep<k: Lifetime>(r: Ref<k, Set<u32>>)
    -> Any<|S: Handler<Needs = Alive(k)>| Box<S>> { .. }               // accepted: the type mentions k
fn make<a: AllocId + Closed, A: Allocator<a> + Closed>(alloc: A) -> Pool { .. }   // accepted: a is closed
fn rewrap(p: Pool) -> Pool { let Any::<b, B>(x) = p; Any(x) }          // accepted: b and B are exactly destructured
```

What this rejects beyond the gaps: a function that hides a logical name it
could have hidden safely. It bounds the parameter or the result `Closed`,
or shows the name in the trait value type.

A logical trait value (`gen.any.held`) follows the same rules. RFC 0012
exempted it from `gen.any.prebuilt` because it has no dictionaries; but a
`Held` that hides a key escapes its block as a trait value does. So
`logic fn mk<C: Show>(h: Held<Box<C>>) -> Held<AnyShow>`, accepted by RFC
0012, now needs `C: Show + Closed`.

### Hiding a destructured type again

A witness that is exactly a destructured type satisfies a trait of the new
bound only when that trait is one of the bound it was destructured with, or
a supertrait of one. Its tables are then the ones the trait value already
refers to.

```
fn widen(d: Any<|S: Ord| Box<S>>) -> Any<|S: Eq| Box<S>> { let Any(b) = d; Any(b) }          // accepted: Eq is a supertrait of Ord

impl<T: Show> Describe for T { .. }
fn relabel(d: Any<|S: Show| Box<S>>) -> Any<|S: Describe| Box<S>> { let Any(b) = d; Any(b) }  // rejected: no table for Describe exists
```

Under RFC 0012's per-witness copies `relabel` was accepted. With tables it
would need a `Describe` table built at run time, which RFC 0012 rejects for
`Pair<T>` for the same reason. A program that wants it wraps the trait value
in a newtype and implements `Describe` for that. This is the one program
accepted by RFC 0012 that the compilation change rejects.

### Layout

The body holds no bound type name inline. "Holds inline" is the relation of
RFC 0045 (`types.decl.finite`): a type holds itself; a tuple and an array
hold their parts; `S<A..>` holds the arguments for the parameters that the
declaration `S` holds inline, computed to a fixed point over the
declarations; `Ptr<T>`, function types and logical fields hold nothing; an
associated type holds every part of its arguments; a trait value type holds
what its body holds. An associated type that the bound fixes by an equality
is replaced first.

The rule relies on one invariant, which holds today and which this RFC
states: the size, alignment and drop of a type depend only on the types it
holds inline.

| Body | |
|---|---|
| `Box<S>`, `Ref<k, S>`, `Vec<S>` | Accepted |
| `Option<Box<S>>`, `(Box<S>, u32)` | Accepted |
| `Holder<S>`, where `struct Holder<T> { b: Box<T>, tag: u32 }` | Accepted, with no declaration on `Holder` |
| `S`, `(S, u32)`, `[S; 4]`, `Option<S>` | Rejected |
| `Any<|T: Show| (Box<T>, S)>` | Rejected: the inner body holds `S` inline |
| `Inline<S>`, where `struct Inline<T> { x: T }` | Rejected |

A library that starts holding a parameter inline can break a client's trait
value type, as it can already break a client's recursive type.

### Compilation

A trait value is the erased value of its body and, for each type binder and
each trait of its bound, the address of the witness's member table for that
trait. From a table, the tables of the trait's supertraits and of the
bounds on its associated types are reachable. The witness's type record
(size, alignment, drop glue) is reachable from the trait value. The exact
layout is implementation-defined. This is the dictionary plan RFC 0012
deferred ([issues/trait-value-dictionaries.md](../../issues/trait-value-dictionaries.md)),
on the shared bodies the compiler now has.

A destructure is compiled once. In its scope a hidden type is compiled as a
type parameter of a shared body is (`elab.dictionary`), with its tables and
record read from the trait value. Drop glue for a trait value passes them
to the drop glue of its body.

Every table and record a trait value refers to is a static:

- A witness that is exactly a destructured type uses tables the trait value
  it came from already refers to (the section above).
- Any other witness mentions no open type or const name. Where it mentions
  a `Closed` parameter, the declaration is compiled once for each list of
  its `Closed` arguments, in every build profile. Those arguments are
  closed, so the witness is a concrete type there. The declaration may
  still be shared in its other parameters.
- Code whose type arguments mention a destructured type is shared in those
  arguments, in every build profile, since that type is never known.

So `fn tag<C: Show + Closed, X: Show>(c: C, x: &X) -> AnyShow`, called with
`C = Point` and a destructured `X`, is compiled for `C = Point` as a body
shared in `X`. Erasure today picks shared or specialized per instance; this
needs the choice per parameter.

```
fn dispatch(hs: &mut Vec<AnyHandler>, ev: u32) {
    for h in &mut hs {
        let AnyHandler(b) = h;
        b.handle(ev);              // one indirect call through h's table for Handler
    }
}
```

`dispatch` compiles in its own package and does not change when another
package constructs an `AnyHandler` from a new type.

### Changes to decided examples

Acceptance changes these decided cases of RFC 0012. None is changed by this
pull request.

| Case | Change |
|---|---|
| `litmus-packages/trait-values/holder-without-marker.reject.json` | Removed: the program is accepted (`holder-inferred.accept.json`) |
| `litmus-packages/trait-values/marker-false-claim.reject.json` | Removed with `gen.any.layout.marker` |
| `litmus-packages/trait-values/user-holder.accept.json` | The `derive` line is removed; it cites `gen.any.layout` only |
| `litmus-packages/trait-values/erased-only-holder.accept.json` | The `derive` line is removed, a function taking `Any<|S: Show| Handle<S>>` is added, and it cites `gen.any.layout` (logical fields hold nothing inline) |
| `litmus-packages/trait-values/needs-hides-lifetime.reject.json` | `keep`'s parameter becomes `k: Lifetime + Closed`, so that `gen.any.construct` alone rejects it |
| `litmus-packages/trait-values/logical-witness-arena.accept.json` | `make`'s parameter becomes `a: AllocId + Closed` |
| Every case of RFC 0012 that writes `Prebuilt` or cites `gen.any.prebuilt` | Writes `Closed` and cites `gen.any.closed`; outcomes unchanged |
| `litmus-packages/trait-values/key-as-witness.reject.json`, `key-in-hidden-type.reject.json`, `key-through-signature.reject.json` | Unchanged outcomes; the expected message names the open name, as the new cases do |
| `litmus-packages/trait-values/inline-hidden-type.reject.json` | Unchanged outcome; the expected message names what holds the hidden type inline |

The rule `gen.any.layout.marker` is removed. The standard library's
`LayoutIndependent` declarations are not written.

## Rules

| Rule | Examples |
|---|---|
| `gen.any.layout` | `litmus-packages/trait-values/holder-inferred.accept.json`, `litmus-packages/trait-values/holder-inline.reject.json`, `litmus-packages/trait-values/nested-trait-value-inline.reject.json` |
| `gen.any.prebuilt` | `litmus-packages/trait-values/logical-parameter-prebuilt.accept.json`, `litmus-packages/trait-values/prebuilt-result.accept.json`, `litmus-packages/trait-values/logical-parameter-prebuilt-key.reject.json`, `litmus-packages/trait-values/self-in-trait.reject.json`, `litmus-packages/trait-values/prebuilt-on-trait-method.reject.json` |
| `gen.any.keys` | `litmus-packages/trait-values/lifetime-parameter-in-type.accept.json`, `litmus-packages/trait-values/destructured-logical-rewrap.accept.json`, `litmus-packages/trait-values/key-through-lifetime-parameter.reject.json`, `litmus-packages/trait-values/logical-parameter-hidden.reject.json`, `litmus-packages/trait-values/closure-parameter-key.reject.json`, `litmus-packages/trait-values/closure-captures-key.reject.json`, `litmus-packages/trait-values/alias-ignores-parameter.reject.json` |
| `gen.any.construct` | `litmus-packages/trait-values/upcast.accept.json`, `litmus-packages/trait-values/rewrap-blanket-impl.reject.json` |
| `gen.any.held` | `litmus-packages/trait-values/held-release-show.accept.json`, `litmus-packages/trait-values/held-hides-parameter.reject.json` |
| `gen.any.compile` | `litmus-packages/trait-values/column-vec.accept.json`, `litmus-packages/trait-values/generic-method-under-destructure.accept.json`, `litmus-packages/trait-values/generic-decorator.accept.json` |

`gen.any.compile` says how accepted programs are compiled, so it has no
rejected example, as in RFC 0012. Its examples and the accepted examples of
`gen.any.construct` and `gen.any.held` are RFC 0012's.
`gen.any.layout.marker` is removed and has no row.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Closed` may bound a const parameter, a logical parameter and a logical result, and may not bound a trait method's own parameters. The derive `LayoutIndependent(P)` is not added to the language. Trait value bodies are checked with the finite-types relation. |
| Contracts, logic and proofs | None. Models stay opaque (`gen.any.model`); a transparent model is separate design work. |
| Ownership and permissions | A trait value, or a logical trait value, can no longer hide a key or any other open name through a generic function, a closure parameter, `Self` or an alias. |
| Erasure and runtime behavior | A trait value carries table addresses and no witness identity. A method call under a destructure is an indirect call. Destructures and the generic code they reach are shared bodies in every profile. |
| Modules, compilation and caching | A destructure compiles within its package. Declarations are compiled once per list of `Closed` arguments in every profile. |
| C interoperability | None. A fixed table layout for a bridge is still future work. |
| Diagnostics | A layout error names the field that holds the hidden type inline. An error for a hidden open name names it, says where it is bound, and suggests showing it in the type or bounding the parameter `Closed`. |
| Trust model and Lean model | No new trust. The Lean model of trait values is not yet written on the chapter 13 core; it models tables read from the value. The spike `spikes/any-lean/AnyLean/Gen.lean` substitutes only type parameters and should gain logical parameters to check the rule on open names. The claim that every stored table is a static has no model yet. |

## Alternatives

**Keep per-witness specialization.** Direct calls that inline, at the cost
of whole-program compilation of each destructure and one copy per witness.
A release build could later specialize a destructure over a known set of
witnesses as an optimization on top of tables.

**Count lifetime parameters as keys** (C4(a) of the draft RFC 0022). Closes
the first program above. A key of another logical type, and a logical value
from a destructure, still pass through a generic function.

**A list of local names** (keys, destructured names, parameters), as the
first draft had. It missed closure parameters, `Self` and call results
equal to a key; each new binding form would need an entry.

**Open by exclusion with no `Closed` on logical parameters or results.**
Sound, but RFC 0012's `make` could not be written, and an allocator
identity created at run time could never be hidden.

**Build a table at run time when a destructured type is hidden under
another trait.** It needs storage that lives as long as the value, which
RFC 0012 rejected for compound witnesses.

**Allow `Closed` on a trait method's parameter, callable only on a
concrete receiver.** A per-method exception of the kind Rust's dyn
compatibility rules are; a free function does the same job.

**Keep the marker, or keep it as an optional assertion.** Keeping it leaves
one fact stated two ways. An optional assertion, an error at the holder's
own definition when a later edit breaks the promise, can be added later
without changing any accepted program.

## Prior art

- **Rust.** `dyn Trait` values carry a data pointer and one vtable pointer;
  a vtable holds drop glue, size, alignment and the methods. Code that uses
  a `dyn Trait` compiles without knowing the implementing types
  ([reference](https://doc.rust-lang.org/reference/types/trait-object.html)).
  Rust admits one non-auto trait per object; here each trait of a bound has
  its own table address. `T: 'static` is the counterpart of `Closed` for
  types; Rust has no logical parameters.
- **Swift.** Existential containers carry type metadata and one witness
  table per protocol; generic code is compiled once over witness tables.
  This RFC's representation is that one, without inline storage and without
  tables built at run time.

## Unresolved questions

Decisions are in [issues/trait-values-amendment.md](../../issues/trait-values-amendment.md).

1. **Where the type record's address lives** (in each member table, or once
   beside the tables). It decides whether `Any<|S: Show| Box<S>>` is two
   words or three. It is implementation-defined here; the erasure work
   chooses, and nothing in the language depends on it.
2. **How a class on a logical parameter or result is represented** in the
   type checker and the core has not been examined. Blocks the build, not
   acceptance.
3. **Compiling a declaration per `Closed` argument list while sharing its
   other parameters** is not something erasure does today; its choice is
   per instance. Blocks the build of that case, not acceptance.

**Implementation sequence**, after acceptance and after tuple structs:

1. Extend the Lean spike with logical parameters and open names; check the
   rejected programs above and `make`.
2. Revise the draft RFC 0022 (trait values in the core) to this RFC.
3. Build as vertical slices on the chapter 13 pipeline: the Lean core model,
   the core checker, the grammar and parser, the type checker, elaboration,
   then erasure with tables.

Each package case here becomes a compiler test once the stage it needs is
built.
