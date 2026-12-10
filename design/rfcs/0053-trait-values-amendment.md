# RFC 0053: Trait values: tables, inferred layout, and what a value may hide

- **Status:** draft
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
3. **What a value may hide.** One notion, a *local name*, replaces "`using`
   key" in `gen.any.keys` and `gen.any.prebuilt`. It closes the gap recorded
   in [issues/trait-values-amendment.md](../../issues/trait-values-amendment.md).
   `Prebuilt` may also bound a logical parameter.

The type, the constructor, the pattern, the scope rule, the classes, the
opaque model, `Held`, and the absence of implementations on trait value
types are unchanged.

Accepting this RFC authorizes the revisions in
[chapter 53](../../spec/53-proposed-trait-values-amendment.md) and the
changes to decided examples listed under "Changes to decided examples".
The owner chose each of the three directions on 2026-12-10 (the issue's
log); this RFC makes them precise. Nothing here has been parsed, checked or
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
any `Logical` type (`ops.using`), and a logical value introduced by a
destructure is hidden the same way.

```
fn stash<a: AllocId>(x: BoxIn<a, Point>) -> AnyShow { AnyShow(Box::new(x)) }

fn spill(keep: &mut Vec<AnyShow>, p: Pool) {
    let Any::<b, B>((alloc, v)) = p;              // b: an AllocId local to this block
    keep.push(stash(make_box::<b>(..)));          // b leaves its block inside keep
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

### Local names and closed types

A **local name** is one of:

- a `using` key;
- a type or a logical value introduced by a destructure;
- a type parameter or a logical parameter of an enclosing declaration whose
  bound does not include `Prebuilt`.

A name bound to a logical term mentions what the term mentions. A type or a
logical value is **closed** when it mentions no local name.

The first two kinds are local to a block. The third is local in effect: a
function cannot know what its caller put in a parameter, and a caller may
put a block's name there.

### `Prebuilt`

`Prebuilt` is the class of closed types and closed logical values. A bound
requests it, on a type parameter as in RFC 0012 or on a logical parameter:

```
fn wrap<C: Show + Prebuilt>(c: C) -> AnyShow { AnyShow(Box::new(c)) }

fn make<a: AllocId + Prebuilt, A: Allocator<a> + Prebuilt>(alloc: A) -> Pool {
    Any((Box::new(alloc), VecIn::new()))
}
```

It is checked where a generic declaration is instantiated: the argument is
closed. A parameter bounded `Prebuilt` is not a local name, so it counts as
closed inside its declaration.

Which types may be type witnesses is unchanged: exactly a type introduced
by a destructure, or a type that mentions no type introduced by a
destructure and no type parameter except those bounded `Prebuilt`.

### What a trait value may hide

Every local name a witness mentions is mentioned by the trait value type
being constructed. When a type witness is exactly a type introduced by a
destructure, the local names it stands for are those of the trait value
type it came from, as before.

The witness of a logical binder is exactly a logical value introduced by a
destructure, which carries the local names of the trait value type it came
from, or a closed logical value.

```
fn wrap<k: Lifetime>(r: Ref<k, Set<u32>>) -> AnyShow { .. }            // rejected: k is local, AnyShow does not mention it
fn stash<a: AllocId>(x: BoxIn<a, Point>) -> AnyShow { .. }             // rejected: a is local
fn keep<k: Lifetime>(r: Ref<k, Set<u32>>)
    -> Any<|S: Handler<Needs = Alive(k)>| Box<S>> { .. }               // accepted: the type mentions k
fn make<a: AllocId + Prebuilt, A: Allocator<a> + Prebuilt>(alloc: A) -> Pool { .. }   // accepted: a is closed
fn rewrap(p: Pool) -> Pool { let Any::<b, B>(x) = p; Any(x) }          // accepted: b and B are exactly destructured
```

What this rejects beyond the two gaps: a function that hides a logical
parameter it could have hidden safely. Such a function adds `+ Prebuilt` to
the parameter, or shows it in the trait value type. No sound rule checked
one function at a time accepts more, since whether a logical parameter may
be a key depends on every `Scope` implementation in the program.

### Layout

The body holds no bound type name inline. "Holds inline" is the relation of
RFC 0045 (`types.decl.finite`): a type holds itself; a tuple and an array
hold their parts; `S<A..>` holds the arguments for the parameters that the
declaration `S` holds inline, computed to a fixed point over the
declarations; `Ptr<T>`, function types and logical fields hold nothing; an
associated type holds every part of its arguments.

| Body | |
|---|---|
| `Box<S>`, `Ref<k, S>`, `Vec<S>` | Accepted |
| `Option<Box<S>>`, `(Box<S>, u32)` | Accepted |
| `Holder<S>`, where `struct Holder<T> { b: Box<T>, tag: u32 }` | Accepted, with no declaration on `Holder` |
| `S`, `(S, u32)`, `[S; 4]`, `Option<S>` | Rejected |
| `Inline<S>`, where `struct Inline<T> { x: T }` | Rejected |

A library that starts holding a parameter inline can break a client's trait
value type, as it can already break a client's recursive type.

### Compilation

A trait value is the erased value of its body and, for each type binder and
each trait of its bound, the address of the witness's member table for that
trait. The witness's type record (size, alignment, drop glue) is reachable
from the trait value. The exact layout is implementation-defined.

A destructure is compiled once. In its scope a hidden type is compiled as a
type parameter of a shared body is (`elab.dictionary`), with its tables and
record read from the trait value. Dropping a trait value calls the body's
drop glue with the hidden types' records.

Every table a trait value refers to is a static. That holds because:

- an instance of a generic declaration that has a type parameter bounded
  `Prebuilt` is specialized, in every build profile, so a witness that
  mentions such a parameter is a concrete type where it is compiled;
- an instance reached with a type introduced by a destructure among its
  type arguments is shared, in every build profile, since that type is
  never known.

Other instances follow `elab.dictionary` and `elab.specialize`. The set of
accepted programs does not change.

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
| `litmus-packages/trait-values/user-holder.accept.json`, `erased-only-holder.accept.json` | The `derive` line is removed; cited rule `gen.any.layout.marker` is dropped |
| `litmus-packages/trait-values/logical-witness-arena.accept.json` | `make`'s parameter becomes `a: AllocId + Prebuilt` |
| `litmus-packages/trait-values/key-as-witness.reject.json` | Unchanged outcome; the expected message names a local name |

The rule `gen.any.layout.marker` is removed. The standard library's
`LayoutIndependent` declarations are not written.

## Rules

| Rule | Examples |
|---|---|
| `gen.any.layout` | `litmus-packages/trait-values/holder-inferred.accept.json`, `litmus-packages/trait-values/holder-inline.reject.json` |
| `gen.any.prebuilt` | `litmus-packages/trait-values/logical-parameter-prebuilt.accept.json`, `litmus-packages/trait-values/logical-parameter-prebuilt-key.reject.json` |
| `gen.any.keys` | `litmus-packages/trait-values/lifetime-parameter-in-type.accept.json`, `litmus-packages/trait-values/destructured-logical-rewrap.accept.json`, `litmus-packages/trait-values/key-through-lifetime-parameter.reject.json`, `litmus-packages/trait-values/logical-parameter-hidden.reject.json` |
| `gen.any.compile` | `litmus-packages/trait-values/column-vec.accept.json`, `litmus-packages/trait-values/generic-method-under-destructure.accept.json`, `litmus-packages/trait-values/generic-decorator.accept.json` |

`gen.any.compile` says how accepted programs are compiled, so it has no
rejected example, as in RFC 0012. Its examples are RFC 0012's.
`gen.any.layout.marker` is removed and has no row.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Prebuilt` may bound a logical parameter. The derive `LayoutIndependent(P)` is not added to the language. Trait value bodies are checked with the finite-types relation. |
| Contracts, logic and proofs | None. Models stay opaque (`gen.any.model`); a transparent model is separate design work. |
| Ownership and permissions | A trait value can no longer hide a key, or any other local name, through a generic function. |
| Erasure and runtime behavior | A trait value carries table addresses and no witness identity. A method call under a destructure is an indirect call. Destructures and the generic code they reach are shared bodies in every profile. |
| Modules, compilation and caching | A destructure compiles within its package. Functions with a `Prebuilt` type parameter are specialized in every profile. |
| C interoperability | None. A fixed table layout for a bridge is still future work. |
| Diagnostics | A layout error names the field that holds the hidden type inline. An error for a hidden local name names it, says where it is bound, and suggests showing it in the type or bounding the parameter `Prebuilt`. |
| Trust model and Lean model | No new trust. The Lean model of trait values is not yet written on the chapter 13 core; it models tables read from the value. The spike `spikes/any-lean/AnyLean/Gen.lean` substitutes only type parameters and should gain logical parameters to check the rule on local names. |

## Alternatives

**Keep per-witness specialization.** Direct calls that inline, at the cost
of whole-program compilation of each destructure and one copy per witness.
A release build could later specialize a destructure over a known set of
witnesses as an optimization on top of tables.

**Count lifetime parameters as keys** (C4(a) of the draft RFC 0022). Closes
the first program above. A key of another logical type, and a logical value
from a destructure, still pass through a generic function.

**Make every logical parameter local, with no `Prebuilt` for them.** Sound,
but a generic constructor that hides an allocator's identity, RFC 0012's
`make`, could not be written.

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
  its own table address. `T: 'static` is the counterpart of `Prebuilt` for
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
2. **The name `Prebuilt` on a logical parameter.** The name describes
   dictionaries, and a logical value has none. A rename would cover both
   uses. Blocks nothing.
3. **How a class on a logical parameter is represented** in the type checker
   and the core has not been examined. Blocks the build, not acceptance.

**Implementation sequence**, after acceptance and after tuple structs:

1. Extend the Lean spike with logical parameters and local names; check the
   two rejected programs above and `make`.
2. Revise the draft RFC 0022 (trait values in the core) to this RFC.
3. Build as vertical slices on the chapter 13 pipeline: the Lean core model,
   the core checker, the grammar and parser, the type checker, elaboration,
   then erasure with tables.

Each package case here becomes a compiler test once the stage it needs is
built.
