# RFC 0021: Trait values in the core calculus

- **Status:** draft
- **Issue:** issues/trait-values-core-shape.md
- **Supersedes:** none

## Summary

RFC 0012 accepted trait values, `Any<|S: B| Body>`, and revised
`core.syntax.none` to say that the core has "an existential type with an
introduction and a statement that eliminates it by binding type variables for
a block". It did not say what those forms are or how chapter 13 checks them.
This RFC does, in chapter 13's own terms: places, contents, holds, join
points and steps. It adds one type, one value form and one statement to the
core, reuses `pack`, and adds one kind of resource step. Destructuring
through `&` and `&mut`, logical trait values (`gen.any.held`) and logical
binders need no further forms.

It changes no source rule of chapter 23. It revises `core.syntax.types`,
`core.syntax.statements`, `core.syntax.steps`, `core.syntax.none`,
`core.dyn.erasure` and `core.dyn.steps`, and adds the rules of
[spec/24-proposed-core-trait-values.md](../../spec/24-proposed-core-trait-values.md).

Nothing in this RFC has run. The forms are close to what build PR #107
implemented in the Lean core and the Rust core (`existIntro`, `existOpen`,
`existOpenAt`); the differences are listed under [Alternatives](#alternatives).

## Motivation

The owner's order of work puts the core conformance task
([issues/core-conformance.md](../../issues/core-conformance.md)) first: the
compiler's core and the Lean model are being brought back to chapter 13 as
written, and the audit that started it found 70 statement forms where the
chapter has about 30. Trait values must land in that core without repeating
the drift. Today chapter 13 names trait values in one sentence, so a build
of them can only invent forms, which is what #107 had to do:

- `existOpen` destructures an *operand* by value;
- `existOpenAt` destructures a *place* by `&` or `&mut`, with a "payload
  hold" that its body releases.

Two forms do one job, and the second brings a mode and a special hold into a
core that, by `core.syntax.none`, knows no references. The source program
below needs all three of the core's views of a trait value: by value,
shared, and exclusive.

```
trait Show { fn show(&self) -> u32; fn bump(&mut self); }
type AnyShow = Any<|S: Show| Box<S>>;

fn look(d: &AnyShow) -> u32 { let AnyShow(b) = d; b.show() }
fn poke(d: &mut AnyShow) { let AnyShow(b) = d; b.bump(); }
fn eat(d: AnyShow) -> u32 { let AnyShow(b) = d; let n = b.show(); drop(b); n }
```

## Design

### The idea

A trait value is a place with one component, its payload, whose type
mentions the hidden types. Chapter 13 already opens places: `unpack` opens a
struct place into its fields, `case M p` exposes an enum's payload as the
place `p@V`, and `pack` closes. Opening a trait value is the same thing with
one difference: the payload's type mentions names that exist only while the
place is open. So the open is a block, like a `case` arm, and the names are
in scope in that block and nowhere else.

Everything else follows from rules chapter 13 already has:

- **By value** is moving the payload out of the open place.
- **By `&` and `&mut`** is opening a place that is itself only readable, or
  writable: a parameter held by `&` or `&mut`, or a name bound by `hold`.
  The payload place inherits that access. No mode is written on the open.
- **The scope rule** is lexical scoping plus join points: a join point or
  loop declared outside the block cannot mention a name introduced inside
  it, so nothing that mentions one can be passed out.
- **Model facts** are contents: a payload that was not written leaves the
  trait value's content as it was; one that was written makes it a new
  variable.

### Core syntax

```
T ::= ..
    | Any<|S: I + .., a: A, ..| T>             a trait value type (core.any.type)

r ::= ..
    | Any<|..| T>[C..; t..](o)                 construct, with every witness written (core.any.construct)

s ::= ..
    | open p as <S.., a..> { s }               open a trait value place for a block (core.any.open)
    | pack p; s                                close it again (core.any.close)

g ::= ..                                       a resource step
    | Any<|..| T>[C..; t..](k)                 construct a trait value whose body holds a permission
```

`pack p` without `using` is the existing statement; for an open trait value
place it is the close of `core.any.close`.

### The three source destructures

For the three functions of the motivation, elaboration writes:

```
fn look(d: & AnyShow) -> (val u32) {
    open d as <S> {                            // d is lent(&): d@any is only read
        hold r = Box::get<S>(&d@any) -> ();    // the Box's accessor, as for any Box<S>
        n := Show::show<S>(&r);
        release r;
        pack d;                                // d@any was not written: d keeps its entry content
        return (n)
    }
}

fn poke(d: &mut AnyShow) -> (val ()) {
    open d as <S> {                            // d is lent(&mut): d@any may be written
        hold r = Box::get_mut<S>(&mut d@any) -> ();
        () := Show::bump<S>(&mut r);
        release r;
        pack d;                                // d@any was written: d's content is a fresh variable
        return ()
    }
}

fn eat(d: AnyShow) -> (val u32) {
    open d as <S> {
        var b: Box<S>;
        b := move d@any;                       // d is now moved-out
        hold r = Box::get<S>(&b) -> ();
        n := Show::show<S>(&r);
        release r;
        () := drop<Box<S>>(move b);
        end b;
        return (n)
    }
}
```

A `let` destructure in the middle of a source block puts the rest of that
block inside the `open`; the end of the source block is a jump to a join
point declared before the `open`, so `gen.any.scope` is the ordinary
scoping of that join point's parameters.

A destructure nested in an enum payload opens the payload place: `case &p
of { V => open p@V as <S> { .. } }`. A destructure of a trait value held in
a field opens the field place.

### Construction

`Any<|S: Show| Box<S>>[Point; ](move b)` constructs from `b: Box<Point>`.
Every witness is written, so the core never infers one. The core checks the
witness rules of chapter 23 that make compilation and lifetimes sound
(`core.any.witness`), because chapter 13's checks apply to serialized core
input as well as to elaborated input.

A trait value whose body contains a permission, such as
`Held<Any<|S: Show| BoxIn<a, S>>>` = `Any<|S: Show| Held<BoxIn<a, S>>>`
(`gen.any.held`), is a logical trait value. Chapter 13 already makes the
construction of a logical struct holding a permission a resource step, so
constructing one of these is a step too. Taking it apart needs the scope, so
it goes through a place: `put` it in a place, `open` that place, and `take`
the payload out.

```
var h: Held<Node<a>>;
put h := k;
open h as <S> {
    take inner := h@any;                       // inner: Held<BoxIn<a, S>>
    ..                                         // inner is consumed before any exit
}
```

This is three statements where a dedicated form would be one, and the
erased code that contains them is rare; one form for both runtime and
logical trait values is worth more.

### Logical binders

`Any<|S: Show, a: AllocId| BoxIn<a, S>>` opens as `open d as <S, a> { .. }`.
`a` enters `L` as a fresh logical variable of type `AllocId` about which
nothing is known, as `gen.any.destructure.fresh` says. At construction the
witness of `a` is a term, checked by the kernel.

### Equality of trait value types

`gen.any.type` makes two source trait value types equal up to renaming
binders and with bounds compared as sets. The core compares them the same
way (`core.any.type`): binders are compared by position, and each binder's
bounds are a set. #107 instead compared them syntactically and relied on
elaboration choosing binder names from the type alone. That leaves a
correctness property of the core resting on an unchecked convention of
elaboration, and it rejects equal types in serialized core input written by
anything else. This RFC recommends comparing up to renaming; see the
decision issue.

### Run time

A trait value's run-time value is its erased payload together with the
identity of its witness list (`gen.any.compile`). `open` reads the identity
and runs the body compiled for that witness list. `pack p` has no run-time
effect. Construction stores the payload and the constant identity of its
witnesses. `p@any` is the payload's storage, whose layout does not depend on
the witnesses (`gen.any.layout`), so its address is the same for every
witness list.

## Rules

| Rule | Examples |
|---|---|
| `core.any.type` | `litmus-packages/core-any/equal-up-to-renaming.accept.json`, `litmus-packages/core-any/bound-mismatch.reject.json` |
| `core.any.construct` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/witness-without-impl.reject.json` |
| `core.any.witness` | `litmus-packages/core-any/rehide-destructured.accept.json`, `litmus-packages/core-any/compound-witness.reject.json` |
| `core.any.open` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/shared-open-keeps-content.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json`, `litmus-packages/core-any/write-through-shared-open.reject.json` |
| `core.any.close` | `litmus-packages/core-any/shared-open-keeps-content.accept.json`, `litmus-packages/core-any/exclusive-open-forgets-content.reject.json` |
| `core.any.exit` | `litmus-packages/core-any/consume-before-exit.accept.json`, `litmus-packages/core-any/linear-payload-leaks.reject.json` |
| `core.any.held` | `litmus-packages/core-any/held-open.accept.json`, `litmus-packages/core-any/held-linear-hidden.reject.json` |
| `core.any.dyn` | `litmus-packages/core-any/construct-and-open.accept.json` |
| `core.syntax.types` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json` |
| `core.syntax.places` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json` |
| `core.syntax.statements` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json` |
| `core.syntax.none` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json` |
| `core.dyn.erasure` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json` |
| `core.dyn.steps` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json` |
| `core.syntax.steps` | `litmus-packages/core-any/held-open.accept.json`, `litmus-packages/core-any/held-linear-hidden.reject.json` |

`core.any.dyn` states run-time meaning and has no rejected side: a
program it would reject is rejected by `core.any.open` or `core.any.construct`.
The revised rules of chapter 13 (`core.syntax.*`, `core.dyn.*` rows) are cited by the examples of the forms
they add.

The examples are package cases with paper source, as RFC 0012's are. They
are source programs, as the examples of chapter 13's other rules are, and
they also cite the chapter 23 rule a source checker would report. A program
that only a core checker can reject (a hand-written core program, such as an
`open` whose body falls through) is a Lean core litmus program, written with
the build.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One core type; equality up to renaming of binders |
| Contracts, logic and proofs | Opened logical binders are fresh variables in `L`. Proof terms at exits may use facts about opened names; only their propositions leave |
| Ownership and permissions | The open place is a home like any open place ([core.ctx.own](../../spec/13-core.md)); logical trait values are constructed by a step and taken apart through a place, so `take` and `put` stay the only ways a permission moves between a place and `L` |
| Erasure and runtime behavior | `open` dispatches on the witness identity; `pack` erases |
| Modules, compilation and caching | None beyond `gen.any.compile` |
| C interoperability | None: a trait value type is not FFI-safe (unchanged) |
| Diagnostics | Core errors only; source errors are chapter 23's |
| Trust model and Lean model | No new trust. `core.sound.statement` covers the new forms; the Lean core states `open` and `pack` as relations with the other chapter 13 judgements (core conformance step 1) |

## Alternatives

**Keep #107's forms.** `existOpen` on an operand and `existOpenAt` on a place
with a mode and a payload hold. They are sound as far as the tests reach,
but they are two forms for one job, and `existOpenAt` brings a mode and a
special hold into a core that has no references. Under this RFC #107's
`existOpenAt d &` is `open d` on a `&`-held place, and `existOpen` is
`open` followed by `move p@any`.

**Open an operand, not a place.** `open o as <S>(x: T) { s }` consumes a
value. It cannot express `&` and `&mut` destructures without references in
the core, and a library function `Ref<k, Any<..T>> -> Any<..Ref<k, T>>`
cannot be written either: it would be generic over the trait value type's
shape, which Proverb's generics cannot express.

**A separate form for logical trait values.** `open k as <S>(k2) { s }` on a
permission variable saves two statements in erased code but is a second
elimination form with its own rules.

**Let the body fall through.** `open p as <S> { s1 }; s2` with an implicit
end of scope needs the checker to forget what mentions `S` at the end of
`s1`. Ending every path with a jump puts that work on the join point's
signature, where chapter 13 already does it for `case`.

## Prior art

Existential types with a scoped `unpack`, as in Mitchell and Plotkin's
"Abstract types have existential type" (1988), are the standard
formulation. Rust has no existentials in its core (MIR); `dyn Trait` there
is an unsized type with a vtable pointer, which RFC 0012 rejected. Cyclone's
existential structs opened by pattern matching are closest to opening a
place: Grossman, "Existential types for imperative languages" (ESOP 2002),
shows why a mutable existential place must not let the witness change while
it is open. Here the witness never changes: writes go to the payload, whose
type is fixed by the open names, and `pack` re-forms the value with the same
witnesses.

## Unresolved questions

The owner's choices are in
[issues/trait-values-core-shape.md](../../issues/trait-values-core-shape.md):
the form of the open (one block-scoped place open, recommended), type
equality (up to renaming, recommended), and logical trait values (through a
place, recommended). None blocks the core conformance task; all three block
rebasing #107's core onto the conformed core.

**Implementation sequence.** After core conformance step 1 states chapter
13's judgements as Lean relations: state `open`, `pack` (for trait values),
construction and the step the same way; rewrite #107's `existOpen` and
`existOpenAt` as `open`; rewrite its 28 core programs, keeping each outcome;
then the Rust core under `cargo xtask diff-core`; then elaboration. Verified
by the Lean litmus run, `diff-core --fuzz`, and for each rule a weakened
checker that the suite notices.
