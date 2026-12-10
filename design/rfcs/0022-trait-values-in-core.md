# RFC 0022: Trait values in the core calculus

- **Status:** accepted
- **Issue:** issues/trait-values-core-shape.md
- **Supersedes:** none

## Summary

RFC 0012 accepted trait values, `Any<|S: B| Body>`, and revised
`core.syntax.none` to say that the core has "an existential type with an
introduction and a statement that eliminates it by binding type variables for
a block". It did not say what those forms are or how chapter 13 checks them.
This RFC does, in chapter 13's own terms: places, contents, holds, join
points and steps. It adds one type, one value form and one statement to the
core, reuses `pack`, and adds one kind of permission step. Destructuring
through `&` and `&mut`, logical trait values (`gen.any.held`) and logical
binders need no further forms.

It revises `core.syntax.types`, `core.syntax.places`,
`core.syntax.statements`, `core.syntax.steps`, `core.syntax.none`,
`core.check.put` and `core.check.take` (a logical trait value type counts
as a permission type), `core.dyn.state`, `core.dyn.erasure` and
`core.dyn.steps`, and adds the rules of
[spec/25-core-trait-values.md](../../spec/25-core-trait-values.md).
Writing the core rules exposed one gap in an accepted source rule:
`gen.any.keys` did not count a generic function's lifetime parameters as
keys ([issues/trait-values-key-parameters.md](../../issues/trait-values-key-parameters.md)).
[RFC 0053](0053-trait-values-amendment.md), accepted on 2026-12-10, closed
it with a general rule on open names, and replaced per-witness
specialization with member tables read from the value. This RFC states the
core for trait values as RFC 0053 amended them, and it depends on that RFC.
The owner chose the core's shape (C1 to C3 of the issue) on 2026-12-10.

Nothing in this RFC has run. Build PR #107 implemented earlier forms in the
old Lean core and Rust core (`existIntro`, `existOpen`, `existOpenAt`) and
was closed on 2026-12-10; the differences are listed under
[Alternatives](#alternatives).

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
  writable: a parameter held by `&` or `&mut`, a name bound by `hold`, or a
  path through one. The payload place has the access chapter 13 gives that
  path. No mode is written on the open.
- **The scope rule** is lexical scoping plus join points: a join point or
  loop declared outside the block cannot mention a name introduced inside
  it, so nothing that mentions one can be passed out.
- **Model facts** are contents: closing a place opened with read access
  keeps the trait value's content; closing one opened with `&mut` or owned
  access makes it a new variable, as `gen.any.model` says.

### Core syntax

```
T ::= ..
    | Any<|S: I + .., a: A, ..| T>             a trait value type (core.any.type)

r ::= ..
    | Any<|..| T>[C..; t..](o)                 construct, with every witness written (core.any.construct)

s ::= ..
    | open p as <S.., a..> { s }               open a trait value place for a block (core.any.open)
    | pack p using (); s                       close it again (core.any.close)

g ::= ..                                       a permission step
    | Any<|..| T>[C..; t..](k)                 construct a trait value of a logical trait value
```

`pack p using ()` is the existing statement; for an open trait value place
it is the close of `core.any.close`.

### The three source destructures

For the three functions of the motivation, elaboration writes:

```
fn look(d: & AnyShow) -> (val u32) {
    var n: u32;
    open d as <S> {                            // d is lent(&): d@any is only read
        hold r = Box::get<S>(&d@any) -> ();    // the Box's accessor, as for any Box<S>
        n := Show::show<S>(&r);
        release r;
        pack d using ();                       // read access: d keeps its content
        return (copy n)
    }
}

fn poke(d: &mut AnyShow) -> (val ()) {
    open d as <S> {                            // d is lent(&mut): d@any may be written
        hold r = Box::get_mut<S>(&mut d@any) -> ();
        () := Show::bump<S>(&mut r);
        release r;
        pack d using ();                       // &mut access: d's content is a new variable
        return ()
    }
}

fn eat(d: AnyShow) -> (val u32) {
    var n: u32;
    open d as <S> {
        var b: Box<S>;
        b := move d@any;                       // d is now moved-out
        hold r = Box::get<S>(&b) -> ();
        n := Show::show<S>(&r);
        release r;
        () := drop<Box<S>>(move b);
        end b;
        return (copy n)                        // d@any moved out: d is moved-out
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

A trait value whose body is a logical type, such as
`Held<Any<|S: Show| BoxIn<a, S>>>` = `Any<|S: Show| Held<BoxIn<a, S>>>`
(`gen.any.held`), is a logical trait value. (A run-time body with
permission fields, such as `BoxIn<a, S>`, does not make one.) Chapter 13
already makes the construction of a logical struct holding a permission a
permission step, so constructing one of these is a step too. `gen.any.held`
exempts it from `gen.any.layout` and `gen.any.compile`, and its `open`
erases; what it may hide is checked as for a run-time trait value. Taking it apart needs the scope, so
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

### Open names and `Closed` in the core

RFC 0053 defines what a trait value may hide by open names. The core checks
it too (`core.any.witness`), since chapter 13's checks apply to serialized
core input. So core signatures carry `Closed` in the bound of a type, const
or logical parameter and on a logical result. The core's open names are the
function's parameters not bounded `Closed`, the names bound by an enclosing
`open`, and the logical variables of `L` other than those bound as `Closed`
results of calls. A `using` key and a closure's parameter need no mention:
in the core they are logical variables of `L` or parameters like any other.

### Equality of trait value types

`gen.any.type` makes two source trait value types equal up to renaming
binders and with bounds compared as sets. The core gets the same equality
with no special comparison (`core.any.type`): binders have no names in the
type, the body refers to them by position, and each bound set is written in
one order that the checker enforces. Two trait value types are then equal
exactly when they are the same type, which for interned types is one
pointer comparison. A serialized core program that writes a bound set in
another order is rejected as ill-formed, not silently treated as a
different type. #107 instead compared types syntactically with names and
relied on elaboration choosing the names, an unchecked convention.

### Run time

In the core's semantics a trait value carries its witnesses, and `open`
binds the opened names to them in the frame, as a call binds type
arguments; a member used at an opened name runs that witness's impl. The
core already runs generic code this way, so trait values add no new kind of
run-time state there. Erasure then does what it does for shared generic
code: each witness becomes the addresses of its member tables, one for each
trait of each type binder's bound in bound order (`gen.any.compile`), with
the type record reachable from them. Construction stores the payload and
those addresses: statics for a closed witness, and the addresses the opened
value holds for a witness bound by an `open`. In the body of `open` a bound
type name is a type parameter of shared code, with its tables and record
read from the value. `pack p` has no run-time effect. `p@any` is the
payload's storage, whose layout does not depend on the witnesses
(`gen.any.layout`), so its address is the same for every witness. That the
tables agree with the witnesses is proved in erasure, not in the core.

## Rules

| Rule | Examples |
|---|---|
| `core.any.type` | `litmus-packages/core-any/equal-up-to-renaming.accept.json`, `litmus-packages/core-any/bound-mismatch.reject.json`, `litmus-packages/core-any/repeated-trait-bound.reject.json`, `litmus-packages/core-any/bundled-trait-bound.accept.json` |
| `gen.any.type` | `litmus-packages/core-any/repeated-trait-bound.reject.json`, `litmus-packages/core-any/bundled-trait-bound.accept.json` |
| `core.any.construct` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/rehide-supertrait.accept.json`, `litmus-packages/core-any/witness-without-impl.reject.json`, `litmus-packages/core-any/rehide-outside-bound.reject.json` |
| `core.any.witness` | `litmus-packages/core-any/rehide-destructured.accept.json`, `litmus-packages/core-any/compound-witness.reject.json`, `litmus-packages/core-any/key-via-lifetime-parameter.reject.json` |
| `core.any.open` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/logical-binder-open.accept.json`, `litmus-packages/core-any/open-enum-payload.accept.json`, `litmus-packages/core-any/write-through-shared-open.reject.json`, `litmus-packages/core-any/move-from-borrowed-field.reject.json` |
| `core.any.close` | `litmus-packages/core-any/shared-open-keeps-content.accept.json`, `litmus-packages/core-any/exclusive-open-forgets-content.reject.json` |
| `core.any.exit` | `litmus-packages/core-any/borrow-into-payload.accept.json`, `litmus-packages/core-any/consume-before-exit.accept.json`, `litmus-packages/core-any/linear-payload-leaks.reject.json`, `litmus-packages/core-any/hidden-type-leaves-open.reject.json`, `litmus-packages/core-any/held-linear-hidden.reject.json`, `litmus-packages/core-any/fn-address-at-opened.reject.json` |
| `core.any.held` | `litmus-packages/core-any/held-open.accept.json`, `litmus-packages/core-any/held-discard-dropped.accept.json`, `litmus-packages/core-any/held-without-permission-dropped.reject.json` |
| `core.any.kernel` | `litmus-packages/core-any/equal-snapshots-equal-models.accept.json`, `litmus-packages/core-any/models-unknown.reject.json` |
| `core.any.dyn` | `litmus-packages/core-any/construct-and-open.accept.json` |
| `core.syntax.types` | `litmus-packages/core-any/construct-and-open.accept.json` |
| `core.syntax.places` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/open-enum-payload.accept.json` |
| `core.syntax.statements` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/logical-binder-open.accept.json` |
| `core.syntax.steps` | `litmus-packages/core-any/held-open.accept.json` |
| `core.syntax.none` | `litmus-packages/core-any/construct-and-open.accept.json` |
| `core.check.put` | `litmus-packages/core-any/held-open.accept.json`, `litmus-packages/core-any/held-without-permission-dropped.reject.json` |
| `core.dyn.state` | `litmus-packages/core-any/construct-and-open.accept.json` |
| `core.dyn.erasure` | `litmus-packages/core-any/construct-and-open.accept.json`, `litmus-packages/core-any/held-open.accept.json` |
| `core.dyn.steps` | `litmus-packages/core-any/construct-and-open.accept.json` |

Some rows have no rejected example, deliberately. `core.any.dyn` and the
revisions of `core.dyn.erasure` and `core.dyn.steps` state run-time meaning
and reject nothing. The revisions of `core.syntax.*` add forms; a program
using them wrongly is rejected by the `core.any.*` check rules, whose rows
have the rejected examples. `core.any.held` says how a logical trait value
is taken apart; what it rejects is rejected by `core.any.exit`.

The examples are package cases with paper source, as RFC 0012's are. They
are source programs, as the examples of chapter 13's other rules are, and
they also cite the chapter 23 rule a source checker would report. A program
that only a core checker can reject (a hand-written core program, such as an
`open` whose body falls through) is a Lean core litmus program, written with
the build.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One core type, with binders by position and bound sets in one checked order; `Closed` in core signatures |
| Contracts, logic and proofs | Opened logical binders are fresh variables in `L`. Proof terms at exits may use facts about opened names; only their propositions leave |
| Ownership and permissions | The open place is a home like any open place ([core.ctx.own](../../spec/13-core.md)); logical trait values are constructed by a step and taken apart through a place, so `take` and `put` stay the only ways a permission moves between a place and `L` |
| Erasure and runtime behavior | `open` reads table addresses from the value and its body is shared code; `pack` erases |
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
the core. A function `Ref<k, AnyShow> -> Any<|S: Show| Ref<k, Box<S>>>`,
emitted per trait value type, does not help: its body needs a borrowed open
itself (or must be trusted), it needs a key from `enter`, and the `&mut`
form loses the write-back of the payload into the trait value.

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

The owner decided the choices of
[issues/trait-values-core-shape.md](../../issues/trait-values-core-shape.md)
on 2026-12-10: C1, one block-scoped open of a place; C2, binders by position
with bound sets in a checked order, which gives equality up to renaming as
plain equality; C3, logical trait values through a place. C4 (the key gap)
was settled more generally by RFC 0053.

Left for the build: the order on bounds is "their printed form", which is
precise only once the core's printed form of a bound is fixed for trait
value types; and how `Closed` on a logical parameter or result is carried
in the Lean and Rust core declarations.

**Review.** An independent review of the first draft found four blocking
problems (payload access taken from the root place alone; a hold on the
payload outliving the open; the key reading; the test for a logical trait
value) and eight smaller ones. All were addressed; the key reading became
RFC 0053. The revision to RFC 0053 and to the owner's C1 to C3 had
a fresh review on 2026-12-10, which read the current chapter 13 and its Lean
model and built or ran nothing. Fixed from it: `open` takes a place with its
own entry in `G`, as `unpack` does, so no enclosing place stays whole; the
access is recorded at the `open` and holds overlapping the place are not
released in the body; the exit rule names what must not mention an opened
name and says the opened logical variables leave `L`; `Closed` is checked
wherever a bound is (calls, steps, `enter`, function addresses, type
applications, impl selection); `absurd` and both forms of `return` are
covered. The owner then decided (2026-12-10) the order of a binder's bounds, which
the review found unstable under substitution in the first wording (sorting
by printed form flips or collides for `S: Into<X> + Into<Y>` at `X = Y`): a
binder names each trait at most once, and bounds sort by trait declaration.
This narrows `gen.any.type`; a bundling trait with both bounds as
supertraits is the workaround. The owner also decided (2026-12-10) that the core's run time
carries the witnesses in the value and `open` binds them as type arguments
are bound; tables belong to erasure, which proves them faithful as it does
for shared generic code. And (2026-12-10) that an accessor may return a borrow into the
payload whose type mentions no opened name, as `gen.any.scope` allows: the
`open` is then closed when the caller releases the borrow, as part of the
hold's restoration (`core.any.exit`). And (2026-12-10) that a logical trait
value is always a linear variable of `L`, opaque to the kernel, even when
its body holds no permission: one path through `put`, `open` and `take`,
no existential in the kernel and no larger universe (`core.any.held`,
`core.any.kernel`). With that, every question from the review is settled.

A second fresh review (2026-12-10) of these four changes found eight
problems, all fixed: the class of a logical trait value is the one
`gen.any.class` gives, not "every bound `Discard`"; a returned borrow
restores the content from the access recorded at the `open`, requires the
payload whole except for the returned places, passes the holds it depends
on, and closes the open innermost first on release; the core's machine
gains a witness cell and type bindings in frames, with logical witnesses
erased; `take`, `put` and the step list are revised for logical trait
values; the kernel's opaque type is indexed so that substitution gives the
same type as writing the closed type.

Examples added after the first review: re-hiding under a trait outside the
original bound (rejected) and under a supertrait (accepted), a function
address at an opened name, a borrow into the payload, the bound order, and
logical trait values with and without a linear class. The remaining cases
it asked for (`pack` with the payload moved out, an exit with a hold on the
payload, nested and repeated `open`, `Closed` at core calls) have no source
form distinct from existing cases and become core-level tests of the Lean
model in the build. Two existing cases (`linear-payload-leaks.reject`,
`move-from-borrowed-field.reject`) are also rejected by ordinary move rules;
the Lean tests will check that `core.any.exit` alone rejects their core form.
The review did not check how a `logic fn` body that
mentions a permission is checked in the core, nor the spike's `Exist`,
`Held` and `Layout` models.

**Implementation sequence.** On the chapter 13 pipeline, fresh: state the
type, construction, `open`, `pack` for trait values, the step and
`core.any.witness` as relations and in the executable checker of the Lean
core model (`lean/Proverb/CoreSpec`); port the 28 core programs of the
closed PR #107 as the starting corpus, keeping each outcome that the
accepted rules keep; then the Rust core (`core/src/chapter13`) under the
differential test against the model; then elaboration and erasure. Verified
by the Lean litmus run, the differential test, and for each rule a weakened
checker that the suite notices.
