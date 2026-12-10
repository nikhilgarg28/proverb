# 25. Proposed: trait values in the core calculus (RFC 0022)

**Every rule in this chapter is proposed by
[RFC 0022](../design/rfcs/0022-trait-values-in-core.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
[chapter 13](13-core.md), and the revisions at the end of this chapter apply.
The source rules they serve are those of [chapter 23](23-trait-values.md).

## Syntax

r[core.any.type]
The core type `Any<|I.., ..; A1, ..| T>` is a trait value type. It has one
type binder for each bound set `I..` and one logical binder for each logical
type `Aj`. Binders have no names in the type: `T` refers to a binder by its
position, and mentions every type binder outside a projection. A bound set
is a list of trait bounds, each with its associated type equalities (in the
order the trait declares its associated types), and `?Discard` or not. A
bound set names each trait at most once, and its bounds are in the order of
their traits' declarations: by package, then module path, then position in
the module. A type whose bound set is out of that order, or names a trait
twice, is not well formed. The order depends only on the traits, never on
their arguments, so substituting for the type parameters of a well-formed
type keeps it well formed and keeps the position of every bound, which is
the slot of its table ([core.any.dyn](#run-time)). Two trait value types are equal when they are the same type: with
positions for names and one order for bounds, this is equality up to
renaming of binders with bounds as sets ([gen.any.type](23-trait-values.md)),
and it is the equality of interned types. The printed form writes names for
the binders, `Any<|S1: I.., .., a1: A1, ..| T>`, and the rules below use
them. The type is a *logical trait value type* when `T` is a logical type
(such as `Held<U>`, [gen.any.held](23-trait-values.md)); otherwise it is a
*run-time trait value type*, and `T` meets
[gen.any.layout](23-trait-values.md) against the declarations in `D`. A
run-time body that has permission fields, such as `BoxIn<a, S>`, is still a
run-time trait value type.

r[core.any.construct]
`Any<|S: I.., a: A..| T>[C..; t..](o)` constructs a run-time trait value.
There is one witness `Ci` for each type binder and one term `tj` for each
logical binder, and `o` has the type `T` with each `Si` replaced by `Ci` and
each `aj` by `tj`. Each `Ci` satisfies the bounds of `Si` as
[core.check.trait](13-core.md) requires of a concrete or abstract receiver,
including the associated-type equalities, and is `Discard` unless the bound
has `?Discard`. A witness that is a name bound by an enclosing `open`
satisfies a trait only when that trait is in the bound of the binder it was
opened from, or is a supertrait of one
([gen.any.construct](23-trait-values.md)). Each `tj` is checked by the
kernel, `L |- tj : Aj`. The result is whole, with a fresh content variable.
A logical trait value is constructed by the permission step
`Any<|..| T>[C..; t..](k)`, whose argument `k` is a variable of `L` of
the substituted body type, removed from `L`; it has the same checks.

r[core.any.witness]
The witnesses of a construction meet [gen.any.closed](23-trait-values.md) and
[gen.any.keys](23-trait-values.md), read in the core as follows. A
parameter's bound in a core signature may include `Closed`, for a type
parameter, a const parameter and a logical parameter, and a logical result
may be declared `Closed`. An *open name* is a type parameter or const
parameter of the function whose bound does not include `Closed`; a type or
logical name bound by an enclosing `open`; and a logical variable of `L` or
a logical parameter of the function, other than a parameter whose bound
includes `Closed` and a variable bound as a `Closed` result of a call. A
variable that `let` binds to a term mentions what the term mentions. A type
or term is *closed* when it mentions no open name; types are compared after
associated types with known definitions are replaced.

- A type witness is exactly a name bound by an enclosing `open`, or mentions
  no open name that is a type or a const parameter.
- Every open logical name a type witness mentions is mentioned by the trait
  value type. A witness that is exactly a name bound by an `open` stands for
  the open names of the type of the place it was opened from.
- The witness of a logical binder is exactly a logical name bound by an
  enclosing `open`, or a closed term.
- `Closed` is a bound, and it is checked wherever a bound is: the argument
  given for a parameter whose bound includes `Closed` is closed at a call, at
  a permission step, at `enter`, at a function address
  ([core.check.fn-address](13-core.md)), at an application of a struct, enum
  or trait that declares the parameter, and where an impl with such a
  parameter is selected ([core.check.trait](13-core.md)). A name bound by an
  enclosing `open` is never closed, and a binder's bound set does not
  include `Closed`.
- At a `return`, the term returned for a result declared `Closed` is closed;
  a trusted declaration that declares one is trusted for it. The same holds
  for a `Closed` result of a permission step and of an accessor.
- A trait member's own parameters are not bounded `Closed`.

## Statements

r[core.any.open]

```
G(p) = t  or  G(p) = lent(M) over t      p : Any<|S: I.., a: A..| T>
m = the access of p here
p not used against a hold in force; no hold in force on a part of p
S.., a.. not bound in D, G, L, an enclosing open, or the function's parameters
D; J; G[p -> open(m, t) { any -> e }]; L, a: A.. |- s : R      S.. bounded by I.., e fresh
----------------------------------------------
D; J; G; L |- open p as <S.., a..> { s } : R
```

The open place `p` has one component, the payload place `p@any`, of type `T`
with the binders replaced by the names `S.., a..`. Its content `e` is a new
variable about which nothing is known. In `s` each `Si` is a type with the
bounds of its binder, as a type parameter is, and each `aj` is a logical
variable of which nothing is known beyond its type.

As for `unpack` ([core.check.unpack](13-core.md)), `p` has an entry of
its own in `G`: it is a root, a name bound by a hold, or a component of a
place that is already open (by `unpack`, `case`, or an enclosing `open`), so
no enclosing place is whole while `p` is open, and the enclosing place is
closed again only after `p` is. `p` is not an element place
([core.check.element](13-core.md)).

`open p` is a use of `p`. The access `m` is computed once, at the `open`,
and recorded in the open content; `pack` and the uses of `p@any` read the
recorded access, never the holds in force later. It is the access of the
root of `p` (an owned local, a
parameter by its mode, a name bound by a hold by the hold's mode), narrowed
by every `case &` and every accessor component the path passes through, and
by the holds in force on places that overlap `p`
([core.check.hold](13-core.md)). With read access `p@any` is only read;
with `&mut` access it is used as a parameter held by `&mut` is; owned, it may
also be moved. A static is not opened ([core.check.static](13-core.md)); it
is opened through a hold of mode `&`.

Like an arm of `case`, `s` has no continuation: every path in it ends with a
`jump`, `continue`, `break`, `return`, `abort` or `absurd`. While `p` is
open, `s` writes no `release` or `end` of `p`, of a hold `p` is rooted in,
or of a hold in force at the `open` on a place that overlaps `p`; so the
recorded access stays true until `pack`. `p` is not opened again while it is
open; after `pack` it may be.

r[core.any.close]
`pack p using ()` for an open trait value place `open(m, t) { any -> c }`
requires `p@any` whole, with no part of it open or moved-out, and no hold in
force on `p@any` or a part of it. It makes `p` whole again with its trait
value type, or `lent(M)` again if it was, and `p@any` is no longer a place.
Its content is `t`, the content at the `open`, when the recorded access `m`
is read access; otherwise it is a new
variable about which nothing is known, as
[gen.any.model](23-trait-values.md) says of an exclusive or owning
destructure. With `&mut` or owned access, `p@any` may be moved out and
assigned again, as a field of an open struct place may; it becomes
moved-out when moved and whole when assigned, and `p` stays open.

r[core.any.exit]
At every `jump`, `continue`, `break` and `return` (of either form) in the
body of an `open` whose target is outside that body:

- `p` is closed by `pack`, or, with owned access, `p@any` is moved-out, and
  then `p` is moved-out, or `p` is left open under the next bullet;
- no hold is in force on `p@any` or a part of it, except at a `return` of a
  held place that [core.check.accessor.pass](13-core.md) passes to the
  caller: a hold on `p@any` or a part of it whose type mentions no name the
  `open` bound may be returned so, and `p` is then left open. Its
  restoration obligation then includes closing `p`: when the caller
  releases the hold ([core.check.release](13-core.md)), `p@any` is whole
  (as every exclusive yielded component is), `p` is closed as `pack` would
  close it, and its content is the held content for a hold of mode `&` and
  the final content for one of mode `&mut`, which is the fresh content that
  `pack` gives after `&mut` access;
- the names the `open` bound leave scope. The type of every place of `G`
  that is initialized or lent at the target, of every hold in force, of
  every permission or linear variable of `L` not yet used, and of every
  argument of the jump or return, mentions none of them. A permission or
  linear value whose type mentions one is therefore consumed inside the
  body. *Mentions* is of the type as written after substitution; the content
  of a place may be a term built from the payload's content, as the content
  of a place read out of a struct field is.

The logical variables the `open` added, and those bound in `s`, are not in
`L` at the target: `L` there is what the target's parameters and the `L` at
the `open` give, as at any join ([core.check.join](13-core.md)). `abort` and
`absurd` leave no state and are not exits. Other than the
returned hold above, a `return` is not written while a hold is in force
([core.check.hold.exit](13-core.md)), so when `p` is reached through a hold,
the body jumps out and the hold is released first.

The propositions of the proof terms passed out do not mention one; the
proof terms themselves may use facts that do. A function address whose type
or generic arguments mention one is rejected
([gen.any.fn-address](23-trait-values.md)).

r[core.any.held]
A value of a logical trait value type is always a linear logical variable
of `L`, as a permission is, whether or not its body holds a permission; it
is discarded only when every type binder's bound is `Discard`. The kernel
never sees one as a term: its type is opaque there, as
[core.any.kernel](#statements) says, and it has no eliminator. It is opened
through a place: a variable `k` of a logical trait value type is put in a
place of that type by `put`; `open` opens the place; `take` moves the
payload out of `p@any` into `L`. `put` and `take` apply to it as to a
permission, even when the payload holds none.
[core.any.exit](#statements) applies to what is so obtained. `open` of a
logical trait value place has no run-time effect.

r[core.any.kernel]
For each trait value type, run-time or logical, the kernel has an opaque
type, applied to the free type, const and logical variables of the trait
value type, in `Sort 1`. It is the type of the snapshot and of the model of
a run-time trait value ([gen.any.model](23-trait-values.md)) and the type of
a logical trait value. It has no constructor and no eliminator that a
program or proof can use, and nothing is known about its values except
equality: equal snapshots have equal models. Construction and `open` give a
fresh content variable of it. A type binder adds `S`, `S::model` and
`S::model_of` to `L` at `open` as a type parameter of the function does
([core.check.trait](13-core.md)).

## Run time

r[core.any.dyn]
In the core's run time a trait value's value is the value of its body
together with its witnesses: the types and terms the construction gave its
binders. Construction stores them; `open` binds the opened names to them in
the frame, as a call binds a function's type and logical arguments, and a
call or a trait member used at an opened name then runs that witness's
impl, as at any type argument ([core.check.trait](13-core.md)). `pack` has
no run-time effect. Erasure replaces the witnesses by tables: for each type
binder and each trait of its bound, in bound order, the address of the
witness's member table for that trait, with its type record reachable from
it ([gen.any.compile](23-trait-values.md)); `p@any` is then the storage of
the body, at an offset and with a size that do not depend on the witnesses.
That tables agree with the witnesses they replace is a property of erasure,
proved there, as for the tables of shared generic code.

## Revision to chapter 23

**`gen.any.type`** adds: "A binder's bound names each trait at most once:
`Any<|S: Into<A> + Into<B>| Box<S>>` is rejected. A trait that has both as
supertraits can be bounded instead."

## Revisions to chapter 13

These replace or extend the existing rules if the RFC is accepted.

**`core.syntax.types`** gains the alternative

```
    | Any<|S: I + .., a: A, ..| T>           a trait value type (core.any.type)
```

**`core.syntax.statements`** gains

```
    | open p as <S.., a..> { s }              open a trait value place for a block (core.any.open)

r ::= ..
    | Any<|..| T>[C..; t..](o)                construct a trait value (core.any.construct)
```

and its description of `pack p using (t..)` adds: "or closes an open trait
value place (core.any.close)".

**`core.syntax.places`** gains `p@any`, the payload of an open trait value
place.

**`core.syntax.steps`** adds to its list: "the construction of a trait
value whose body contains a permission (core.any.construct)".

**`core.syntax.none`**: "no trait values" is removed from its list, and the
rule gains "The core has trait value types, constructed with their witnesses
written out and opened by `open`
([core.any.open](25-proposed-core-trait-values.md)); it has no other trait
values."

**`core.dyn.erasure`** adds the construction step and `open` of a logical
trait value to the forms with no run-time effect (`pack` is already listed).

**`core.dyn.steps`** gains the rows

| Form | Step |
|---|---|
| `Any<..>[C..; t..](o)` | Evaluate `o`; store its value with the witnesses `C..; t..` |
| `open p as <..> { s }` | Bind the opened names to the witnesses stored at `p`; continue with `s` |
