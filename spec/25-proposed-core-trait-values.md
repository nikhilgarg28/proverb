# 25. Proposed: trait values in the core calculus (RFC 0022)

**Every rule in this chapter is proposed by
[RFC 0022](../design/rfcs/0022-trait-values-in-core.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
[chapter 13](13-core.md), and the revisions at the end of this chapter apply.
The source rules they serve are those of [chapter 23](23-trait-values.md).

## Syntax

r[core.any.type]
The core type `Any<|S1: I.., .., a1: A1, ..| T>` is a trait value type. Each
`Si` is a type binder with a set of trait bounds, each with its associated
type equalities, and `?Discard` or not; each `aj` is a logical binder with a
logical type. `T` mentions every binder outside a projection. Two trait
value types are equal when they have the same number of binders, the
binders at each position have the same kind and equal bound sets, and their
bodies are equal after the binders are renamed by position. The type is a
*logical trait value type* when `T` is a logical type (such as `Held<U>`,
[gen.any.held](23-trait-values.md)); otherwise it is a *run-time trait value
type*, and the run-time part of `T` meets [gen.any.layout](23-trait-values.md)
against the `LayoutIndependent` declarations in `D`. A run-time body that has
permission fields, such as `BoxIn<a, S>`, is still a run-time trait value
type.

r[core.any.construct]
`Any<|S: I.., a: A..| T>[C..; t..](o)` constructs a run-time trait value.
There is one witness `Ci` for each type binder and one term `tj` for each
logical binder, and `o` has the type `T` with each `Si` replaced by `Ci` and
each `aj` by `tj`. Each `Ci` satisfies the bounds of `Si` as
[core.check.trait](13-core.md) requires of a concrete or abstract receiver,
including the associated-type equalities, and is `Discard` unless the bound
has `?Discard`. Each `tj` is checked by the kernel, `L |- tj : Aj`. The
result is whole, with a fresh content variable. A logical trait value is
constructed by the resource step `Any<|..| T>[C..; t..](k)`, whose argument
`k` is a permission variable of the substituted body type, removed from `L`;
it has the same checks except [gen.any.prebuilt](23-trait-values.md), which
does not apply to it.

r[core.any.witness]
The witnesses of a construction meet [gen.any.prebuilt](23-trait-values.md)
(for a run-time trait value) and [gen.any.keys](23-trait-values.md), read in
the core as follows. A type introduced by a destructure is a name bound by an
enclosing `open`; its dependencies are those of the type of the place it was
opened from. A key is any logical variable of type `Lifetime` in `L` or among
the function's logical parameters, whether `enter` bound it or not: a
function's own lifetime parameter may be instantiated with a `using` key, so
it is a key here. A key is never the witness of a logical binder, and a
witness's keys are mentioned by the trait value type.

## Statements

r[core.any.open]

```
p : Any<|S: I.., a: A..| T>      p whole (content t) or lent(M) over t
p not used against a hold in force; no hold in force on a part of p
S.., a.. not bound in D, G, L, an enclosing open, or the function's parameters
D; J; G[p -> { any -> e }]; L, a: A.. |- s : R      S.. bounded by I.., e fresh
----------------------------------------------
D; J; G; L |- open p as <S.., a..> { s } : R
```

The open place `p` has one component, the payload place `p@any`, of type `T`
with the binders replaced by the names `S.., a..`. Its content `e` is a new
variable about which nothing is known. In `s` each `Si` is a type with the
bounds of its binder, as a type parameter is, and each `aj` is a logical
variable of which nothing is known beyond its type.

`open p` is a use of `p`, and `p@any` has the access that chapter 13 gives
the path `p` at that point: the access of its root (an owned local, a
parameter by its mode, a name bound by a hold by the hold's mode), narrowed
by every `case &` and every accessor component the path passes through, and
by the holds in force on places that overlap `p`
([core.check.hold](13-core.md)). With read access `p@any` is only read;
with `&mut` access it is used as a parameter held by `&mut` is; owned, it may
also be moved. A static is not opened ([core.check.static](13-core.md)); it
is opened through a hold of mode `&`. `p` may be a field or a payload place
`q@V`.

Like an arm of `case`, `s` has no continuation: every path in it ends with a
`jump`, `continue`, `break`, `return` or `abort`. While `p` is open, no
`release` or `end` of `p`, or of a hold `p` is rooted in, is written in `s`.

r[core.any.close]
`pack p using ()` for an open trait value place requires `p@any` whole and
no hold in force on `p@any` or a part of it. It makes `p` whole again with
its trait value type, or `lent(M)` again if it was. Its content is `t`, the
content at the `open`, when `p@any` had read access; otherwise it is a new
variable about which nothing is known, as
[gen.any.model](23-trait-values.md) says of an exclusive or owning
destructure. With `&mut` or owned access, `p@any` may be moved out and
assigned again, as a field of an open struct place may; it becomes
moved-out when moved and whole when assigned, and `p` stays open.

r[core.any.exit]
At every `jump`, `continue`, `break` and `return` in the body of an `open`
whose target is outside that body:

- `p` is closed by `pack`, or, with owned access, `p@any` is moved-out, and
  then `p` is moved-out;
- no hold is in force on `p@any` or a part of it;
- no place in `G`, hold in force, variable in `L`, or argument mentions a
  name the `open` bound. A permission or linear value whose type mentions
  one is therefore consumed inside the body.

The propositions of the proof terms passed out do not mention one; the
proof terms themselves may use facts that do. A function address whose type
or generic arguments mention one is rejected
([gen.any.fn-address](23-trait-values.md)).

r[core.any.held]
A logical trait value is opened through a place. A permission `k` of a
logical trait value type is put in a place of that type by `put`; `open`
opens the place; `take` moves the payload out of `p@any` into `L`.
[core.any.exit](#statements) applies to the permissions so obtained. `open`
of a logical trait value place reads no witness identity: it has no run-time
effect.

## Run time

r[core.any.dyn]
A run-time trait value's value is the erased value of its body together
with the identity of its witness list ([gen.any.compile](23-trait-values.md)).
`p@any` is the storage of the body, at an offset and with a size that do not
depend on the witnesses. Construction stores the body and the identity of
its witnesses. `open` reads the identity of the trait value at `p` and runs
the body compiled for that witness list. `pack` has no run-time effect.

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

**`core.syntax.none`**: the paragraph added by RFC 0012 becomes "The core
has trait value types, constructed with their witnesses written out and
opened by `open` ([core.any.open](25-proposed-core-trait-values.md)); it has
no other trait values."

**`core.dyn.erasure`** adds the construction step and `open` of a logical
trait value to the forms with no run-time effect (`pack` is already listed).

**`core.dyn.steps`** gains the rows

| Form | Step |
|---|---|
| `Any<..>[C..; t..](o)` | Evaluate `o`; store its cells and the identity of `C..` |
| `open p as <..> { s }` | Read the identity stored at `p`; continue with `s` compiled for it |

## Revision to chapter 23

**`gen.any.keys`**, if the owner decides C4 of
[issues/trait-values-core-shape.md](../issues/trait-values-core-shape.md) as
recommended: its second sentence becomes "The dependencies of a type are the
`using` keys, the lifetime parameters and the types introduced by a
destructure that it mentions." and its last sentence becomes "Neither a
`using` key nor a lifetime parameter can be the witness of a logical
binder." A lifetime parameter of a generic function may be instantiated
with a `using` key, so a witness that mentions one hides a key from the
caller; [issues/trait-values-key-parameters.md](../issues/trait-values-key-parameters.md)
has the program.
