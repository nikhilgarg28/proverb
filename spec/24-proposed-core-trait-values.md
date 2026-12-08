# 24. Proposed: trait values in the core calculus (RFC 0021)

**Every rule in this chapter is proposed by
[RFC 0021](../design/rfcs/0021-trait-values-in-core.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
[chapter 13](13-core.md), and the revisions at the end of this chapter apply.
The source rules they serve are those of [chapter 23](23-trait-values.md).

## Syntax

r[core.any.type]
The core type `Any<|S1: I.., .., a1: A1, ..| T>` is a trait value type. Each
`Si` is a type binder with a set of trait bounds, each with its associated
type equalities, and `?Discard` or not; each `aj` is a logical binder with a
logical type. `T` mentions every binder outside a projection, and its
run-time part meets [gen.any.layout](23-trait-values.md) against the
`LayoutIndependent` declarations in `D`. Two trait value types are equal when
they have the same number of binders, the binders at each position have the
same kind and equal bound sets, and their bodies are equal after the
binders are renamed by position. When `T` contains a permission, the type
is a logical type.

r[core.any.construct]
`Any<|S: I.., a: A..| T>[C..; t..](o)` constructs a trait value. There is one
witness `Ci` for each type binder and one term `tj` for each logical binder,
and `o` has the type `T` with each `Si` replaced by `Ci` and each `aj` by
`tj`. Each `Ci` satisfies the bounds of `Si` as [core.check.trait](13-core.md)
requires of a concrete or abstract receiver, including the associated-type
equalities, and is `Discard` unless the bound has `?Discard`. Each `tj` is
checked by the kernel, `L |- tj : Aj`. The result is whole, with a fresh
content variable. When `T` contains a permission, the same construction is a
resource step whose argument `k` is a permission variable, removed from `L`.

r[core.any.witness]
The witnesses of a construction meet [gen.any.prebuilt](23-trait-values.md)
and [gen.any.keys](23-trait-values.md), read in the core as follows: a type
introduced by a destructure is a name bound by an enclosing `open`, and a
`using` key is a logical variable bound by `enter`. The dependencies of a
name bound by `open` are those of the type of the place it was opened from.

## Statements

r[core.any.open]

```
G(p) = t      p whole, not used against a hold     p : Any<|S: I.., a: A..| T>
S.., a.. not bound in D, G, L or an enclosing open
D; J; G[p -> { any -> e }]; L, a: A.. |- s : R      with S.. bounded by I.., e fresh
----------------------------------------------
D; J; G; L |- open p as <S.., a..> { s } : R
```

The open place `p` has one component, the payload place `p@any`, of type `T`
with the binders replaced by the names `S.., a..`. Its content `e` is a new
variable about which nothing is known. In `s` each `Si` is a type with the
bounds of its binder, as a type parameter is, and each `aj` is a logical
variable of which nothing is known beyond its type. `p@any` has the access
`p` has: it is only read if `p` is a parameter held by `&` or a name bound by
a hold of mode `&`, is used as a `&mut` parameter is if `p` is one or is bound
by a hold of mode `&mut`, and is owned otherwise. Like an arm of `case`, `s`
has no continuation: every path in it ends with a `jump`, `continue`,
`break`, `return` or `abort`. `p` may be a payload place `q@V` or a field.

r[core.any.close]
`pack p` for an open trait value place requires `p@any` whole. It makes `p`
whole again with its trait value type. Its content is `t`, the content at the
`open`, if the content of `p@any` is still `e`; otherwise it is a new
variable about which nothing is known ([gen.any.model](23-trait-values.md)).
If `p@any` is moved-out, `p` is moved-out, and `pack p` is not written. An
owned `p` whose payload was moved out is moved-out as a whole.

r[core.any.exit]
At every `jump`, `continue`, `break` and `return` in the body of an `open`
whose target is outside that body, `p` is whole (closed by `pack`) or, if
owned, moved-out; and no place in `G`, hold in force, variable in `L`, or
argument mentions a name the `open` bound. A permission or linear value
whose type mentions one is therefore consumed inside the body. The
propositions of the proof terms passed out do not mention one; the proof
terms themselves may use facts that do. A function address whose type or
generic arguments mention one is rejected
([gen.any.fn-address](23-trait-values.md)).

r[core.any.held]
A logical trait value is opened through a place. A permission `k` of a
logical trait value type is put in a place of that type by `put`; `open`
opens the place; `take` moves the payload out of `p@any` into `L`.
[core.any.exit](#statements) applies to the permissions so obtained.

## Run time

r[core.any.dyn]
A trait value's run-time value is the erased value of its body together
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

and its description of `pack p` adds: "or closes an open trait value place
(core.any.close)".

**`core.syntax.places`** gains `p@any`, the payload of an open trait value
place.

**`core.syntax.steps`** adds to its list: "the construction of a trait
value whose body contains a permission (core.any.construct)".

**`core.syntax.none`**: the paragraph added by RFC 0012 becomes "The core
has trait value types, constructed with their witnesses written out and
opened by `open` ([core.any.open](24-proposed-core-trait-values.md)); it has
no other trait values."

**`core.dyn.erasure`** adds `pack` of a trait value place to the forms with
no run-time effect (it already lists `pack`).

**`core.dyn.steps`** gains the rows

| Form | Step |
|---|---|
| `Any<..>[C..; t..](o)` | Evaluate `o`; store its cells and the identity of `C..` |
| `open p as <..> { s }` | Read the identity stored at `p`; continue with `s` compiled for it |
