# 34. Proposed: clearing a plain place (RFC 0032)

**Every rule in this chapter is from
[RFC 0032](../design/rfcs/0032-clear.md), which the owner accepted on
2026-12-09. None is implemented yet.** If accepted, `core.check.clear` moves to
chapter 13 beside `core.check.assign`, and `elab.overwrite` replaces the
`p = e;` row of the elaboration table in chapter 14. Chapter 13 also
changes in these places: the statement grammar gains `clear p; s`;
[core.dyn.erasure](13-core.md#run-time-semantics) lists `clear` among the
statements that erase to nothing; [core.ctx.own](13-core.md#contexts) names
`clear` beside `end` and `move` as a loss of a place it accounts for;
[core.check.static](13-core.md#checking-statements) says a static is never
cleared. [core.syntax.none](13-core.md#design-of-the-core) still holds:
`:=` never writes an initialized place, because `clear` empties it first.

## The statement

```
s ::= ..
    | clear p; s                              the plain value in p ends; p becomes moved-out
```

r[core.check.clear]

```
p is a clearable place under G
G(p) is moved-out; or p's type is plain and G(p) is whole; or G(p) is open,
  its enclosing obligation was explicitly consumed, and each field is
  moved-out or of a plain type and whole
p is not used against a hold in force (core.check.hold)
D; J; G[p -> _|_]; L |- s : R
----------------------------------------------
D; J; G; L |- clear p; s : R
```

A *clearable* place is a local or a field of a clearable place, whose root
is an owned local, a parameter taken by value, a parameter held by
`&mut`, or a name bound by a `&mut` hold. A static, an element or range
place, a part of one, and a place whose root is a parameter or hold name
held by `&` are not clearable.

`clear p` ends the value in `p` with no action and leaves `p` moved-out. The
conditions on `G(p)` are those of [core.check.end](13-core.md#checking-statements),
applied to a place: an outstanding enclosing linear obligation always
rejects. It does not take a local out of scope; `end x` still does that. A
local that is unavailable after a join ([values.open.join](03-values-and-places.md))
is moved-out in `G`, so `clear` accepts it and changes nothing. The access of
the root is unchanged; only the content of `p` changes. Facts already in `L`
about the old value stay: they are terms about a value, not about the place.
`clear` has no runtime effect, and erasure removes it.

`core.check.assign` is unchanged: `p := r` still requires `p` to be
moved-out, and never drops. An element is still written only through
[core.check.call.part](13-core.md#checking-statements).

## Overwriting in elaboration

r[elab.overwrite]
`p = e;` on an initialized place, or on a plain local unavailable after a
join, elaborates to `clear p; p := r` when the type of `p` is plain, and to
the drop of `p`'s old value followed by `p := r` otherwise
([core.ctx.drop](13-core.md#contexts)). In both cases one statement ends
the old value before the assignment, which initializes a moved-out place.
A field of a whole place is opened by `unpack` first, as for any assignment
to a field, so `s.x = e` is `unpack s; clear s.x; s.x := r;` with `pack s`
before `s` is next used whole. Compound assignment `p op= e` is
`p = p op e` with `p` read once. An element of a built-in array or slice
is not cleared: [elab.element](14-elaboration.md#rules-that-need-more-than-a-table-row)
writes it through a call, unchanged.
