# 34. Proposed: clearing a plain place (RFC 0032)

**Every rule in this chapter is from
[RFC 0032](../design/rfcs/0032-clear.md), which is proposed and not
accepted. None is implemented.** If accepted, `core.check.clear` moves to
chapter 13 beside `core.check.assign`, and `elab.overwrite` replaces the
`p = e;` row of the elaboration table in chapter 14.

## The statement

The statement grammar of chapter 13 gains one form:

```
s ::= ..
    | clear p; s                              the plain value in p ends; p becomes moved-out
```

r[core.check.clear]

```
G(p) is moved-out, or plain, or open with every field moved-out or plain
no hold is in force on p, on a part of p, or on a place p is part of
p is writable under G (core.check.hold)
D; J; G[p -> _|_]; L |- s : R
----------------------------------------------
D; J; G; L |- clear p; s : R
```

`clear p` ends the value in `p` with no action and leaves `p` moved-out.
What it accepts is what [core.check.end](13-core.md#checking-statements)
accepts of a local, for any writable place: a moved-out place, a place of a
plain type, or an open place whose remaining fields are moved-out or plain.
It does not take a local out of scope; `end x` still does that. A place
behind a `&` parameter or held by `&` is not writable and cannot be
cleared. Facts already in `L` about the old value stay: they are terms
about a value, not about the place. `clear` has no runtime effect, and
erasure removes it.

`core.check.assign` is unchanged: `p := r` still requires `p` to be
moved-out, and never drops.

## Overwriting in elaboration

r[elab.overwrite]
`p = e;` on an initialized place elaborates to `clear p; p := r` when the
type of `p` is plain, and to the drop of `p`'s old value followed by
`p := r` otherwise ([core.ctx.drop](13-core.md#contexts)). In both cases
the old value is ended by one statement before the assignment, which
initializes a moved-out place. Compound assignment `p op= e` is
`p = p op e` with `p` read once. For an element of a built-in array or
slice, [elab.element](14-elaboration.md#rules-that-need-more-than-a-table-row)
still applies, and the element is cleared or dropped in the same way.
