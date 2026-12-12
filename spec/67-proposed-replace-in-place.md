# 67. Proposed: writing a place that holds a value (RFC 0067)

**The rule in this chapter is proposed by
[RFC 0067](../design/rfcs/0067-replace-in-place.md), which the owner has not
yet accepted.** The owner chose its approach on 2026-12-12
(issues/replace-in-place.md), and it was built on the erasure branch before
this record was written. On acceptance, `core.check.replace` moves to
chapter 13 after `core.check.len`. The same RFC revises
`core.syntax.statements` (the form `replace(&mut p, o)`), `core.check.element`
and the run-time table of chapter 13 in place.

Core's `:=` writes only a moved-out place ([core.check.assign](13-core.md)),
and an element place is never moved out ([core.check.element](13-core.md)).
So an element, and a payload that `case &mut` fixed, are written whole by
this form.

r[core.check.replace]
`replace(&mut p, o)` writes a whole value into a place that holds one. It
evaluates `o` first, then the index operands on `p`'s path, so `p` names
the position they have after `o`. Then `p` must be whole and of a sized
type `T` that is not logical (neither a permission nor a logical trait
value), and `p` must be writable: rooted in an owned local, a parameter or
hold name of mode `&mut`, or an exclusive component an accessor yielded,
not rooted in a static, and not used against a hold in force
([core.check.hold](13-core.md)). `o`'s type converts to `T`.

Its value is `p`'s content at that point. It leaves the state that a call
passing `p` by `&mut` leaves when the callee gives back `o`'s value
(`Writes`, [core.check.call.part](13-core.md)): a payload that `case &mut`
fixed, or a union payload that `select` made usable, first makes its
enclosing place whole with the arm's value; the write is refused through a
field that a sibling's type depends on; and the variant facts of every
place `p` may meet are forgotten ([core.check.case](13-core.md)). It never
drops: the old value, with everything `Held<T>` lists of it, is the result,
owned by the target of the `:=` ([core.ctx.own](13-core.md)).

Elaboration writes a place this way, and only this way, when the place is
not a local or a field path of one: an element, a place under an element,
and a payload. A local or a field path of one is moved out and assigned as
before ([core.check.assign](13-core.md)).

```
o has type T' and value t under G, L, leaving G1, L1     T' converts to T
G1(p) = t0      p : T, sized, not logical, writable
Writes(G1, p, t) = G2
----------------------------------------------
replace(&mut p, o)  has type T and value t0, and leaves  G2
```
