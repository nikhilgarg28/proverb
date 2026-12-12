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
evaluates `o` first. Then `p` must be whole, of a sized type `T` that is not
a permission, not a static, and not used against a hold in force; `o`'s type
converts to `T`. Its value is `p`'s content after `o` was evaluated, and it
leaves `p` holding `o`'s value, as a write through `&mut p` would. It never
drops: the old value is the result, owned by the target of the `:=`. An
element place, a payload fixed by `case &mut`, and any place that is not
moved out before a write are written whole this way.

```
o has type T' and value t under G, L, leaving G1, L1     T' converts to T
G1(p) = t0      p : T, sized, not a permission, not a static, writable
----------------------------------------------
replace(&mut p, o)  has type T and value t0, and leaves  G1[p -> t]
```
