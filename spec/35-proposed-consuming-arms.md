# 35. Consuming arms of a by-value `case` (RFC 0034)

The owner accepted [RFC 0034](../design/rfcs/0034-consuming-arms.md)
on 2026-12-09. See [core.check.case](13-core.md) for the meaning of a
binder list and [elab.table](14-elaboration.md) for its construction.

## A match with an empty variant

Consider a non-plain `Maybe<T>` with variants `Just(T)` and `Nothing`.

```
fn forget<T>(m: Maybe<T>) {
    match m {
        Maybe::Just(x) => {}
        Maybe::Nothing => {}
    }
}
```

Binding `x` by value moves `m`. Under
[values.match.move](03-values-and-places.md), both arms consume it.
The Core arms are `Just(x)` and `Nothing()`. The first drops the unused
`x` as the arm ends. The second has no payload to drop. Writing
`Nothing` without parentheses in Core would leave `m` live on only
one path. The source match is valid, but reading `m` after it is a
use after move (P0310).
