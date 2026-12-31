# 222. Proposed: arrays of one variant (RFC 0222)

**The rules in this chapter are from
[RFC 0222](../design/rfcs/0222-repeated-variants.md), which is a draft.** They
revise how [chapter 13](13-core.md) reads `[o; n]`, and say what `[e; N]` means in
source.

r[types.array.repeat]
`[e; N]` is an array of `N` elements that all have the value of `e`. The type of
`e` must be `Copy`, with one exception: where `e` is written as a variant that has
no fields, such as `None` or `Slot::Uninit`, its type can be any type. A variant
with a field is not covered, also if the field is erased. Neither is a variable or a
constant that holds such a variant.

r[core.check.array.variant]
The core has one more array value (`core.syntax.statements`):

```
r ::= ..
    | [S::V; n]                               n elements that are each the variant V

S : enum or union        S::V has no fields, runtime or logical
------------------------------------------------------------------
[S::V; n] : [S; n]        with the content  replicate(n, V)
```

`S` need not be `Copy`. No operand is used, and nothing is copied: each element is
made new, as in `[S::V, S::V, ..]` with `n` elements. At run time the cells of
`S::V` are stored `n` times, in order. For a union those are no cells, so nothing is
written.
