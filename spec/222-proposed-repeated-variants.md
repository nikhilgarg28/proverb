# 222. Proposed: arrays of one variant (RFC 0222)

**The rules in this chapter are from
[RFC 0222](../design/rfcs/0222-repeated-variants.md), which is proposed and not accepted.** They
revise how [chapter 13](13-core.md) reads `[o; n]`, and say what `[e; N]` means in
source. For slots, `partial.slot.repeat` (RFC 0216) follows from them.

r[types.array.repeat]
`[e; N]` is an array of `N` elements that all have the value of `e`. The type of
`e` must be `Copy`, with two exceptions:

- where `N` is written as a number or a constant whose value is 1, `e` can have any type, and is moved into the one element;
- where `e` is written as a variant that has no fields, such as `None` or
  `Slot::Uninit`, its type can be any type.

A variant is written as one also through `Self`, a type alias or parentheses, and as
`Q::A()` where it is declared `A()`. A variant with a field is not covered, also if the
field is erased. Neither is a variable or a constant that holds such a variant. The rule is
the same in the initializer of a static or a constant.

r[logic.index.list.repeated]
For an array `a` that is `[v; N]`, `a[i] === v` holds for each `i` in bounds. Proof
search knows it for an `i` and an `N` that are not known, too. It is a theorem about
`replicate`, which the kernel checks.

r[core.check.array.variant]
The core has one more array value (`core.syntax.statements`):

```
r ::= ..
    | [S::V; n]                               n elements that are each the variant V

S : enum or union        S::V has no fields, runtime or logical
S::V is a value of type S by the rule for one variant, with no operands
-----------------------------------------------------------------------
[S::V; n] : [S; n]        with the content  replicate(n, V)
```

`S` need not be `Copy`. No operand is used, and nothing is copied: each element is
made new, as in `[S::V, S::V, ..]` with `n` elements. At run time the cells of
`S::V` are stored `n` times, in order. For a union those are no cells, so nothing is
written.
