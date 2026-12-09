# 35. Proposed: consuming arms of a by-value `case` (RFC 0034)

**Everything in this chapter is proposed by
[RFC 0034](../design/rfcs/0034-consuming-arms.md). None of it is accepted
and none is implemented.** It revises two existing rules; the accepted
text stays in chapters 13 and 14 until the owner decides.

## The statement

The grammar line of [core.syntax.statements](13-core.md#syntax) for a
by-value `case` becomes:

```
s ::= ..
    | case o of { V(x..) => s | V => s | .. }    branch on an enum tag or a bool, by value;
                                                 an arm with a binder list, even V(), moves o
```

## `core.check.case`, revised

The sentence under [core.check.case](13-core.md#checking-statements)

> By value, the scrutinee operand is moved only in arms that bind a
> payload field by value.

becomes:

> By value, the scrutinee operand is moved only in arms written with a
> binder list, `V(x..) => s`, which names each runtime payload field of
> `V` once. For a variant with no runtime payload the list is empty,
> `V() => s`, and the arm still moves the operand. An arm written
> `V => s` binds nothing and leaves the operand as it was.

## `elab.table`, revised

In [elab.table](14-elaboration.md#elab-table), the row "A drop of a value
of type `T`" ends "otherwise the drops of its fields". That becomes:

> otherwise, for a struct or tuple, the drops of its fields in order, and
> for an enum, a `case` on the moved value whose every arm has a binder
> list, with the drops of the bound payload fields in order in each arm,
> and a join point after it where the block goes on.
