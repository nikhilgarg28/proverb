# 35. Proposed: consuming arms of a by-value `case` (RFC 0034)

**Everything in this chapter is from
[RFC 0034](../design/rfcs/0034-consuming-arms.md), which the owner accepted
on 2026-12-09. None is implemented yet.** It revises two existing rules; the accepted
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
> `V => s` binds nothing and leaves the operand as it was. A moving arm
> also adds each permission field of the payload to `L` as a permission
> variable named by its payload name. An arm on a `bool` has no list; a
> list on a `copy` operand moves nothing.

## `elab.table`, revised

In [elab.table](14-elaboration.md#elab-table), the row "A drop of a value
of type `T`" ends "otherwise the drops of its fields". That becomes:

> otherwise, for a struct or tuple, the drops of its fields in order, and
> for an enum, a `case` on the moved value whose every arm has a binder
> list naming every runtime payload field; in each arm, the drops of the
> bound fields and of the permissions the arm takes, in order, the `end`
> of each bound local, and a jump to a join point after the `case` where
> the block goes on.

and in the `Drop` clause of the same row, "then the drops of its fields
in order" reads, for an enum, "then the `case` above". `elab.drop-order`
and `core.check.drop-def` are unchanged for structs; for an enum `self`
the fields still initialized are those of the variant the `case` binds.
