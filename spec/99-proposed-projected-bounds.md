# 99. Proposed: bounds on associated types in implementations (RFC 0099)

**Every rule in this chapter is from
[RFC 0099](../design/rfcs/0099-projected-bounds.md), which is proposed.**
If the RFC is accepted, `core.check.impl.founded` replaces the rule of
that name in chapter 44, `core.check.impl.founded.limit` follows it, and
`core.check.impl.founded.assoc` gains the sentence below. Sizes, goals and
*below* are as chapter 44 defines them.

## Form of a bound

`core.check.impl.founded`, revised: Every bound `X: Tr2<B..>` of an
implementation `impl<..> Tr<A..> for H`, written in its parameter list or
its `where` clause, is one of these:

- a *plain* bound: `X` and `B..` name no associated type, every type
  parameter in them occurs in `H` or `A..`, and `X, B..` is below `H, A..`;
- a *projected* bound: `X` or `B..` names an associated type, or a
  parameter that a binding fixes. It may be any size.

Every type parameter of a bound is *fixed*. A parameter `P` is fixed when it
occurs in `H` or `A..`, or when a bound of the implementation binds it,
`Y: Tr3<C.., N = P>`, and every parameter of `Y` and `C..` is fixed without
using that bound. `P` then stands for `<Y as Tr3<C..>>::N`. Any other
binding, `N = U`, needs only that each parameter of `U` is fixed.

So `impl<I: Source> Show for Wrap<I> where I::Item: Show` is allowed, and
means the same as `impl<X: Show, I: Source<Item = X>> Show for Wrap<I>`.
`impl<I, X: Show> Show for Wrap<I>` is an error, since nothing fixes `X`,
and so is `impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P`, a plain bound that
is not smaller. An implementation's head still names no associated type,
except as chapter 44 and RFC 0072 allow for a structural model.

`core.check.impl.founded.assoc`, added: A parameter that a binding fixes
counts as the associated type it stands for. So with `I: Source<Item = X>`,
`type Item = X` is allowed where `type Item = I::Item` is, and
`type Item = X::Item` is an error, as `<I::Item as Source>::Item` is.

## Limit

r[core.check.impl.founded.limit]
Where the program needs a type to implement a trait, the compiler finds the
implementation and then what each of its bounds needs, in the order they are
written. Each time this leads through a projected bound counts one, every
occurrence counted, also where the same goal is met again. It is an error at
the place that needs the implementation when the count passes 1024, or when
a projected bound leads to a goal whose size is more than 4096. The error
names the implementation asked for and the goals that led to the last one.
The count is a property of the goal asked for: it is the same whatever the
compiler has checked before or remembers. Where no projected bound is met
there is no limit, because plain bounds always lead to smaller goals.
