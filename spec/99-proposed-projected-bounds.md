# 99. Proposed: bounds on associated types in implementations (RFC 0099)

**Every rule in this chapter is from
[RFC 0099](../design/rfcs/0099-projected-bounds.md), which is proposed.**
If the RFC is accepted, `core.check.impl.founded` replaces the rule of
that name in chapter 44, `core.check.impl.founded.limit` follows it, and
`core.check.impl.founded.assoc` and `core.check.trait.acyclic` gain the text
below. Sizes, goals and *below* are as chapter 44 defines them, and a size is
taken after associated types are worked out.

## Form of a bound

`core.check.impl.founded`, revised: Every type parameter that a bound of an
implementation `impl<..> Tr<A..> for H` names is *fixed*. The parameters
that occur in `H` or `A..` are fixed. Then the bounds are read in the order
they are written, again and again until nothing more is fixed: a bound
`Y: Tr3<C.., N = P>` whose `Y` and `C..` name only fixed parameters fixes
the parameter `P`, if `P` is not fixed yet, and `P` stands for
`<Y as Tr3<C..>>::N` from then on. A binding of a parameter that is already
fixed, or of any other type, fixes nothing: it requires the two types to be
equal. The type of a binding names no associated type.

Each bound `X: Tr2<B..>`, from the parameter list or the `where` clause, is
one of these:

- a *plain* bound: `X` and `B..` name no associated type and no parameter
  that a binding fixes, and `X, B..` is below `H, A..`;
- a *projected* bound: `X` or `B..` names one. It may be any size.

So `impl<I: Source> Show for Wrap<I> where I::Item: Show` is allowed, and
means the same as `impl<X: Show, I: Source<Item = X>> Show for Wrap<I>`.
In `impl<X: Show, I: Source<Item = X>> Show for Pair<I, X>` every bound is
plain, since the head names `X`. `impl<I, X: Show> Show for Wrap<I>` is an
error, since nothing fixes `X`, and so is
`impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P`, a plain bound that is not
smaller. An implementation's head still names no associated type; a
structural model, `ModelOf<Option<T>>`, is the type it stands for.

`core.check.impl.founded.assoc`, added: Working out `<X as Tr<A..>>::N`
takes the definition of the one implementation whose head matches, and does
not look for what that implementation's bounds need. That `X` implements
`Tr<A..>` is a requirement of its own, where the program writes the
associated type. In a definition, a parameter that a binding fixes counts as
the associated type it stands for. So with `I: Source<Item = X>` and a head
that doesn't name `X`, `type Item = X` is allowed where
`type Item = I::Item` is, and `type Item = X::Item` is an error, as
`<I::Item as Source>::Item` is.

## Limit

r[core.check.impl.founded.limit]
Where the program needs a type to implement a trait, a bound in scope meets
the need, or else the one implementation whose head matches does if each of
its bounds is met: first those that fix a parameter, in the order they fix
one, then the others as written. The search stops at the first bound that is
not met. Once it has followed a projected bound, each bound it follows from
there, plain or projected, counts one, every occurrence counted, also where
the same goal comes again. It is an error where the program has the need
when the count passes 65536 or when a goal reached so has a size above 4096.
A goal that needs itself has no finite count, so it is an error too. The
error names the need. Proof search (`logic.hole.laws`) that asks whether a
type has an implementation takes such an error as no. The outcome is a
property of the need and the bounds in scope: it is the same whatever the
compiler has checked before or remembers. A search that follows no projected
bound has no limit.

## Implementations built from themselves

`core.check.trait.acyclic`, added: An implementation is *built from* every
implementation named, at any depth, in the evidence that meets what its trait
requires (supertraits, `where` bounds, and bounds of associated types). No
implementation may be built from itself, directly or through others. This is
checked on implementations as declared, whatever their arguments, so one that
is built from itself at another type is an error as well.

```
trait Bad { logic fn bad() -> @(0 === 1); }
trait Sub: Bad {}
struct Loop {}
impl Source for Loop { type Item = Wrap<Loop>; }
impl<I: Source> Bad for Wrap<I> where I::Item: Sub {
    logic fn bad() -> @(0 === 1) { <I::Item as Bad>::bad() }
}
impl Sub for Wrap<Loop> {}    // error: its Bad is built from this implementation
```
