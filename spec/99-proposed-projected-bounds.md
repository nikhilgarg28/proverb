# 99. Proposed: bounds on associated types in implementations (RFC 0099)

**Every rule in this chapter is from
[RFC 0099](../design/rfcs/0099-projected-bounds.md), which is proposed.**
If the RFC is accepted, `core.check.impl.founded` replaces the rule of
that name in chapter 44, `core.check.impl.founded.limit` follows it, and
`core.check.impl.founded.assoc` and `core.check.trait.acyclic` change as
below. Sizes, goals and *below* are as chapter 44 defines them.

## Form of a bound

`core.check.impl.founded`, revised: Every type parameter that a bound of an
implementation `impl<..> Tr<A..> for H` names is *fixed*. The parameters
that occur in `H` or `A..` are fixed. Then the bounds are read in rounds
until a round fixes nothing: a bound `Y: Tr3<C.., N = P>` whose `Y` and
`C..` name only parameters fixed before the round fixes the parameter `P`,
if `P` was not fixed before it. `P` stands for `<Y as Tr3<C..>>::N` from then
on, taken from the first such bound as written. A binding of a parameter that is already
fixed, or of any other type, fixes nothing: it requires the two types to be
equal. The type of a binding names no associated type.

Each bound `X: Tr2<B..>`, from the parameter list or the `where` clause, is
one of these, judged as written, with type aliases expanded and before any
associated type is worked out:

- a *plain* bound: `X` and `B..` name no associated type and no parameter
  that a binding fixes, and `X, B..` is below `H, A..`;
- a *projected* bound: `X` or `B..` names one, `ModelOf<T>` included. It may
  be any size.

So `impl<I: Source> Show for Wrap<I> where I::Item: Show` is allowed, and
applies to the same types as
`impl<X: Show, I: Source<Item = X>> Show for Wrap<I>`.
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
not met.

The bounds met this way form a tree: under each bound are the bounds of the
implementation that met it. The *count* of the need is the number of
projected bounds in the tree and of all bounds, plain or projected, that are
anywhere under a projected one. A bound that occurs at several places counts
at each, and bounds that only the compiler provides, such as `Discard`, don't
count. It is an error where the program has the need when the count passes
16384, when more than 128 counted bounds lie one under another, or when the
size of a type or of a list of a trait's arguments passes 1024 at a counted
bound: in its goal, or while an associated type in it is worked out. A need met by itself has no finite count, so it is an error too.
An implementation with logical members also has, for each projected bound, the
supertraits of the bound's trait at the same type as projected bounds, since its
proofs may use their laws.
The error names the need. Proof search (`logic.hole.laws`) that asks whether
a type has an implementation takes such an error as no.

The outcome is a property of the need and the bounds in scope: it is the same
whatever the compiler has checked before or remembers. A search that follows
no projected bound has no limit.

## Implementations built from themselves

`core.check.trait.acyclic`, revised in its last sentence, on what an
implementation's own trait requires: Any implementation may meet it, as long
as no implementation is built from itself. A trait *carries laws* when it has
a logical member, or requires a trait that does, as a supertrait, in its
`where` clause or as a bound of an associated type. An implementation is
*built from* each implementation that the evidence for its trait's
requirements names, at any depth, where the requirement is of a trait that
carries laws. A logical definition (a logic fn, or a logical member of an
implementation or its default) is built from the definitions and
implementations it names, evidence included, and an implementation from its
logical members. Structural recursion and `#[decreases]` in one logic fn are as
chapter 5 allows. This is one graph over definitions as declared, whatever
their arguments, and a cycle in it is an error, reported once, at the
implementation or definition of the cycle that is written first.

So `trait Node { type Child: Node; }` may be implemented for `Tree` with
`type Child = Tree`, since `Node` carries no laws. If `Child` were also bounded
by `Eq`, that implementation would be an error.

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
