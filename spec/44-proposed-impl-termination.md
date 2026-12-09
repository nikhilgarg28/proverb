# 44. Proposed: termination of implementations by their form (RFC 0044)

**Every rule in this chapter is from
[RFC 0044](../design/rfcs/0044-impl-termination.md), which is a draft.
None is accepted or implemented.** If it is accepted,
`core.check.impl.founded` in chapter 17 is replaced by the revision
below, `core.check.impl.founded.assoc` and `core.check.trait.acyclic`
follow it there, and `gen.derive.impl` in chapter 7 is replaced by its
revision.

## Sizes

The size of a type is the number of names and type parameters written in
it, each occurrence counted: `Wrap<Wrap<T>>` has size 3. `&`, `&mut`,
arrays, slices, tuples and function pointers count as names; logical
and constant arguments count nothing. A list of types has the sum of
their sizes. One type or list is *smaller* than another when its size
is less and no type parameter occurs in it more often; it is *not larger*
when its size is not more and no type parameter occurs in it more often.
Either relation then holds for every choice of the parameters.

## Rules

`core.check.impl.founded`, revised: Every bound of an implementation `impl<..> Tr<A..> for H`,
written in its parameter list or its `where` clause, `X: Tr2<B..>`, has
this form: `X` and `B..` name no associated type; every type parameter
of the bound occurs in `H` or `A..`; and either `X` is smaller than `H`,
or `X` is not larger than `H` and the list `X, B..` is smaller than the
list `H, A..`. A bound may fix an associated type, `Tr2<N = U>`, when `U`
names no associated type and its parameters occur in `H` or `A..`. So
`impl<T: Eq> Eq for Option<T>` and
`impl<D, T: Descend<Wrap<D>>> Descend<D> for Wrap<T>` are allowed, and
`impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P` is an error. Finding an
implementation then ends for every program: each step to a bound makes
the pair of the receiver's size and the whole goal's size smaller, first
by the receiver. The compiler checks the form once per implementation and
runs no other termination analysis, and no limit on depth is a rule of
the language.

r[core.check.impl.founded.assoc]
An associated type an implementation defines, `type N = R` in
`impl<..> Tr<A..> for H`, may name an associated type,
`<X as Tr2<B..>>::M` or `X::M`, only when `X` and `B..` name none and the
list `X, B..` is smaller than the list `H, A..`. A definition that names
no associated type may be any type: `type Next = Wrap<Wrap<T>>`. So
`type Item = S::Item` in `impl<S: Source> Source for Wrap<S>` is allowed,
and `type Inner = S::Inner` in `impl Shape for S`, which names itself, is
an error. The structural model of a type (`types.logical.model.structural`)
is such a definition for each type, its arguments' models over smaller
types, and a written `impl Model` obeys this rule like any other.

r[core.check.trait.acyclic]
A trait requires its supertraits, and each bound of its `where` clause:
`trait Add<Rhs> where ModelOf<Self>: Sum<ModelOf<Rhs>>`. Each
implementation must meet them, checked where it is declared, and a bound
by the trait gives them wherever it is assumed. The traits one trait
requires, followed from trait to trait, never lead back to it:
`trait A: B {}` with `trait B: A {}` is an error, and so is
`trait Endless where ModelOf<Self>: Endless`. The bound of an
associated type declared in a trait, `type Item: Model`, requires
nothing of the trait and is not followed: it is used where the program
names that associated type.

`gen.derive.impl`, revised: A trait is made derivable by implementing it for the shape types
and writing one `derive impl`, which says how the implementation for a
type follows from the one for its shape. A `derive impl` is not an
implementation for every type. For each type `S<P..>` that names the
trait in `#[derive]`, it gives the implementation `impl<P..> Tr for S<P..>`
with the bound `P: Tr` for each type parameter `P` that a field of `S`
mentions. Its `where` clause, with `S<P..>` in place of its parameter,
must hold where the derive is written, with those bounds assumed and that
implementation itself available; it is not a bound of the implementation.
So the implementation meets `core.check.impl.founded`, and coherence is
unaffected.

```
impl<A: Clone, B: Clone> Clone for Pair<A, B> { .. }

derive impl<T: Shaped> Clone for T where ShapeOf<T>: Clone {
    fn clone(&self) -> T { T::from_shape(self.shape().clone()) }
}

#[derive(Clone)]
struct List<T> { head: T, rest: Option<Box<List<T>>> }
// gives impl<T: Clone> Clone for List<T>; ShapeOf<List<T>>: Clone is
// checked once here, and the `List<T>: Clone` it asks of `rest` is this
// implementation
```
