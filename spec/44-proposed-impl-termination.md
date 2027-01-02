# 44. Proposed: termination of implementations by their form (RFC 0044)

[RFC 0044](../design/rfcs/0044-impl-termination.md) gives the structural
test. [RFC 0244](244-proposed-blanket-impls.md#search) extends it to
blanket implementations.

## Sizes

The size of a type is the number of names and type parameters written in
it, each occurrence counted: `Wrap<Wrap<T>>` has size 3. `&`, `&mut`,
arrays, slices, tuples and function pointers count as names; logical
and constant arguments count nothing. A list of types has the sum of
their sizes. One type or list is *smaller* than another when its size
is less and no type parameter occurs in it more often; it is *not larger*
when its size is not more and no type parameter occurs in it more often.
Either relation then holds for every choice of the parameters.

A goal is a receiver with the trait's type arguments, `X, B..` for
`X: Tr<B..>` or for `<X as Tr<B..>>::N`. One goal is *below* another,
`H, A..`, when `X` is smaller than `H`, or `X` is not larger than `H` and
the whole list `X, B..` is smaller than `H, A..`. For steps that keep receiver size,
order the components of the [trait graph](244-proposed-blanket-impls.md#search)
by the longest outgoing path. Each search or normalization step lowers
receiver size, component rank or whole goal size, in that order.
Within a component only steps below the head are permitted.
Logical and constant arguments take no part: the search matches
implementations by types only, and a logical argument's equality is a
proof obligation (`gen.trait.logical`), not a search step.

An implementation's head, `H` and `A..` in `impl<..> Tr<A..> for H`,
names no associated type. The structural model
(`types.logical.model.structural`) of a run-time struct or enum,
`ModelOf<S<B..>>`, is not an associated type in a head: it is a type of its
own there, with the name `ModelOf` around `S<B..>`, and its size is that of
`S<B..>` and one more. It may stand anywhere in a head, and `B..` obey this
paragraph as the arguments of any other type do. `S` is not a union and not
`Logical`, and no `Model` is implemented for `S` at any arguments. No trait
is named in this rule.

A head is matched as it is written: `ModelOf<S<B..>>` is an instance of
`ModelOf<S<C..>>` exactly when `S<B..>` is an instance of `S<C..>`, and of no
other type. Coherence (`gen.impl.coherence`) compares two such types as it
compares the structs or enums inside them. Two of them may be equal as types
when their arguments have equal snapshots and models: on a 64-bit target
`ModelOf<Wrap<usize>>` is the type `ModelOf<Wrap<u64>>`. Their heads still do
not overlap, on any target. A call selects by the type as written, and what it
selects is a part of its meaning, so the members of the two implementations
are different functions.

So `impl<T: Ordered> Before for ModelOf<Maybe<T>>` is allowed, and so are
`impl<T> Tag for ModelOf<Pair<T, T>>` and `impl Tag for
ModelOf<Pair<u8, bool>>` side by side. `ModelOf<Meters>` for a `Meters`
with a written `impl Model` is an error in a head, since its model is the
written type; `ModelOf<T>` for a type parameter, `ModelOf<bool>`, and the
model of a union or of a logical struct are errors too. Outside a head, as in
a bound, `ModelOf<..>` is the associated type that it is written as.

## Rules

`core.check.impl.founded`, revised: Every bound of an implementation `impl<..> Tr<A..> for H`,
written in its parameter list or its `where` clause, `X: Tr2<B..>`, has
this form: `X` and `B..` name no associated type; every type parameter
of the bound occurs in `H` or `A..`; and `X, B..` is below `H, A..`
or the same-parameter step passes chapter 244’s graph check.
A bound may fix an associated type, `Tr2<N = U>`, when `U`
names no associated type and its parameters occur in `H` or `A..`. So
`impl<T: Eq> Eq for Option<T>` and
`impl<D, T: Descend<Wrap<D>>> Descend<D> for Wrap<T>` are allowed, and
`impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P` is an error. `H` and `A..` name no
associated type either, wherever in them it would stand, but for `ModelOf<..>` as above and
an associated type of a type that a trait value type hides, `S::Item` in `Any<|S: Src| -> ..>`. A bound such as
`where I::Item: Clone` on `impl<I: Iterator> Clone for Peekable<I>` is an
error: `I::Item` may be any type, larger than `Peekable<I>`. The
`where` clause of an implementation with no trait (`impl<T> Wrap<T> ..`)
is an assumption of its members, not a step of the search, and is not
limited. The compiler checks the form once per implementation and
checks the combined graph before use. The separate projected-bound
limits of chapter 99 apply.

r[core.check.impl.founded.assoc]
An associated type an implementation defines, `type N = R` in
`impl<..> Tr<A..> for H`, may name an associated type,
`<X as Tr2<B..>>::M` or `X::M`, only when `X` and `B..` name none and
either `X, B..` is below `H, A..` or the implementation is a blanket,
`X` is its implemented parameter and the step passes chapter 244’s
graph check. A default written in the trait obeys this
rule at each implementation that takes it, with that implementation's
`H` and `A..` in place of `Self` and the trait's parameters. A definition that names
no associated type may be any type: `type Next = Wrap<Wrap<T>>`. So
`type Item = S::Item` in `impl<S: Source> Source for Wrap<S>` is allowed,
and `type Inner = S::Inner` in `impl Shape for S`, which names itself, is
an error. The structural model of a type (`types.logical.model.structural`)
is such a definition for each type, and within the rule: a struct, tuple
or enum `S<P..>` has the logical type of its field models, which is
indexed by `P..` as `S` is and names no associated type; an array or
slice has the sequence of its element's model, `ModelOf<T>` with `T`
smaller; a reference has its referent's model, `ModelOf<T>`; every other
form's model names no associated type. A written `impl Model` obeys this
rule like any other.

r[core.check.trait.acyclic]
A trait requires its supertraits, and each bound of its `where` clause:
`trait Add<Rhs> where ModelOf<Self>: Sum<ModelOf<Rhs>>`. Each
implementation must meet them, checked where it is declared, and a bound
by the trait gives them wherever it is assumed. The traits one trait
requires, followed from trait to trait, never lead back to it:
`trait A: B {}` with `trait B: A {}` is an error, and so is
`trait Endless where ModelOf<Self>: Endless`. A trait is one point of this graph whatever its
arguments. The bound of an associated type declared in a trait,
`type Item: Model`, requires nothing of the trait and is not followed: it
is used where the program names that associated type. What an
implementation's own trait requires is never given by that
implementation while it is being checked: it is met from other
implementations and the bounds in scope, or not at all. Reject cycles
through other implementations too. Follow every implementation named
in the evidence of each requirement, including nested premises, by
declaration identity across substitutions before using any laws.

`gen.derive.impl`, revised: A trait is made derivable by implementing it for the shape types
and writing one `derive impl`, which says how the implementation for a
type follows from the one for its shape. A `derive impl` is not an
implementation for every type. For each type `S<P..>` that names the
trait in `#[derive]`, it gives the implementation `impl<P..> Tr for S<P..>`
with the bound `P: Tr` for each type parameter `P` that a field of `S`
mentions. Its `where` clause, with `S<P..>` in place of its parameter,
must hold where the derive is written, with those bounds assumed and that
implementation available as an implementation, which gives what its
trait requires only if that is met otherwise (`core.check.trait.acyclic`);
it is not a bound of the implementation.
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
