# RFC 0044: Termination of implementations by their form

- **Status:** accepted
- **Issue:** issues/impl-termination.md
- **Supersedes:** none

## Summary

Finding an implementation for a bound, and working out an associated
type, must end. Today `core.check.impl.founded` (RFC 0007) guarantees
that with a size-change analysis over all impls of a package, run once per
package and again for calls that touch a failing part. This RFC replaces
that analysis with conditions on the form of each implementation, checked
once per declaration, in the style of Haskell's Paterson conditions and
its type-family rule:

1. **Impl bounds** must be smaller than the implementing type, first by
   the receiver, then by the whole bound, and may not name associated
   types (`core.check.impl.founded`, revised).
2. **Associated type definitions** may name an associated type only of a
   smaller type (`core.check.impl.founded.assoc`).
3. **Trait requirements** (supertraits and trait `where` clauses) must not
   form a cycle; each implementation meets them where it is declared
   (`core.check.trait.acyclic`).
4. **`derive impl`** gives an ordinary implementation per deriving type,
   with bounds on its type parameters, and checks its `where` clause once
   at the derive (`gen.derive.impl`, revised).

No case is built in. `ModelOf<T>` is `<T as Model>::M`, and each type's
structural model is an ordinary definition of `M` that rule 2 accepts.
std's operator traits are `where` clauses that rule 3 accepts. The derive
blanket becomes per-type implementations that rule 1 accepts.

The owner adopted the syntactic approach on 2026-12-09 for compile time
and asked that it have no built-in exceptions. Accepting this RFC
authorizes removing the size-change analysis from the type checker and the
Core checker, and checking these forms in both, with the Lean models. No
implementation of this RFC has run; the counts below come from a scan of
the sources named.

## Motivation

The size-change analysis costs about 12% of type checking on the
benchmark package (~70M of 582M instructions) and about 6% on std (~9M of
156M), after it was made to run once per package. It also makes every
verdict depend on the whole package's impls, so a result cannot be cached
per declaration. A rule on each declaration's form costs one pass over
its header, makes each verdict local, and lets the solver run with no
termination bookkeeping at all.

What it rejects, among the programs we have:

- **std** (agent 5's branch): nothing. All 10 bounded impls are bounded on
  bare parameters, and none of the 327 associated type definitions names
  an associated type.
- **litmus and tests:** the 5 associated types defined through
  projections are on smaller types and stay accepted. The 3 that break
  the rules are reject fixtures already, and stay rejected.
- **spec:** the design example `derive impl<T: Shaped> Clone for T where
  ShapeOf<T>: Clone` would break rule 1 as an implementation; rule 4
  makes it per-type instead.

## Design

### Sizes and the one measure

The size of a type counts the names and type parameters written in it:
`Wrap<Wrap<T>>` is 3, `&T` is 2, `[T; 4]` is 2. A list of types sums its
sizes. A list is *smaller* than another when its size is less and no
parameter occurs in it more often, and *not larger* when its size is not
more and no parameter occurs more often. Because of the occurrence
condition, the relation holds for every instantiation of the parameters.

A *goal* is a receiver with the trait's type arguments: `X, B..` for
`X: Tr<B..>` and for `<X as Tr<B..>>::N` alike. A goal is *below*
`H, A..` when `X` is smaller than `H`, or `X` is not larger than `H` and
`X, B..` as a whole is smaller. Rules 1 and 2 both use this one relation.
That matters, because resolution and normalization call on each other: a
bound `T: Tr<N = U>` normalizes a projection, and a definition
`type N = <X as Tr>::M` resolves `X: Tr`. An earlier draft measured
associated types by the whole size only. The fresh review found a program
that loops by alternating the two measures (fixture
`assoc-loop-through-binding.reject`), and one relation closes it.

Why it ends: every step of the search, to a bound of the matched
implementation or to a projection in a matched definition, goes to a goal
below the one it came from. So the pair (size of the receiver, size of the
goal) decreases lexicographically along every chain, and such a chain
cannot be infinite. Each goal has finitely many next steps: one
implementation matches by its head, and the bounds in scope are finite.
Logical and constant arguments take no part. The search matches
implementations by types only. A logical argument's equality is a proof
obligation (`gen.trait.logical`), and a member a logical argument names
is resolved when the declaration that writes it is checked, not during
the search. A goal whose receiver is still an inference variable is
ambiguous and waits; it is never guessed. An implementation's head names
no associated type, since its size would be unknown.

### Rule 1: bounds of an implementation

For `impl<..> Tr<A..> for H` and each bound `X: Tr2<B..>` (in `<..>` or
`where`):

- `X` and `B..` name no associated type;
- every type parameter of the bound occurs in `H` or `A..`;
- `X, B..` is below `H, A..`.

```
impl<T: Eq> Eq for Option<T> {}                          // T smaller than Option<T>
impl<D, T: Descend<Wrap<D>>> Descend<D> for Wrap<T> {}   // receiver T smaller; D may grow
impl<T, U> Into2<Wrap<U>> for Cell<T> where Cell<T>: Into2<U> {}  // same receiver, smaller whole
impl<T> P for Wrap<T> where Wrap<Wrap<T>>: P {}          // error: not smaller
impl<I: Source> P for Wrap<I> where I::Item: P {}        // error: an associated type
impl<I: Source<Item = X>, X: P> P for Wrap<I> {}         // error: X is not named by Wrap<I>
impl<X, I: Source<Item = X>> P for Pair<I, X> {}         // ok: X is named
```

Ordering by the receiver first keeps the accepted fixture
`litmus-packages/generic-core/wrapper-growing-destination.accept.json`,
where the receiver shrinks while the destination grows. That case is the
example the current rule's text gives. Plain Paterson, with the whole size
only, would reject it.

The third condition corrects the analysis given to the owner earlier,
which said projections in bounds could be recovered as `I: Source<Item = X>, X: P`.
That form does not terminate in general: `X` is whatever an impl defines
`Item` to be, and that can be larger than the head. A fixed associated
type must therefore be a type the head already names.

### Rule 2: associated type definitions

In `type N = R`, every associated type `R` names, `<X as Tr2<B..>>::M`,
has `X, B..` free of associated types and below `H, A..`. A definition
that names no associated type may be anything, `type Next = Wrap<Wrap<T>>`
included. Nesting is excluded, because `<T::Inner as S>::Inner` measures a
type whose size the rule cannot see. A default written in a trait is
checked at each implementation that takes it, with that implementation's
head in place of `Self`.

`ModelOf<T>` is `<T as Model>::M` for the std trait `Model`. A type with
no `impl Model` has its structural model (`types.logical.model.structural`),
which is an ordinary definition of `M` for that type:

| Type | `type M =` | Rule 2 |
|---|---|---|
| a signed or unsigned integer | `Int` or `Nat` | no projection |
| a logical type `L` | `L` | no projection |
| a struct, tuple or enum `S<P..>` | the logical type of its field models, indexed by `P..` as `S` is (T6) | no projection |
| an array or slice of `T` | the sequence of `ModelOf<T>` (`List`, by the owner's choice; chapter 2 still says `Seq`) | `T` smaller |
| `&T`, `&mut T` | `ModelOf<T>` | `T` smaller |
| a raw pointer, permission, function pointer, float, union | as chapter 2 gives them | no projection |
| a type parameter `T` | none: `<T as Model>::M` stays as it is | — |

A written `impl Model` is checked by rule 2 like any implementation.
Nothing about `ModelOf` is special. Whether every type implements `Model`
is not a question the search asks: `ModelOf<T>` is a type for any `T`, and
it is never a goal.

The struct row is the point the review raised. Chapter 2 gives a struct
the logical type whose fields are its fields' models. If that type were
named through its fields, `List<T> { rest: Option<Box<List<T>>> }` would
define its model through a larger type, and `Peek<I> { next: Option<I::Item> }`
through a nested projection. Naming it by `S`'s own parameters instead,
as `S` itself is named, puts no projection in `M`. A field's model is
worked out where a field is read, from a type the program wrote. The
build today forms `S` over the arguments' models (`S<ModelOf<T>>`), which
fails for `Peek`, whose field needs `I: Iterator` and not a model of it.
T6 asks the owner to confirm the indexed form.

### Rule 3: what a trait requires

A trait's supertraits and the bounds of its `where` clause are
requirements. Each implementation must meet them: they are goals, solved
where the implementation is declared, so rules 1 and 2 bound the work.
Wherever `T: Tr` is assumed, they are given. Giving them is where a loop
could appear: `trait Endless where ModelOf<Self>: Endless` would give
`ModelOf<T>: Endless`, then `ModelOf<ModelOf<T>>: Endless`, and so on. So
the graph from each trait to the traits it requires has no cycle, and the
facts a bound gives are finite. std's operator traits require logical
traits (`Sum`, `Widen`, `TotalOrder`, …) that require nothing back.
Supertrait cycles are accepted today, and this makes them errors too.

A trait is one point of the graph whatever its arguments. The bound on an
associated type inside a trait (`type Item: Model`) is not followed. It is used only when the program names `<X as Tr>::Item`, a type
the program wrote, so it adds no search.

An implementation being checked never gives what its own trait requires.
With `trait Tr where Self: Q` and `impl Tr for S`, `S: Q` must come from an
`impl Q for S`, not from `S: Tr`. Otherwise the implementation would assume
its own requirement. The same holds for a derived implementation (rule 4)
and for laws (`core.check.generic-logic`).

### Rule 4: derived implementations

`derive impl<T: Shaped> Clone for T where ShapeOf<T>: Clone` reads as an
implementation for every type, which rule 1 would reject: its bound names
an associated type. It is instead what it is used as, one implementation
for each deriving type:

```
#[derive(Clone)]
struct List<T> { head: T, rest: Option<Box<List<T>>> }
// impl<T: Clone> Clone for List<T>
// checked once here: ShapeOf<List<T>>: Clone, assuming T: Clone and this impl
```

The implementation's bounds are `P: Tr` for each type parameter its
fields mention. A parameter used only in a logical index or in no field
gets none. The `where` clause holds once, at the derive. Its own type's
goal (`List<T>: Clone` from `rest`) is met by the implementation being
derived, which is just an implementation in scope, so there's no
recursion. The derived implementation is ordinary and meets rule 1. It does not give
its trait's requirements while it is checked (rule 3).

`#[model(derive(PartialEquiv))]` derives an implementation for the
structural model, which is indexed by `P..` (T6). Its bounds are the
runtime trait that requires the relation, `P: PartialEq`, whose `where`
clause gives `ModelOf<P>: PartialEquiv` (rule 3). A bound written
`ModelOf<P>: PartialEquiv` would name an associated type (T7).

### What is lost

- **Bounds on an associated type of a parameter.**
  `impl<I: Iterator + Clone> Clone for Peekable<I> where I::Item: Clone`
  is rejected. `I::Item` can be any type, larger than `Peekable<I>`, and
  a `Source` whose `Item` is `Peekable<..>` again loops. GHC rejects it
  too without `UndecidableInstances`. The workaround is a parameter for
  the item, `Peekable<I, X>` with `I: Iterator<Item = X>, X: Clone`. Not
  being able to write it is the real cost of this RFC. std has no such
  impl today.
- **Bounds on larger types and references** (`where &T: Add`,
  `where List<T>: Debug`) are rejected. Bound the parameters instead.
- **Supertrait cycles**, accepted today, become errors.
- **Derived bounds over-constrain** a parameter that a field holds
  behind a reference, as in Rust.


### Checking and errors

Each rule is checked once per declaration from its written form, in the
type checker and again in the Core checker on the elaborated program
(`core.check.*` rules are Core's). The solver then runs with no
termination analysis, no per-call checks and no depth limit. Errors:

- rule 1 or 2: P0236, "`X` is not smaller than `H`, which it is a bound
  of" (or "a definition of"), "a bound names an associated type", "an
  associated type of an associated type", "`T` occurs more often than in
  `H`", "`X` does not name `T`", pointing at the bound or definition and
  the head. The existing reject fixtures keep the code with this wording;
- rule 3: new P0247, "`Endless` requires itself", with the path of
  requirements;
- rule 4: the ordinary error for an unmet requirement, at the derive.

## Rules

| Rule | Examples |
|---|---|
| `core.check.impl.founded` | `litmus-packages/generic-core/wrapper-fixed-argument.accept.json`, `litmus-packages/generic-core/wrapper-growing-destination.accept.json`, `litmus/gen-assoc/definitions-name-each-other.reject.prvb`, `litmus/gen-assoc/definition-names-itself.reject.prvb`, `litmus/gen-assoc/known-at-the-instance.accept.prvb`, `litmus-packages/impl-termination/bound-binding-named-parameter.accept.json`, `litmus-packages/impl-termination/bound-fresh-parameter.reject.json`, `litmus-packages/impl-termination/bound-head-projection.reject.json`, `litmus-packages/impl-termination/bound-larger-type.reject.json`, `litmus-packages/impl-termination/bound-on-parameter.accept.json`, `litmus-packages/impl-termination/bound-projection.reject.json`, `litmus-packages/impl-termination/bound-reference.reject.json`, `litmus-packages/impl-termination/bound-repeated-parameter.reject.json`, `litmus-packages/impl-termination/bound-same-receiver-smaller-whole.accept.json`, `litmus-packages/impl-termination/bound-same-size.reject.json`, `litmus-packages/impl-termination/bound-smaller-receiver.accept.json` |
| `core.check.impl.founded.assoc` | `litmus-packages/impl-termination/assoc-default-names-itself.reject.json`, `litmus-packages/impl-termination/assoc-growing-value.accept.json`, `litmus-packages/impl-termination/assoc-larger-projection.reject.json`, `litmus-packages/impl-termination/assoc-loop-through-binding.reject.json`, `litmus-packages/impl-termination/assoc-model-larger.reject.json`, `litmus-packages/impl-termination/assoc-model-structural.accept.json`, `litmus-packages/impl-termination/assoc-nested-projection.reject.json`, `litmus-packages/impl-termination/assoc-smaller-projection.accept.json`, `litmus-packages/impl-termination/model-indexed-by-parameters.accept.json`, `litmus-packages/impl-termination/model-recursive.accept.json` |
| `core.check.trait.acyclic` | `litmus-packages/impl-termination/trait-requirement-not-from-self.reject.json`, `litmus-packages/impl-termination/trait-super-cycle.reject.json`, `litmus-packages/impl-termination/trait-where-cycle.reject.json`, `litmus-packages/impl-termination/trait-where-on-model.accept.json`, `litmus-packages/impl-termination/trait-where-unmet.reject.json` |
| `gen.derive.impl` | `litmus-packages/impl-termination/derive-field-without.reject.json`, `litmus-packages/impl-termination/derive-per-type.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | The bounds an impl may have are limited (rule 1), and supertrait cycles become errors. Function `where` clauses are unchanged: they are assumptions, not search steps. |
| Contracts, logic and proofs | Trait `where` clauses on models (std's operator traits) unchanged in meaning. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | Termination is decided per declaration. The solver's results can be cached per goal with no package-wide verdict, and type checking loses ~6–12% of its work. |
| C interoperability | None. |
| Diagnostics | P0236 reworded for the two form rules; new P0247 for a cycle of requirements. |
| Trust model and Lean model | The Lean models of generic termination (`lean/Proverb/GenericTermination.lean`, `SizeChange.lean`) and the type checker reference are replaced by the form checks, and agree with Rust by the existing comparisons. |

## Alternatives

- **Keep the size-change analysis.** It accepts more (bounds on larger
  types when a cycle still descends), at 6–12% of type checking, and its
  verdicts are package-wide.
- **Plain Paterson (whole size only).** It is simpler to state, but it
  rejects the accepted `wrapper-growing-destination` fixture. The
  receiver-first order costs one more comparison.
- **Allowing `I::Item: Clone`-style bounds** while keeping the
  size-change analysis just for implementations that have them. That puts
  back the analysis and its package-wide verdicts for those
  implementations; one rule for all is simpler.
- **Haskell 98 (bounds only on bare parameters).** It is simplest and
  accepts all of std, but rejects the two accepted fixtures where the
  receiver stays or a destination grows.
- **Built-in allowances** for `ModelOf` and derive. The owner declined
  these.
- **Derive bounds:** on every type parameter (Rust's choice), or inferred
  by solving the shape goal down to bounds on parameters (GHC's). The
  first adds needless bounds for parameters no field mentions. The second
  costs a search per derive and gives bounds a reader cannot see from the
  declaration.

## Prior art

- **GHC:** the Paterson conditions for instance contexts, and the
  termination conditions for type family instances (no nested families,
  smaller arguments). Instances beyond these need `UndecidableInstances`,
  and superclass cycles need `UndecidableSuperClasses`. Rules 1–3 are
  those conditions, with the receiver ordered first in rule 1. Haskell's
  `deriving` infers contexts; rule 4 takes them from the fields instead.
- **Rust:** allows any `where` clause and stops at a recursion limit
  ("overflow evaluating"), which our spec rules out. `#[derive]` bounds
  every type parameter.
- **Lean 4:** type class search uses a depth limit and tabled resolution.

## Unresolved questions

The owner's choices are in [issues/impl-termination.md](../../issues/impl-termination.md)
(T1–T7), each with a recommendation. They block the build. The build
sequence, on the types branch:

1. form checks in `types`, with the Lean reference, and `lean-compare` at
   0 disagree;
2. drop the size-change analysis and per-call checks from the solver;
3. the same checks in Core and the Lean Core model, with the old analysis
   deleted;
4. measure the benchmark and std, and re-bless goldens.

The fixtures here are design fixtures until those steps run them.
