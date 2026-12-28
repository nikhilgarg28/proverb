# 177. Proposed snapshot equality for clones of Copy values

[RFC 0177](../design/rfcs/0177-clone-copy-snapshots.md) proposes these
rules. The amendment to [gen.std](07-generics.md) states the guarantee.

r[logic.class.copy]
`std::marker::is_copy<T>()` is a built-in logical proposition with one
type argument admitting `?Discard` types. Its meaning at each legal
instantiation is membership in the [Copy class](02-types.md). It is
available by its public path or import. Only the resolved built-in has
this meaning. It has no runtime operation.

The checker may introduce the proposition from an established Copy class
judgment for that type. It may introduce its negation only from a checked
exclusion valid under all remaining substitutions. In particular, a
nominal type declared move-only is excluded. Absence of a Copy bound
on a parameter, unresolved projection or failure to find evidence is
insufficient. Substitution in this proposition uses the same type
identity and established equalities as class checking. An unresolved
case remains a proposition. No proof of the proposition changes a class
judgment or makes a move into a copy.

For a structural class check, the proposition is equivalent to the
conjunction of its necessary component class propositions, with the
same declaration eligibility, substitution and recursion rules as
[types.class.copy.param](162-proposed-copy-for-generic-types.md).
Use this equivalence in either direction in proofs. A declared Copy
wrapper storing a `T` directly requires `is_copy<T>()`. A pointer to
`T` requires no such fact. Logical fields impose no requirement on
their type arguments. Reuse only class requirements available in the
interface being checked. Keep projections and parameters symbolic
unless evidence resolves them. This rule never exposes a field value.

r[gen.std.clone.copy]
The signature of `std::clone::Clone::clone` includes both proof results
below. Each implementation restates the full contract under the usual
[trait contract rules](07-generics.md).

```proverb
use std::marker::is_copy;

pub trait Clone: Model {
    fn clone(&self) -> (r: Self)
        gives(@(r === self), @(is_copy<Self>() ==> snap!(r) === snap!(self)));
}
```

Check both proofs for the same return value on every normal return,
including in unused implementations. Ordinary implication introduction
may assume the proposition only while proving its consequent. The
assumption does not affect how the function body runs or type checks.
The implication remains in the result at a call through a generic bound.
The caller can eliminate it using proof of its premise, including from a
`Copy` bound. Neither an `Eq` bound nor equality of the models supplies
that premise.

The [shape example](07-generics.md) under `gen.derive.impl` is
schematic. Every generated Clone implementation must prove the full
signature for its declared type parameters. A derive using a shape
must justify preservation through both shape conversions and any
required component class facts. The derive attribute supplies no
proof by itself.

Where the standard library provides
`std::clone::clone_from<T: Clone>(dest: &mut T, source: &T)`, it gives
`@(final!(dest) === source)` and
`@(is_copy<T>() ==> snap!(final!(dest)) === snap!(source))`.
