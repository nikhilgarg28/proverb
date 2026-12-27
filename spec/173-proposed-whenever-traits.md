# 173. Proposed `whenever` traits

**Draft [RFC 0173](../design/rfcs/0173-whenever-traits.md). All rules
here await a decision.** These rules extend chapters 7, 16 and 17.
They apply only to traits declared with `whenever`.

## Declarations

r[gen.whenever.anchor]
A conditional trait has exactly one direct supertrait, its *anchor*.
In `trait C<Q>: A<Q> whenever Self: P, Q: R { ... }`, the anchor is
`Self: A<Q>`. The application passes all of C's ordinary type parameters
once, unchanged and in declaration order. C has the same type parameter
requirements as A and introduces no further parameters or trait-level
`where` clause. The zero-parameter form is `trait C: A whenever Self: P`.
An anchor may itself be conditional. Ordinary traits retain
`gen.trait.super`.

r[gen.whenever.guard]
The *guard* after `whenever` is a nonempty comma-separated list of bounds
on `Self` or a declared type parameter. Each bound names one or more
traits joined by `+`. All must hold. Each named trait has a receiver
and no other arguments. The first version admits ordinary nominal trait
bounds only. It excludes compiler classes, projections as subjects,
associated bindings, logical or constant parameters and arbitrary
propositions. Members of C may be runtime or logical functions, including
laws, with the ordinary rules for required bodies, defaults and contracts.
C declares no associated types in this version.

r[gen.whenever.acyclic]
For `core.check.trait.acyclic`, C requires A and each trait named in
its guard. This graph of declarations must be acyclic, irrespective of
arguments. The coverage obligation from A to C adds no edge to this
graph. Two declarations with identical requirements remain distinct.

## Responsibility and validity

r[gen.whenever.owner]
C and A must be declared in the same crate. For each implementation of A,
the crate that defines that implementation owes coverage for C and
alone may supply the corresponding implementations of C. Apply this rule
one anchor at a time. The ordinary orphan test, visibility, declaration
identity and overlap checks still apply. A derive counts where it
generates the ordinary implementation. Reexports and source order have
no effect.

r[gen.whenever.requires]
Each implementation of C must establish one matching implementation of A
and every guard bound at its head using its own declared bounds and
ordinary evidence. Check this before using the implementation itself as
evidence. No premises are added to its parameter list or `where` clause
from the guard, anchor or coverage check. Its bounds must satisfy the
ordinary rules for well-founded implementations. Check every member and
proof as for an ordinary trait, even for an unused implementation.

## Coverage

r[gen.whenever.regions]
For each anchor implementation, form the following *regions*, each a
head with conditions on its remaining type parameters. Start with the
anchor head and its bounds, and apply its substitution to the guard.
For a guard subject with a fixed outer constructor, intersect it with
each possible implementation head for that guard trait by first-order
unification with fresh parameters and an occurs check. Carry the common
substitution through the entire head, all conditions and all guards, and
add the matched implementation's bounds. Drop structural mismatches.
Repeat for each constructed guard subject, including any fixed by a later
match. Leave a guard on a free parameter as a bound on that parameter.
Never enumerate the types currently implementing such a bound.

Use the same head identities as `gen.impl.coherence`. A fixed subject with
no possible head under the orphan rules yields no region. A fully
concrete prerequisite that definitively fails ordinary resolution also
removes that region. Retain symbolic prerequisites as assumptions.
An unsupported intersection, ambiguous result or failure to finish
checking is an error, never evidence that a region is empty.

r[gen.whenever.coverage]
Each resulting region requires one implementation of C in the responsible
crate. Match that implementation's head to the region, instantiating only
the implementation's parameters. The region's conditions must entail
every resulting implementation bound by ordinary evidence, including
supertraits. Remaining region parameters are arbitrary. A list of
narrower cases cannot cover such a parameter. One implementation may
cover several regions if it passes each check. Distinct implementations
must have disjoint heads even if their bounds differ. Check coverage at
declaration checking time for the selected crate graph, independently of
uses, and recheck it when the relevant declarations change.

## Use

r[gen.whenever.use]
Evidence for C gives its anchor and all its guard bounds. Conversely,
evidence for the anchor and every guard at the same arguments makes C
available to a caller, including in an abstract generic body. Elaborate
each use with checked evidence for C. A requirement cannot discharge
itself through either implication. Conditional traits obey ordinary scope,
member selection and qualification. Missing evidence makes a use ill-typed.
There is no runtime guard test or fallback body. Proofs erase and runtime
members have the ordinary trait calling convention.
