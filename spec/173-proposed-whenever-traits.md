# 173. `whenever` traits

The owner accepted [RFC 0173](../design/rfcs/0173-whenever-traits.md) on
2026-12-27 and [RFC 0178](../design/rfcs/0178-compiler-checked-bounds.md)
on 2026-12-28. These rules extend chapters 7, 16 and 17. The syntax is in
[chapter 30](30-proposed-surface-grammar.md).

## Declarations

r[gen.whenever.anchor]
A conditional trait has exactly one direct supertrait, its *anchor*.
In `trait C<Q>: A<Q> whenever Self: P, Q: R { ... }`, the anchor is
`Self: A<Q>`. Pass all ordinary type parameters once, unchanged and in
declaration order. Copy the anchor's parameter declarations up to
renaming, including any `?Discard` marks. The zero-parameter form is
`trait C: A whenever Self: P`. An anchor may itself be conditional.
An optional `where` after the guard may only restate facts that follow
from the anchor and guard by ordinary trait requirements, including
bounds on model types. Check that implication without assuming C or the
restatement. It cannot narrow the cases requiring C. Ordinary traits
retain `gen.trait.super`.

r[gen.whenever.guard]
The *guard* after `whenever` is a nonempty conjunction of bounds on
`Self` or a declared type parameter. Each bound names one or more
traits joined by `+`, each taking only its receiver. Permit ordinary
traits and the compiler-checked bounds `Copy`, `Discard`, `Logical`, `Phantom`, `Literal` and
`Closed`. Resolve names as in a type parameter bound. A compiler-checked
bound cannot serve as the anchor. Exclude conditional traits as guards,
relaxations, negation, projections as subjects, associated bindings,
logical and constant parameters and arbitrary propositions. C may
declare runtime and logical functions, including laws and defaults.
It declares no associated types in this version.
Compare the written parameter declarations before adding the guards.
Inside C and at uses of C, a guard requiring `Discard` or implying it
replaces the anchor’s `?Discard` relaxation on the guarded parameter.
The ordinary prohibition on writing `T: Copy + ?Discard` still applies.

r[gen.whenever.acyclic]
For `core.check.trait.acyclic`, C requires A and each trait named in
its guard. This graph of declarations must be acyclic, irrespective of
arguments. The coverage obligation from A to C adds no edge. Two
declarations with identical requirements remain distinct.

## Responsibility and validity

r[gen.whenever.owner]
C and A must be declared in the same crate. Check coverage for each
implementation of A in the crate defining that implementation, using
providers of C defined in that crate. Apply this rule one anchor at a
time. The ordinary orphan and overlap rules apply across the selected
crate graph. A derive counts where it generates the ordinary
implementation. Reexports and source order have no effect.

r[gen.whenever.visibility]
If downstream crates can name A, they must be able to name C and
every guard trait through public paths. Check this at the declaration
of C, including for a conditional anchor. Apply ordinary signature
visibility to the rest of the declaration.

r[gen.whenever.requires]
A *provider* is an ordinary implementation of C. At its head, establish
one matching implementation of A and every guard requirement with the
provider's declared bounds and ordinary evidence. Add no implicit
implementation bounds. Check its contract, bodies, defaults and proofs
even if unused. Apply ordinary termination and logical dependency checks
to the provider, including evidence passed through helpers. Coverage
cannot justify a premise or a proof.

r[gen.whenever.domain]
The first version accepts logical and constant arguments only where they
cannot narrow a head. In the header of an anchor implementation or a
provider, each such argument is a parameter of that implementation, and
each such parameter is written there once. A bound may not mention it.
So `[T; N]` and `Two<a, b>` are allowed. Reject a repeated index, as in
`Two<a, a>`, a fixed one, as in `Two<a, 0>`, and an index constraint. Hold
an implementation needed for a guard or prerequisite intersection to the
same form if its ordinary head can match, before using the intersection.
Keep distinct indices as distinct variables during matching. Repeated
ordinary type parameters require equal whole types, including index and
constant arguments. For example, matching `Pair<T, T>` against
`Pair<At<a>, At<b>>` would equate independent indices of one header.
Reject such an intersection. A repeated type already shared by both
positions in the region can match the same repeated provider parameter. Unrelated implementations are unaffected. A free type variable
remains universal and may stand for an indexed type. Erasing indices for
the ordinary overlap check never establishes coverage.

## Coverage

r[gen.whenever.regions]
A *region* is a head and conditions on its remaining parameters.
Start one per anchor implementation, with its declared bounds and
class requirements. Apply its substitution to the guard. In the
following steps retain the same substitution throughout a region.

1. Add compiler-checked guards to the region as class requirements on
   the substituted subjects. Reduce them with the other requirements.
   For an ordinary guard on a fixed outer constructor, branch over matching
   implementation heads. Unify with fresh parameters and an occurs
   check, respecting ordinary head identity. Apply the substitution to
   the entire region, adding the selected implementation's requirements.
   Include class bounds of the anchor and each selected implementation,
   including implicit `Discard`. Reduce these by ordinary class rules after
   substitution. Retain requirements on remaining variables and discard
   a region when a class requirement cannot hold.
   Process each guard once when its subject becomes constructed. Keep
   guards left on free parameters as bounds. Do not enumerate witnesses
   for an abstract parameter.
2. For each implementation, resolve parameters fixed by associated
   bindings in rounds as in [chapter 99](99-proposed-projected-bounds.md).
   For `I: Source<Item = X>` fixing `X`, substitute the projection for
   `X` throughout, including its bounds. Retain required equalities.
   Substitute equal values throughout the region and discard contradictory
   bindings. Keep a projection symbolic when its evidence cannot reduce it.
3. Revisit constructed prerequisites after substitution. When one
   ordinary head matches the entire remaining subject and arguments
   without fixing a region variable, include its requirements and
   repeat on those requirements. Use the decreasing plain-bound rule
   of [chapter 44](44-proposed-impl-termination.md) and the counted
   search for projected bounds of chapter 99. This analysis supplies
   no new inference rule to a program.
4. Discard inconsistent substitutions, definitively failed concrete
   prerequisites and requirements with no unifying head where the
   orphan rules exclude new downstream candidates. Retain abstract
   obligations, including ones open to downstream implementations.
   Retain a nested prerequisite as a bound when its only matches
   would require specializing a remaining region variable.
   Reject unsupported intersections, ambiguity and exhausted limits.
   None of these establishes an empty region.

r[gen.whenever.coverage]
Each remaining region requires one provider. Hold region parameters
rigid and instantiate only provider parameters, including those fixed
by associated bindings. The provider must match the entire head and
every resulting requirement must follow from the region by ordinary
evidence. Include implicit `Discard` bounds. A parameter marked
`?Discard` supplies no such guarantee. A list of narrower cases cannot
cover a free parameter. A provider may cover several regions. Distinct
providers must have disjoint heads regardless of bounds. Check even
unused anchors and recheck affected regions when declarations change.
An unwritable provider does not excuse an uncovered region. In particular,
a guard on `Q` fixed by `T: Src<Item = Q>` can require a bound on `Q`
that fails the occurrence test. A bound on `T::Item` supplies no ordinary
evidence for the bound on `Q` merely because the two types are equated.

## Use

r[gen.whenever.use]
Use ordinary trait resolution for C. An abstract receiver needs a
declared bound naming C or one that provides it through ordinary
supertraits. Anchor and guard evidence alone never supplies C. A
concrete or constructed receiver may use an applicable ordinary
implementation of C. Qualification selects a member and supplies no
evidence. Treat receiver guards as ordinary supertrait requirements
and guards on other parameters as bounds on those parameters when
using C. Thus `fn f<Q: R, K: C<Q>>` can use `K: A<Q> + P` and
`Q: R`. There is no new projection from K's dictionary to a bound
on Q. In particular, `T: CopyClone` supplies `T: Copy` when `Self: Copy`
is the guard. The reverse direction still requires an explicit bound.
Calls carry ordinary checked implementation or bound evidence.
There is no runtime guard test or fallback. Proofs erase as usual.
