# 89. Proposed: implementation evidence (RFC 0089)

**Every rule in this chapter is from
[RFC 0089](../design/rfcs/0089-impl-evidence.md), which is accepted and
being built, but for `core.type.written`, which
[RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md) proposes.** With the build, `core.check.evidence`
joins chapter 13 beside `core.check.trait`, whose selection paragraph,
and those of `core.check.call`, `core.check.instance`, `core.check.impl`,
`core.ty.assoc` and `core.any.construct`, are revised as below;
`elab.evidence` joins the elaboration rules; and the size of a logical
type in `core.check.impl.founded` is revised as below.

## Evidence

r[core.check.evidence]
Evidence that `X: I<B..; t..>` holds is `impl m <T..; u..> (e..)`, the
implementation named `m` with its type parameters at `T..`, all its
logical indices at `u..`, and `e..` the evidence of its requirements
(each bound of each of its type parameters in declaration order, then
each of its `where` bounds on other types in order); or
`bound a I <B..; t..> via p`, a bound of the type parameter `a` (or of an
associated type of one) in scope and a path `p` of supertraits from its
trait to `I`. Under the declarations in scope, `impl m <T..; u..> (e..)`
proves `X: I<B..; t..>` with bindings `N = U..` when `X` is not a type
parameter or an associated type of one, `m` implements `I`, its receiver
and arguments with its parameters at `T..` and its indices at `u..` are
`X, B..`, its trait indices are `t..`, its index constraints hold, each
of `e..` proves the requirement of `m` it stands for at that
substitution, and `m` defines each `N` as `U` there. `bound a I .. via p`
proves it when `a` has a bound in scope whose trait reaches `I` along
`p`, each step a supertrait, instantiated along it to `I<B..; t..>`, and
the bindings follow from those in scope. Types and terms are compared by
Core's equality after normalizing associated types by their evidence.
Core matches no implementation head against a type and selects no
implementation: a requirement holds only by the evidence written for it.
No two implementations have one name.

The dictionary of `impl m <T..; u..> (e..)` is `m`'s witness with its
parameters' logical variables at the images of `T..`, its indices at
`u..` and its requirements' dictionaries those of `e..`. The dictionary
of `bound a I .. via p` is `a`'s one dictionary variable for `I`,
whatever the path.

A substitution for type parameters gives each its type and the evidence
of its bounds, `a := (T, e..)`. Substituted into `bound a I .. via p` it
gives the evidence for `a` followed along `p`, through the supertrait
evidence the implementation it names carries; substituted into `a::N`
it gives `<T as I>::N[e]`. Every substitution Core makes (a callee's
signature, an implementation's members at its head, a supertrait, a
type's fields, variants, classes, shapes and models, a type's
dictionaries and associated types) takes its evidence from where it
comes from.

An associated type at a receiver other than a type parameter or an
associated type of one is written `<X as I<B..>>::N[e]`. With `e` naming
an implementation it normalizes to that implementation's definition of
`N` at `e`'s arguments; Core normalizes associated types this way only.
Type equality ignores evidence.

r[core.type.written]
A type of the logic that is an argument of a declaration (in `S<T..; t..>`, in a
call or in evidence) carries, next to what it is to proofs, how it is *written*:
the exact type ([mach.type](82-proposed-machine-model.md)) of the type as the type
checker has it, a term of the logic. The written form of a type parameter of the
logic is a variable that the parameter brings, and a use puts in that of its
argument. Two such arguments are equal only if they are one type of the logic and
their written forms are equal terms. So on a 64-bit target `ModelOf<Wrap<usize>>`
and `ModelOf<Wrap<u64>>` are one type of the logic and two arguments, and the
evidence for a type follows from its arguments. Elaboration gives the written
form. The core checks that it is a term of its type and trusts it no further: a
wrong one can at worst make the core count two types as one that the type checker
tells apart, both with the same type of the logic there, or refuse a program. A
type of the logic in any other position has no written form.

### Where evidence is written

A call `f<T..; t..>` carries evidence for each bound of `f`'s type
parameters at `T..`, in declaration order, and a trait member call
`I::m` for its receiver's `Self: I<..>` first (`core.check.call`). A
trait value construction carries evidence for each bound of each binder
at its witness type (`core.any.construct`). An implementation carries
evidence for each supertrait of its trait at its head and for each bound
its trait requires of an associated type it gives (`core.check.impl`),
and is checked with `Self: I` met by itself, its parameters standing for
themselves and its requirements met by its own bounds. A type instance
`S<T..>` of a struct or enum whose type parameters have trait bounds
carries evidence for them (`core.check.instance`). A projection at a
concrete receiver carries its receiver's (`core.ty.assoc`).

The overlap test of `core.check.impl` is unchanged.

## Elaboration

r[elab.evidence]
Elaboration writes the evidence for every requirement listed above: the
type checker's record of what meets each bound, lowered, and where that
record has none, what the type checker's solver finds. Requirements met by a class the compiler provides carry no evidence:
Core checks Copy and Discard by its class rules, and elaboration refuses
the others, as today.

## Sizes of logical types

`core.check.impl.founded`, revised sizes: a logical type counts each
name its term writes, each occurrence counted: each constant, and each
type parameter of the implementation, the parameter `a` standing as its
snapshot type `a`, its model type `a::model` or its model function
`a::model_of`; its logical variables count nothing. The rule that each
parameter of an implementation occurs in its head reads logical types
the same way.
