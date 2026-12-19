# 89. Proposed: implementation evidence (RFC 0089)

**Every rule in this chapter is from
[RFC 0089](../design/rfcs/0089-impl-evidence.md), which is a draft.
None is accepted or implemented.** On acceptance `core.check.evidence`
joins chapter 13 beside `core.check.trait`, whose selection paragraph,
and those of `core.check.call`, `core.check.instance`, `core.check.impl`,
`core.ty.assoc` and `core.any.construct`, are revised as below;
`elab.evidence` joins the elaboration rules; and the size of a logical
type in `core.check.impl.founded` is revised as below.

## Evidence

r[core.check.evidence]
Evidence that `X: I<B..; t..>` holds is `impl m <T..; u..> (e..)`, the
implementation named `m` with its type parameters at `T..`, its logical
indices at `u..` and `e..` the evidence of its bounds in declaration
order; `bound a I <B..; t..> via p`, a bound of the type parameter `a`
(or of an associated type of one) in scope and a path `p` of supertraits
from its trait to `I`; or `builtin I T`, a class the compiler provides.
Under the declarations in scope, `impl m <T..; u..> (e..)` proves
`X: I<B..; t..>` when `m` implements `I`, its receiver and arguments with
its parameters at `T..` and its indices at `u..` are `X, B..`, its trait
indices are `t..`, its index constraints hold, and each of `e..` proves
the bound of `m` it stands for at `T..`; `bound a I .. via p` proves it
when `a` has a bound in scope whose trait reaches `I` along `p`, each
step a supertrait, instantiated along it to `I<B..; t..>`; and
`builtin I T` proves it when `T` has the class by its own rule. Types and
terms are compared by the equality Core already has. Core matches no
implementation head against a type and selects no implementation: a
requirement holds only by the evidence written for it. No two
implementations have one name.

The dictionary evidence gives is the implementation's witness with its
parameters' logical variables at the images of `T..` and its bounds'
dictionaries those of `e..`, or the bound's dictionary variable along
`p`. Where Core substitutes a type for a type parameter, the evidence of
the parameter's bounds goes with it, and an associated type of the
parameter becomes the type the implementation the evidence names
defines, at its arguments.

### Where evidence is written

A call `f<T..; t..>` carries evidence for each bound of `f`'s type
parameters at `T..`, in declaration order, and a trait member call
`I::m` for its receiver's `Self: I<..>` first (`core.check.call`). A
trait value construction carries evidence for each bound of each binder
at its witness type (`core.any.construct`). An implementation carries
evidence for each supertrait and `where` bound of its trait and for each
bound its trait requires of an associated type it gives
(`core.check.impl`). A type instance `S<T..>` of a struct or enum whose
type parameters have trait bounds carries evidence for them
(`core.check.instance`). No associated type is written at a receiver
other than a type parameter or an associated type of one
(`core.ty.assoc`).

The overlap test of `core.check.impl` is unchanged.

## Elaboration

r[elab.evidence]
Elaboration writes the evidence for every requirement listed above: the
type checker's record of what meets each bound, lowered, and where that
record has none, what the type checker's solver finds. It writes the
type an associated type at a concrete receiver stands for, never the
projection.

## Sizes of logical types

`core.check.impl.founded`, revised sizes: a logical type counts as one
name and each occurrence of a type parameter of the implementation that
its term names, the parameter `a` standing as its snapshot type `a`, its
model type `a::model` or its model function `a::model_of`; its other
names and its logical variables count nothing. The rule that each
parameter of an implementation occurs in its head reads logical types
the same way.
