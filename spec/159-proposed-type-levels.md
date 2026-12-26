# 159. Proposed: types that hold records (RFC 0159)

These rules are from [RFC 0159](../design/rfcs/0159-type-levels.md), which the owner
accepted on 2026-12-26. None is implemented yet. Once they are built, the `logic.*`
rules move to chapter 5 and the `core.*` rules to chapter 13.

r[logic.level]
Every type of the logic has a *level*, a number. A type of level 0 is *ordinary*.

| Type | Level |
|---|---|
| A primitive type, `Int`, `Nat`, `Prop`, an address | 0 |
| `foundation::typed::Rec`, the record that typed memory keeps of a stored value (`mach.model`) | 1, because it can hold a value of any ordinary type |
| A proof type, a declared proposition, a function type whose result is one of them | 0, whatever it is about |
| A trait value's type in proofs (`gen.any.model`) | 0, whatever is in the trait value |
| Any other function type | The largest of its argument and result types |
| A struct, enum, union, tuple, array or slice | The largest of its parts |

The parts of a struct, enum or union are the types of its fields. A type that
contains itself has the least level that this allows, and types that contain each
other have one level together. The level of a runtime type is the larger of its
snapshot type's and its model type's, so a pointer or a function pointer has level 0,
whatever types it names. A closure's type is a struct of what the closure captures. A
program does not write levels, and none is chosen by search: each follows from the
declarations of the types.

r[logic.level.param]
Which types a type parameter takes follows from where it is declared:

| Declared by | It takes |
|---|---|
| A struct, enum, union or declared proposition | Types of any level |
| A function, logic fn, trait or implementation, with bounds that give `Logical`, by themselves or through supertraits | Types of any level |
| A function, logic fn, trait or implementation, otherwise | Ordinary types |
| A member of a trait or of an implementation of one, for itself | Ordinary types |

`Self` in a trait, and an associated type, count as declared with the bounds
that the trait gives them: `Self` in `trait Charter: Logical` and `Stake` in
`trait Corp { type Stake: Charter; .. }` take any level, and `type Item;`
ordinary types. An associated type that a bound fixes (`I: Source<Item = S>`) is that
type.

A parameter that takes types of any level by this table takes ordinary types all the
same if its declaration uses it where only an ordinary type is taken. All of the
declaration counts but the bodies of functions: the types of fields, parameters and
results with the propositions in them, contracts, bounds, `where` clauses, the type
and the trait that an implementation is for, and the conditions of a proposition.
Declarations that use each other are decided together, and a parameter takes types
of any level unless this forces it not to. `Copy`, `Discard`, `Phantom` and `Logical`
are classes, not traits, and force nothing. The snapshot type and the model type
of a parameter that takes ordinary types are both ordinary.

A definition is checked once, for all levels of its parameters together, and a use
of it checks no body again.

r[logic.level.arg]
A type given for a parameter that takes ordinary types is ordinary, and so are the
type that an implementation gives for such an associated type, the type that it is
for where the trait's `Self` takes ordinary types, a type that a trait value hides,
and the type of a static. Otherwise the program is rejected with P0336 at that type;
at a closure the error names the captured variable. Inside a definition, a parameter
that takes types of any level is not known to be ordinary.

Such a type also *names* only ordinary types: each type among its arguments, at any
depth, is ordinary, and each value there is of an ordinary type. So
`Holding<HeapStake, Heap, x>` is rejected with P0336, although its fields are
ordinary. A type parameter that takes types of any level is not known to be such an
argument either ([RFC 0166](../design/rfcs/0166-cells-record-the-exact-type.md),
proposed).

r[core.level]
`D` marks each type parameter and each associated type that takes types of any
level. The variables of the logic that a marked one brings
([core.check.trait](13-core.md)), its snapshot type and its model type, are each
of a sort `Type p` with a level parameter `p` of its own. Those of an unmarked
one are of `Type 0`. A declaration's level parameters are those of its type
parameters, and of the associated types that its bounds bring, in that order; an
associated type that a bound fixes brings none. The logical types, interfaces,
witnesses and definitions that Core makes from a declaration, and the context in
which a body is checked, take them as parameters. A use of the declaration puts in
the levels of the types it is used at. The mark of a type parameter of a trait's
member, or of a hidden type of a trait value, is an error. No other mark is an error
by itself. A wrong one on a declaration whose body is checked makes a check of
[core.level.check](159-proposed-type-levels.md) or of the kernel fail. On a trusted
declaration it is part of what is trusted.

r[core.level.check]
Wherever Core puts types in for type parameters or associated types (a call, the
address of a function, a type's arguments, evidence, an implementation's
associated types, the types that a trait value hides), the snapshot type and the
model type of each type put in for an unmarked one are of `Type 0` under the
context of the use, and those put in for a marked one are of `Type l` for some
level `l`. A proof type counts as one of `Type 0`. The type put in for an unmarked one
has an exact type ([mach.type](82-proposed-machine-model.md)) under that context,
which the use puts in as well (RFC 0166, proposed).

r[core.kernel.level]
A definition, an inductive type and the constructors, projections and recursors
of one take a fixed number of level parameters. A constant is used with that many
levels. A level is a number, a level parameter of the declaration being checked,
a level plus one, or the larger of two. The parameters of a declaration stand for
`Type 0` and what is above it, never for `Prop`, and `Prop` is not put in for one.
Two levels are equal when they have the same value for all values of the
parameters; there is no other way from a type of one level to one of another. The
type of a constant, and what it unfolds to, are its declaration's with the levels put
in. A field of an inductive type, other than a proposition, has at most the type's
level for all values of the parameters. The types of one declaration have one level.
A declaration is admitted once, with its parameters open. The recursor of a type
that is no proposition takes the level of its result as one parameter more. For that
one, and for the levels of the kernel's built-in constants, `Prop` may be put in,
as today. `funext` takes one level for the argument's type and one for the result's.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text until the
build PR that changes each.

| Rule | Revision |
|---|---|
| `core.decl.inductive` | "in `Type`" becomes "in the least level that holds its fields, with a level parameter for each marked type parameter". |
| `core.decl.inductive.group` | "all in `Type`" becomes "all of one level". |
| `types.logical.recursive` | "The type parameters of a logical struct or enum are logical types in `Type`" becomes "are logical types, of the levels that `logic.level.param` says". |
| `core.syntax.terms` | "recursors and these constants may have universe parameters, definitions have none" becomes "definitions, inductive types, recursors and these constants may have level parameters". |
| `core.any.kernel` | The constant for a trait value type takes a level parameter for each type that is abstracted. Its result stays in `Sort 1`. |
