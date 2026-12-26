# 159. Proposed: types that hold records (RFC 0159)

[RFC 0159](../design/rfcs/0159-type-levels.md) proposes these rules. None is
accepted or implemented. Once they are built, the `logic.*` rules move to
chapter 5 and the `core.*` rules to chapter 13.

r[logic.level]
Every type has a *level*, a number. A primitive type, `Int`, `Nat`, `Bool`, an
address and every other type that is not made of parts has level 0.
`foundation::typed::Rec`, the record that typed memory keeps of a stored value
(`mach.model`), has level 1, because it can hold a value of any type of level 0.
A type made of parts has the largest level of its parts. The parts of a struct
or enum are the types of its fields; those of a logical function type its
argument and result types. `Prop`, a proof type and a declared proposition have
level 0, whatever they are about. A logical type has the level of its values'
type; a runtime type the larger of the levels of its snapshot type and its model
type. A type of level 0 is *ordinary*. A program does not write levels, and none
is chosen by search: each follows from the declarations of the types.

r[logic.level.param]
Which types a type parameter takes follows from where it is declared:

| Declared by | It takes |
|---|---|
| A struct, enum, union or declared proposition | Types of any level, unless a field's type, or a condition of the proposition, uses it where only ordinary types are taken. Then it takes ordinary types |
| A function, logic fn, trait or implementation, with bounds that give `Logical`, by themselves or through supertraits | Types of any level |
| A function, logic fn, trait or implementation, otherwise | Ordinary types |
| A member of a trait, for itself | Ordinary types |

`Self` in a trait, and an associated type, count as declared with the bounds
that the trait gives them: `Self` in `trait Charter: Logical` and `Stake` in
`trait Corp { type Stake: Charter; .. }` take any level, and `type Item;`
ordinary types. The model type of a runtime type parameter is ordinary, whatever
bound it has. A type that a trait value hides is ordinary. A function's body
plays no part. A definition is checked once, for all levels of its parameters
together, and a use of it checks no body again.

r[logic.level.arg]
A type given for a parameter that takes ordinary types is ordinary, and so is
the type that an implementation gives for such an associated type. Where it is
not, the program is rejected with P0336 at that type. Inside a definition, a
parameter that takes types of any level is not known to be ordinary. A type
whose values are stored in memory is given for such a parameter by every
function that stores one, so a value that holds a `Rec` is never in typed memory.

r[core.level]
`D` marks each type parameter and each associated type that takes types of any
level. The variables of the logic that a marked one brings
([core.check.trait](13-core.md)), its snapshot type and its model type, are each
of a sort `Type p` with a level parameter `p` of its own. Those of an unmarked
one are of `Type 0`. A declaration's level parameters are those of its type
parameters, and of the associated types that its bounds bring, in that order.
The logical types, interfaces, witnesses and definitions that Core makes from a
declaration, and the context in which a body is checked, take them as parameters.
A use of the declaration puts in the levels of the types it is used at. The mark of
a type parameter of a trait's member, or of a hidden type of a trait value, is
an error. No other mark is an error by itself: one that is wrong makes a check
of [core.level.check](159-proposed-type-levels.md) or of the kernel fail.

r[core.level.check]
Wherever Core puts types in for type parameters or associated types (a call, the
address of a function, a type's arguments, evidence, an implementation's
associated types, the types that a trait value hides), the snapshot type and the
model type of each type put in for an unmarked one are of `Type 0` under the
context of the use, and those put in for a marked one are of `Type l` for some
level `l`.

r[core.kernel.level]
A definition, an inductive type and the constructors, projections and recursors
of one take a fixed number of level parameters. A constant is used with that many
levels. A level is a number, a level parameter of the declaration being checked,
a level plus one, or the larger of two. Levels stand for `Type 0` and what is
above it, never for `Prop`. Two levels are equal when they have the same value
for all values of the parameters; there is no other way from a type of one level
to one of another. The type of a constant, and what it unfolds to, are its
declaration's with the levels put in. A field of an inductive type, other than a
proposition, has at most the type's level for all values of the parameters. A
declaration is admitted once, with its parameters open. The recursor of a type
that is no proposition takes the level of its result as one parameter more, and
`funext` takes one level for the argument's type and one for the result's.
