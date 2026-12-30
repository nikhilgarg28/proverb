# 127. Types that contain each other

[RFC 0127](../design/rfcs/0127-types-that-contain-each-other.md), accepted on
2026-12-25, gives these rules, and they are implemented, except that a measure in
a cycle of logic fns cannot be an `Int` yet
([logic-fn-cycles-left](../issues/logic-fn-cycles-left.md)). They build on chapter
33 and on [chapter 108](108-proposed-recursive-types-in-proofs.md). Their text
stays here until the rules of accepted RFCs move to their chapters: the `types.*`
rules to chapter 2, `logic.*` to chapter 5 and `core.*` to chapter 13. Where
chapters 5, 14, 33 and 108 say less, this chapter holds. The revisions listed at
its end are implemented too, and that section keeps its wording until the rules
move.

r[types.group]
A struct, enum or union *contains* the structs, enums and unions that stand in
the declared types of its fields other than proof fields, at any depth, as the
type itself or as an argument. A type is read there with each associated type
and each model type that is known written out. An argument of a generic
declaration brings with it the associated types and model types of that argument
that the declaration's snapshot type keeps. The target of a `Ptr`, a type whose
size or alignment is asked, an argument of `typeid` and a logical index are not
contained. Two declarations that reach each other by containing are in one
*group*. Any other declaration is a group of its own. A program does not write
groups down: the members may stand in any order, module and file of a package.

r[types.group.params]
The members of a group of more than one have the same type parameters: as many,
in the same order. They also have the same of those other parameters, logical
ones and constants, that the snapshot type of any member keeps. Names may
differ, and so may lifetimes and other parameters that no snapshot type keeps.
Where a member stands in a member's field, it is applied to those parameters of
the declaration it stands in, in order and unchanged. For logical types a
violation is P0239 at each member it is about. Runtime types that violate this
compile and run, and have no snapshot
([types.group.snapshot](127-proposed-types-in-groups.md)).

r[types.group.snapshot]
[types.snapshot.recursive](108-proposed-recursive-types-in-proofs.md) and the
rules under it apply to a group of runtime types as to one type. Every member of
a group of more than one counts as containing itself, and what those rules say of
`T`, of `Snap<T>` and of a field whose type mentions `T` they say of every
member. The members have snapshots when each meets the conditions and
[types.group.params](127-proposed-types-in-groups.md); if one does not, none has
one, and P0291 names the member and the field in the way. The proposition
of a proof field, and a logical index in a field's type, may not depend on the
declaration they stand in, in the sense of
[logic.fn.total.group](127-proposed-types-in-groups.md): the snapshot type would
be needed before it is declared. For a proof field that is P0291 at the field.
For an index it is P0291 at a fact about a value of the type.

r[types.group.logical]
Logical structs and enums may form a group. A member that stands in a member's
field is a self-reference in the sense of
[types.logical.recursive](33-proposed-recursive-logical-types.md) and the rules
under it, and is allowed where those allow one. What
`types.logical.recursive.contents` says of the declaration's type it says of
every member. A cycle that passes through a logic fn, a declared proposition, a
logical constant, an implementation, a proof field or an index stays P0239 at
each of its declarations. A group does not mix runtime and logical types: a
logical type that contains the snapshot of a runtime type that contains it is
P0239, at the logical type.

r[types.group.size]
Each member has `measure_by`, `measure` and their equations as
[types.logical.size](33-proposed-recursive-logical-types.md) and
[types.snapshot.size](108-proposed-recursive-types-in-proofs.md) state them. The
measure of a field whose type is another member is that member's measure.

r[logic.fn.total.group]
A logic fn *depends on* every declaration named in its signature, its measure
or its body, and on what each of those depends on: a type on the declarations
in its fields, a proposition on those in its arms, a constant on those in its
value, an implementation on those in its members. Two or more logic fns that
depend on each other form a *cycle*. A cycle is accepted when every way from one
of them back to itself goes only from the body of one of them to a call of
another or of itself, and:

1. each has `#[decreases(e)]`, all of them a `Nat` or all of them an `Int`;
2. where the body of one names one of them, it is a call with all its arguments,
   and the callee's measure at those arguments is smaller than the caller's own,
   and non-negative for an `Int`; both are proof obligations where the call
   stands;
3. they have the same number of type parameters, and each such call passes the
   caller's on in order and unchanged;
4. each is a free function or an associated function of an implementation
   without a trait.

So no signature and no measure of one depends on one of them, also not through
another declaration, and `names!` of a member is not a call. A measure that is
not shown to be smaller is P0312 at the call. Any other violation is P0326, as
each cycle is today, at the function or the mention it is about. A call of one by code outside the cycle, `unfold!` and `g.open` work as
for any other logic fn. A cycle through a declared proposition stays
[logic.prop.decl.mutual](70-proposed-inductive-propositions.md)'s, and one
through a trait's logic members stays `core.check.generic-logic`'s.

r[core.decl.inductive.group]
An inductive declaration of
[core.decl.inductive](33-proposed-recursive-logical-types.md) names one or more
types `T1, .., Tn`, all at one level and with the same parameters, and their
constructors. A group of logical types, or of snapshot types
([core.check.snapshot.inductive](108-proposed-recursive-types-in-proofs.md)), is
one declaration, its members in the order of their full paths. The parameters of
the snapshot types of a group are those that any member needs. The kernel admits
it by Lean 4's rules for a mutual block: strict positivity of every `Ti` in every
constructor, and auxiliary types for nested occurrences after `Tn`. They come in
the order in which Lean makes them: at the first occurrence of a container at
given arguments, the container's whole group at those arguments, in that group's
own order. Admission adds each type, its constructors and `Ti.rec`, and
`T1.rec_1` .. for the auxiliaries. Each recursor has one motive per type of the
block and one minor premise per constructor of the block, in block order. A
declaration with one type means what it means today.

r[core.decl.inductive.cases]
`T.cases` is a definition by `T.rec`, as Lean's `T.casesOn` is. It takes the
parameters, one motive, one minor premise per constructor of `T` without
induction hypotheses, and the value. Applied to a constructor it reduces to that
constructor's minor premise at the fields. A kernel checks it and unfolds it as
any other definition: it has no rule for it, and admission of `T` does not add
it. The elaborator defines it for each kind of motive that a program needs. A
`cases` and a `match` that uses no induction hypothesis are written with it.

## Existing rules this chapter would revise

These revisions are accepted and not yet built. The rules named keep their text
until the build PR that changes each.

| Rule | Revision |
|---|---|
| `types.logical.recursive.mutual` | Its first sentence excepts containment between the members of a group (`types.group.logical`). A cycle of any other kind stays P0239. |
| `types.logical.recursive.uniform` | Speaks of a group of one. `types.group.params` says the same of a larger one. |
| `types.logical.recursive.contents` | "The declaration's type" becomes "the type of any member of its group". |
| `types.snapshot.recursive`, `types.snapshot.recursive.proof` | Speak of every member of a group (`types.group.snapshot`). |
| `types.snapshot.recursive.held` | Drops "and no other type that `T` mentions contains `T` in its declaration". |
| `core.check.snapshot.inductive` | "The snapshot type of each runtime struct, enum and union is an inductive declaration" becomes "of each group". Its parameters are those that a constructor argument of any member mentions. |
| `types.logical.model.structural` | The row that RFC 0108 adds covers a member of a group: without a `Model` of its own, its model is its snapshot. |
| `logic.fn.total` | "There is no mutual recursion for now" becomes a reference to `logic.fn.total.group`. |
| `core.decl.inductive` | "Each logical struct and enum of a program is an inductive declaration" becomes "Each group" (`core.decl.inductive.group`). |
| Chapter 14, "Recursion with a measure" | The three definitions of a logic fn with a measure become, for a cycle, one functional for each, one recursion on fuel that gives a pair, and each fn as a part of it. |

`logic.prop.decl.mutual` does not change: declared propositions still do not
name each other.
