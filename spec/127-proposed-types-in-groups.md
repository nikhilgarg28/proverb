# 127. Proposed: types that contain each other

[Proposed RFC 0127](../design/rfcs/0127-types-that-contain-each-other.md)
proposes these rules. None is accepted or implemented. They build on chapter 33
and on [chapter 108](108-proposed-recursive-types-in-proofs.md). If the owner
accepts them, the `types.*` rules move to chapter 2, `logic.*` to chapter 5 and
`core.*` to chapter 13.

r[types.group]
A struct, enum or union *mentions* the structs, enums and unions named in the
declared types of its fields, at any depth, except in a proof field, a logical
index, `typeid`, a size or an alignment, and as the target of a `Ptr`. Two
declarations are in one *group* when each reaches the other by mentions. A
declaration that no other reaches back is a group of its own. A program does
not write groups down: the members may stand in any order, module and file of
a package.

r[types.group.params]
The members of a group with more than one member have the same generic
parameters: as many, of the same kinds in the same order, with the same
bounds. Their names may differ. A mention of a member in a member's field
applies it to the parameters of the declaration it stands in, in order and
unchanged. For logical types a violation is P0239 at each member it is about.
Runtime types that violate this compile and run, and have no snapshot
([types.group.snapshot](127-proposed-types-in-groups.md)).

r[types.group.snapshot]
[types.snapshot.recursive](108-proposed-recursive-types-in-proofs.md) and its
conditions apply to a group as to one type: "contains itself" is said of each
member of a group with more than one member, and where a condition speaks of
the type `T` in its own fields, it speaks of every member. The members have
snapshots when each of them meets the conditions and
[types.group.params](127-proposed-types-in-groups.md). If one does not, none of
them has a snapshot, and P0291 names the member and the field in the way. A
proof field of a member that mentions a field whose type mentions any member is
P0291 at that proof field.

r[types.group.logical]
Logical structs and enums may form a group. A mention of a member in a member's
field is a self-reference in the sense of
[types.logical.recursive](33-proposed-recursive-logical-types.md) and
[types.logical.recursive.nested](33-proposed-recursive-logical-types.md), and
is allowed where those allow one. A cycle that passes through a logic fn, a
declared proposition, a logical constant, an implementation, a proof field or
an index stays P0239 at each of its declarations.

r[types.group.size]
Each member has `size_by`, `size` and their equations as
[types.logical.size](33-proposed-recursive-logical-types.md) and
[types.snapshot.size](108-proposed-recursive-types-in-proofs.md) state them. The
size of a field whose type is another member is that member's size.

r[logic.fn.total.group]
Logic fns may call each other. The logic fns whose bodies reach each other by
mentions, more than one, are a *cycle*, and are accepted when:

1. each has `#[decreases(e)]`, all of them a `Nat` or all of them an `Int`;
2. each mention of one in the body of one is a call with all its arguments, and
   the callee's measure at those arguments is smaller than the caller's own,
   and non-negative for an `Int`; both are proof obligations where the call
   stands;
3. they have the same type parameters with the same bounds, and each such call
   passes the caller's on in order and unchanged;
4. no signature and no measure of one mentions one of them;
5. each is a free function or an associated function of an implementation
   without a trait.

A violation is P0312 at the function or the call it is about. A call of one by
code outside the cycle, `unfold!` and `g.open` work as for any other logic fn.
A cycle through a trait's logic members stays as
[gen.trait.default](07-traits.md) and `core.check.generic-logic` have it.

r[core.decl.inductive.group]
An inductive declaration of [core.decl.inductive](33-proposed-recursive-logical-types.md)
names one or more types `T1, .., Tn`, all in `Type` and with the same
parameters, and their constructors. A group of logical types, or of snapshot
types ([core.check.snapshot.inductive](108-proposed-recursive-types-in-proofs.md)),
is one declaration, its members in the order of their full paths. The
parameters of the snapshot types of a group are those that any member needs. The
kernel admits it by Lean 4's rules for a mutual block: strict positivity of
every `Ti` in every constructor, and auxiliary types for nested occurrences
after `Tn`, in order of first occurrence. Admission adds each type, its
constructors and `Ti.rec`, and `T1.rec_1` .. for the auxiliaries. Each recursor
has one motive per type of the block and one minor premise per constructor of
the block, in block order. A `cases` on a value of `Ti` is `Ti.cases`, a
definition by `Ti.rec` with one motive and only the constructors of `Ti`. A
declaration with one type means what it means today.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their text until the
owner decides the RFC.

| Rule | Revision |
|---|---|
| `types.logical.recursive.mutual` | Its first sentence excepts mentions between the members of a group (`types.group.logical`). A cycle of any other kind stays P0239. |
| `types.logical.recursive.uniform` | Speaks of a group of one. `types.group.params` says the same of a larger one. |
| `types.snapshot.recursive.held` | Drops "and no other type that `T` mentions contains `T` in its declaration" (`types.group.snapshot`). |
| `types.logical.model.structural` | The row that RFC 0108 adds covers a member of a group: without a `Model` of its own, its model is its snapshot. |
| `logic.fn.total` | "There is no mutual recursion for now" becomes a reference to `logic.fn.total.group`. |
| `core.decl.inductive` | "Each logical struct and enum of a program is an inductive declaration" becomes "Each group" (`core.decl.inductive.group`). |

`logic.prop.decl.mutual` does not change: declared propositions still do not
name each other.
