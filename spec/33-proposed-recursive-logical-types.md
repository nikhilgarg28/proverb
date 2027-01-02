# 33. Proposed: recursive and nested logical types (RFC 0031)

**Every rule in this chapter is accepted by
[RFC 0031](../design/rfcs/0031-recursive-logical-types.md) and none is
implemented yet.** When the build lands, the `types.*` rules move to
chapter 2 beside `types.class.logical`, `logic.fn.total.nested` to
chapter 5, and `core.decl.inductive` to chapter 13. Decisions R1 to R6 of
[recursive-logical-types](../issues/recursive-logical-types.md) took the
recommended options.

r[types.logical.recursive]
A struct or enum declared `Logical` may mention itself in the declared
types of its fields. Each such *self-reference* is the whole declared
type of a field (a *direct* self-reference) or a nested self-reference
([types.logical.recursive.nested](33-proposed-recursive-logical-types.md)).
It is never inside a logical function type, a proof type, a permission, a
type parameter's argument, an associated type, `Snap`, `ModelOf`, an
opaque logical type or a trait, and never in a logical index. The type
parameters of a logical struct or enum are logical types of the levels
that [logic.level.param](05-logic.md) allows. A proof type or a runtime
type is not an argument for one. A violation is
P0239, which names the field and the position.

```
#[derive(Logical)]
enum List<A: Logical> { Nil, Cons(A, List<A>) }        // allowed

#[derive(Logical)]
enum Bad { B(Bad -> Prop) }                            // P0239
```

r[types.logical.recursive.nested]
A self-reference may be an argument of another logical struct or enum
`C`, or a component of a tuple, at a parameter of `C` that `C` declares
with no bound other than `Logical` and that `C`'s own fields use only as
[types.logical.recursive](33-proposed-recursive-logical-types.md) allows
a self-reference. This reads `C`'s declaration, private fields included.
A tuple counts as a logical struct with one parameter per component.

```
#[derive(Logical)]
enum Tree<A: Logical> { Node(A, List<Tree<A>>) }       // allowed

#[derive(Logical)]
enum Pred<A: Logical> { P(A -> Prop) }
#[derive(Logical)]
enum Worse { W(Pred<Worse>) }                          // P0239
```

r[types.logical.recursive.uniform]
Every self-reference applies the declaration to its own generic
parameters, in order and unchanged. `enum Nest<A: Logical> { Leaf(A),
Deep(Nest<(A, A)>) }` is P0239.

r[types.logical.recursive.mutual]
The items the fields of a logical struct or enum mention, and
transitively the items they mention, include the declaration itself only
through its self-references. Mentioning covers types, logic fns, declared
propositions, logical constants and implementations named in a field's
type, a proof field or an index. A cycle is P0239 at each of its
declarations.

r[types.logical.recursive.contents]
A logical struct or enum with a self-reference has no permission field,
no field of a runtime type, and no proof field whose proposition mentions
the declaration's type or a field of that type, directly or through
nesting. A proof field about other fields is allowed. A violation is
P0239.

r[types.logical.size]
Every logical struct and enum `T<A1, .., An>` has a pure logic fn
`T::measure_by(t: T<A1, .., An>, s1: A1 -> Nat, .., sm: Am -> Nat) -> Nat`,
given by the compiler, with one function `si` for each type parameter that `T`
counts, in the order of the parameters. What a type counts is in
[types.snapshot.size](108-proposed-recursive-types-in-proofs.md). A parameter that
only names something, as an allocator's does, has none. A type that counts none also
has `T::measure(t: T<A1, .., An>) -> Nat`, equal to `measure_by` with no function.
The measure of a value is one more than the sum over its fields of: `si` of a field
of type `Ai`; `D::measure_by` of a field of a logical struct or enum type `D<B..>`,
given the measure of each `B` it counts; the measure of the list of its elements for
an array or a slice; the sum of the components of a tuple; and nothing for any other
field. For each variant `V` the compiler gives `T::measure_eq_V`, and for a struct
`T::measure_eq_T`: the equation stating that sum for a value built from the given
fields, in which a field that counts nothing does not appear. `measure_by` and
`measure` are public; each equation is visible where the fields it names are. A type
may declare a function with one of these names itself, and the name then means the
declared one, as [types.snapshot.size](108-proposed-recursive-types-in-proofs.md)
says.

r[logic.fn.total.nested]
For [logic.fn.total](05-logic.md), there must be one ordering of the
parameters that works for all recursive calls. At each call, skip the
parameters passed unchanged in that order. There must be a first
parameter passed a different argument. That argument must be a
structurally smaller part of the parameter. Later arguments may be
anything of the required types. The order of the matches in the body
does not matter.

An unchanged argument is the parameter itself. A smaller part is a
variable bound by matching the parameter and following one or more
direct recursive fields, in a nested pattern or successive matches.
At each step the field’s declared type before instantiation must be the
constructor’s own type. A path through a container or tuple does not
count. If no order works, the function needs `#[decreases(e)]`.
Without either justification the error is P0312. [RFC 0257](../design/rfcs/0257-structural-order.md)

r[core.decl.inductive]
Each logical struct and enum of a program is an inductive declaration of
the logic in `D`, at the least level that holds its fields, with a level
parameter for each marked type parameter. It has one parameter per type parameter, one
constructor per variant (`mk` for a struct), and one constructor argument
per field in order. The kernel admits it by Lean 4's rules for inductive
types without indices: uniform parameters, strict positivity, and nested
occurrences by auxiliary types specialized in order of first occurrence,
checked as one mutual block and restated in the source types. Admission
adds the type, its constructors, `T.rec` and `T.rec_1` .. for the
auxiliaries, of Lean 4's shape (motives in block order, minor premises
per constructor in block order, then induction hypotheses per argument of
a block type), universe-polymorphic in the motive, with iota reduction.
Snapshots of runtime types keep their sum and product encoding. The
prelude's inductive types are admitted the same way. A recursive logic fn
is a recursor application or `WellFounded.fix` on
its measure, never a recursive constant; a measured one has a generated
unfolding equation, which is what `unfold!` gives for it. A declared
proposition with arms is admitted by
[core.decl.prop](70-proposed-inductive-propositions.md).

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `types.class.logical` | Adds: "It may mention itself as [types.logical.recursive](33-proposed-recursive-logical-types.md) allows; its type parameters are logical types." |
| `logic.fn.total` | Adds a reference to `logic.fn.total.nested` for what counts as structural. |
| `core.syntax.programs` | A program also lists its inductive declarations, admitted before its logical definitions. |
| `core.syntax.decls` | "logic functions and logical types" becomes "logic functions, and logical types as inductive declarations ([core.decl.inductive](33-proposed-recursive-logical-types.md))". |
| `core.syntax.terms` | Adds: the kernel's prelude includes `Acc`, `WellFounded`, `WellFounded.fix`, `WellFounded.fix_eq`, the well-foundedness of `<` on `Nat`, and `PProd`, as fixed constants with written types; definitions, inductive types, recursors and these constants may have level parameters. |
