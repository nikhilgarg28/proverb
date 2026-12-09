# 32. Proposed: recursive and nested logical types (RFC 0030)

**Every rule in this chapter is proposed by
[RFC 0030](../design/rfcs/0030-recursive-logical-types.md). None is
accepted and none is implemented.** If the RFC is accepted, the `types.*`
rules move to chapter 2 beside `types.class.logical`, `logic.fn.total.nested`
to chapter 5, and `core.decl.inductive` to chapter 13. Decisions R1 to R4
of [recursive-logical-types](../issues/recursive-logical-types.md) are open.

r[types.logical.recursive]
A struct or enum declared `Logical` may mention itself in the types of its
fields and variant payloads. Each such *self-reference* is strictly
positive: it is the whole type of a field, a component of a tuple, the
result (never a parameter) of a logical function type, or a nested
occurrence ([types.logical.recursive.nested](32-proposed-recursive-logical-types.md)), each in a position that
is itself allowed. A self-reference is never an argument of a permission,
a proof type, a type parameter, an associated type, `Snap`, an opaque
logical type or a trait, and never in a logical index. A struct or enum
that is not `Logical` does not contain itself except through an
indirection. A violation is P0237, which names the field and the position.

```
#[derive(Logical)]
enum List<A> { Nil, Cons(A, List<A>) }          // allowed

#[derive(Logical)]
enum Bad { B(Bad -> Prop) }                     // P0237: a parameter of a function type
```

r[types.logical.recursive.nested]
A self-reference may be an argument of another logical struct or enum `C`
at a parameter `P` of `C` that `C`'s own fields use only strictly
positively, by these rules applied to `C` with `P` in place of the
self-reference. Positivity reads `C`'s declaration, private fields
included. `C` is not the declaration itself and does not mention it.

```
#[derive(Logical)]
enum Tree<A> { Node(A, List<Tree<A>>) }         // allowed: List uses A positively

#[derive(Logical)]
enum Pred<A> { P(A -> Prop) }
#[derive(Logical)]
enum Worse { W(Pred<Worse>) }                   // P0237: Pred uses A negatively
```

r[types.logical.recursive.uniform]
Every self-reference applies the declaration to its own generic
parameters, in order and unchanged. `enum Nest<A> { Leaf(A),
Deep(Nest<(A, A)>) }` is P0237.

r[types.logical.recursive.mutual]
No two declarations mention each other, directly or through other
declarations; a cycle of declarations is P0237 at each of its
declarations. A nested occurrence is not a cycle unless the container's
declaration mentions the type.

r[types.logical.size]
Every logical struct and enum `T<ps>` has a pure logic fn
`T::size(t: T<ps>) -> Nat`, given by the compiler. The size of a value is
one more than the sum of the sizes of its fields, where a field counts the
`size` of its logical struct or enum type, a tuple the sum of its
components, and any other field 0. For each variant and each field of a
type that has a `size`, the compiler gives the lemma
`T::size_field_<V>_<i>` that the field's size is less than the value's.
`size` is not declared by a source `impl` and a source declaration named
`size` on `T` clashes (P0219).

r[logic.fn.total.nested]
In [logic.fn.total](05-logic.md), a recursive call is structural when its
argument at one parameter, the same at every recursive call, is a
variable bound by a `match`, at any depth, on that parameter, at a field
whose type is the declaration's own type or a tuple that contains it. A
call on a part reached through a nested occurrence is not structural: it
needs `#[decreases(e)]`, and its obligation is usually discharged with
`size` and the container's lemmas. A call that is neither is P0312.

r[core.decl.inductive]
Each logical struct and enum of a program is an inductive declaration of
the logic in `D`: its generic parameters are the type's parameters, each
variant (one for a struct) a constructor with the payload's fields as
arguments, in `Type`. The kernel admits it by the rules of Lean 4's
kernel for inductive types without indices: uniform parameters, strict
positivity, consistent universe levels, nested occurrences by auxiliary
types declared mutually and translated back. Admission adds the type, its
constructors, and the recursor of its block with its computation rules.
Elaboration may use the recursors and terms built from them; a recursive
logic fn is a recursor application or a well-founded fixed point of its
measure, never a recursive constant.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `types.class.logical` | Adds: "It may mention itself as [types.logical.recursive](32-proposed-recursive-logical-types.md) allows." |
| `logic.fn.total` | Adds a reference to `logic.fn.total.nested` for what counts as structural. |
| `core.syntax.decls` | "logic functions and logical types" becomes "logic functions, and logical types as inductive declarations ([core.decl.inductive](32-proposed-recursive-logical-types.md))". |
