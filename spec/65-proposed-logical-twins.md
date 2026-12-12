# 65. Proposed: logical twins of native types (RFC 0065)

**Every rule in this chapter is proposed by
[RFC 0065](../design/rfcs/0065-logical-twins.md), which the owner has not
yet accepted.** The owner took its decisions on 2026-12-11 and 2026-12-12
(issues/logical-twins.md), and they were built on the std branch before
this record was written. On acceptance, `core.check.bound` and
`core.check.reserved` move to chapter 13 after `core.syntax.decls`,
`logic.hole.length` to chapter 5 after `logic.hole.fact`, and
`logic.index.list` to chapter 5 after `logic.hole.store`. The same RFC
revises `types.logical.snapshot` and `types.logical.model.structural` in
chapter 2 in place.

A native type whose contents need a logical type has a *twin*: a logical
type declared in Core's prelude. Arrays and slices have `List`.

r[core.check.bound]
Some declarations of the prelude have a readable declaration in `std`,
bound to the prelude's by language item: the logical types `List`
(language item `list`, the twin of array and slice contents) and `Asset`
(`asset`), the trait `Charter` (`charter`) with its interface, and the
trusted deed rules (`deed.create` and the others). `D` records each such
declaration, as written, with the name of the prelude declaration it is
bound to. Each must be the prelude's declaration of that name, or the
program is rejected at it. "Be" means the same terms, compared as written:
binders are by position, so the names of bound variables do not matter,
and universe levels, constructor names and their order must match. A
logical type has the same parameters, type and constructors; a trusted
rule has the same signature, its logical arguments, `needs` and `gives`
renamed in order; a trait has the same interface, parameters, indices,
associated types, supertraits and members. Every use names the prelude's
declaration; the library's is its source, and nothing of it is trusted.
Only `std` declares language items (RFC 0018), so only `std` is bound.

r[core.check.reserved]
Some prelude inductive types are reserved to the prelude: `Asset`, which
only the deed rules supply. A program may name such a type, but no term or
definition of the program names its constructors or its recursor; the
kernel admits them for the prelude and refuses them in a program. So no
term outside the prelude builds a value of the type or takes one apart.

r[logic.hole.length]
Before the three things of `logic.hole`, the searcher replaces in the goal
each length of an array's contents by the array's type's length, and
searches for the goal so stated; if that fails, it searches for the goal
as written. A length of an array's contents is `len(b)`, for `b` an
expression of type `[T; N]` whose model is the array's list, where `len`
is a logic fn whose application to that list is, after evaluation, the
prelude's length of it (`std::logical::len` is one). The searcher builds
the proof that the two lengths are one from the array's snapshot, which
carries it, and the list's recursor; it assumes no lemma. Only the goal is
rewritten: a fact about `len(b)` in scope is read as written.

```proverb
fn zeros(b: [u8; 4])
    needs(@(forall |i: Nat| i < 4 ==> b[i] === 0))   // `b[i]` needs `i < len(b)`
{}
```

r[logic.index.list]
In logical code, `e[i]` for `e` whose model is a `List` (an array or a
slice) is `std`'s `get(e, i)`, the logic fn with language item `list.get`,
and owes its `needs`: `i < len(e)`.
