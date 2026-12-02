# 18. Proposed: fungible contracts (RFC 0003)

**Every rule in this chapter is proposed by
[RFC 0003](../design/rfcs/0003-fungible-contracts.md). None is accepted
and none is implemented.** If the RFC is accepted, `perm.fungible` and
`perm.fungible.builtin` move to chapter 8, the four `fn.contract.` rules
move to chapter 4, and the existing rules listed at the end of this
chapter are revised as it says.

## The interface

r[perm.fungible]
`Fungible` is the interface of logical types of which any two values that
exist at the same time have the same snapshot. Its one member is a law, so
an implementation is a proof of it.

```
interface Fungible: Logical {
    logic fn same(a: &Self, b: &Self) -> @(snap(a) === snap(b));
}
```

The two arguments of `same` may be one value, as any two `&` arguments may
be ([perm.rules.validate-two.borrowed](08-permissions.md)). `Self` may be a
permission, so a call of `same` is a resource step
([logic.fn.kinds](05-logic.md)).

A permission type has the property for one of three reasons. Its type says
everything, so its snapshot is the unit value and there is nothing to
compare. Or two values of it cannot exist together, and `same` is proved
from the contradiction. Or two may exist together and the token rules show
that they agree, as two fractions of one cell agree on the value stored
([mem.frac](09-memory.md)).

r[perm.fungible.builtin]
Every proof type `@P`, `Token<R>(loc, v)` and every tuple of `Fungible`
types is `Fungible`, and no implementation is written for any of them. A
logical struct or enum is `Fungible` only through an implementation.

## Contracts

r[fn.contract.fungible]
The type of every entry of a `needs` or `gives` block is `Fungible`. An
entry whose type is an associated type is allowed only where the interface
bounds that type, as in `type Needs: Fungible`. A permission of any other
type is passed and returned as an ordinary parameter or result.

r[fn.contract.determined]
The type of every entry of a `needs` block is determined by the function's
ordinary parameters, and the type of every entry of a `gives` block by its
ordinary parameters and results. A generic parameter that occurs in an
entry's type must also occur in the type of an ordinary parameter, or for
`gives` of a result, outside any associated type and any operator. A
declaration with an entry that is not so determined is rejected. Either
the entry or the parameter is then made an ordinary parameter or result.

r[fn.contract.find]
A permission entry that is not passed explicitly is found among the
permissions in scope by exactly its type, which the call's ordinary
arguments give. A call or a return with no permission of that type in
scope is rejected. Otherwise one is taken, however many there are.

r[fn.contract.find.choice]
Where several permissions in scope have the type, the one taken is the one
with no name that came into scope last, or, where every one has a name,
the named one that came into scope last.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `fn.contract.only` | Adds that every entry's type is `Fungible` (`fn.contract.fungible`) and determined (`fn.contract.determined`). "An index that the caller should not have to write is an inferred generic parameter" holds only of an index that an ordinary parameter's type determines; any other is an ordinary logical parameter, and the caller writes it |
| `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `elab.perm-search`, and the row of `elab.table` for a call with a `needs` block | "Exactly one must match" is replaced by `fn.contract.find` and `fn.contract.find.choice`. Types are still compared syntactically after evaluation, and the search still does no arithmetic. A permission passed with `#` no longer fixes a parameter, since none is left open |
| `perm.state.choose` | Withdrawn. A permission of which two values may differ in state is not `Fungible` and is an ordinary parameter, so its example becomes `fn spend(pool: &Pool, k: u32, b: &mut Budget(pool.id)) needs(@(b.left >= k))`. For a `Fungible` permission with state, the propositions a contract states about an entry are checked against the permission taken, and no other is tried |
| `mem.trusted`, `mem.alloc.sys` | `cell_ref`, `range_at`, `range_at_mut`, `range_slice`, `range_slice_mut` and `free` leave `f`, `lo`, `hi` and `n` to the permission found, and would be rejected as written. Each takes what no parameter determines as an ordinary parameter: the index, as `cell_ref(p, f)`, or the permission, whose type then determines its indices. There is no inferred generic parameter that only a permission determines |
| `ops.using`, `life.lend` | `Scope::exit` has a key that `&self` does not determine, and takes it as an ordinary parameter: `fn exit(&self, k: Key) needs(Token<k>)`. `using` passes the key |
| `gen.interface.perm`, `gen.std.iter`, `fn.closure.move.needs`, and `Scope` | The associated permission types `Needs` and `Token<k>` are declared `: Fungible` |
| `mem.tokens`, `mem.alloc.block`, `life.types` | The standard library implements `Fungible` for the five memory permissions, for `Block` and for `Alive` |
