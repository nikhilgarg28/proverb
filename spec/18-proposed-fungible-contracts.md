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

r[fn.contract.fixed]
The type of a permission entry is fixed before the scope is searched. A
generic parameter that occurs in it takes its value as any generic
parameter does, from the call's arguments and written type arguments, or
from the type of an entry passed with `#`. It never takes its value from a
permission found in scope, and a call that leaves such a parameter open is
rejected.

r[fn.contract.find]
A permission entry that is not passed explicitly is found among the
permissions in scope by exactly its type. A call or a return with no
permission of that type in scope is rejected. Otherwise one is taken,
however many there are.

r[fn.contract.find.choice]
Where several permissions in scope have the type, the one taken is the one
with no name that came into scope last, or, where every one has a name,
the named one that came into scope last.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `fn.contract.only` | Adds that every entry's type is `Fungible` (`fn.contract.fungible`). "An index that the caller should not have to write is an inferred generic parameter" holds of a parameter that an argument fixes, and no longer of one that only a permission in scope could fix (`fn.contract.fixed`) |
| `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `elab.perm-search`, and the row of `elab.table` for a call with a `needs` block | "Exactly one must match" is replaced by `fn.contract.find` and `fn.contract.find.choice`. Types are still compared syntactically after evaluation, and the search still does no arithmetic |
| `perm.state.choose` | Withdrawn. A permission of which two values may differ in state is not `Fungible` and is an ordinary parameter, so its example becomes `fn spend(pool: &Pool, k: u32, b: &mut Budget(pool.id)) needs(@(b.left >= k))`. For a `Fungible` permission with state, the propositions a contract states about an entry are checked against the permission taken, and no other is tried |
| `mem.trusted`, `mem.alloc.sys` | `lo`, `hi`, `f` and `n` in the primitives and in `free` are fixed by a written argument or by a permission passed with `#`, and not by a permission in scope. One that is to be written is a declared generic parameter |
| `gen.interface.perm`, `gen.std.iter`, `fn.closure.move.needs`, and `Scope` in `life.lend` | The associated permission types `Needs` and `Token<k>` are declared `: Fungible`. `using` writes the key when it calls `exit` |
| `mem.tokens`, `mem.alloc.block`, `life.types` | The standard library implements `Fungible` for the five memory permissions, for `Block` and for `Alive` |
