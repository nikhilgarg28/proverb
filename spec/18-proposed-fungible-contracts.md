# 18. Proposed: contracts, fungibility and capabilities (RFC 0003)

**Every rule in this chapter is proposed by
[RFC 0003](../design/rfcs/0003-fungible-contracts.md). None is accepted
and none is implemented.** If the RFC is accepted, `perm.fungible`,
`perm.fungible.builtin` and `perm.root` move to chapter 8, the
`fn.contract.` rules and `fn.entry.roots` move to chapter 4,
`ops.abort.authority`, `ops.no-test`, `ops.as.value` and `ops.assurance`
move to chapter 6, `mem.alloc.heap` moves to chapter 9, `static.mut.globals`
to chapter 3 and `trust.import.roots` to chapter 11, and the existing rules
listed at the end of this chapter are revised as it says.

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
Every proof type `@P`, `Token<R>(loc, v)`, every root permission
([perm.root](#root-permissions)) and every tuple of `Fungible` types is
`Fungible`, and no implementation is written for any of them. A logical
struct or enum is `Fungible` only through an implementation.

## Contracts

r[fn.contract.fungible]
The type of every entry of a `needs` or `gives` block is `Fungible`. An
entry whose type is an associated type is allowed only where the interface
bounds that type, as in `type Needs: Fungible`. A permission of any other
type is passed and returned as an ordinary parameter or result.

r[fn.contract.determined]
The type of every entry of a `needs` or `gives` block is determined by
what a call writes, and by nothing in scope. A generic parameter, logical
or type, that occurs in an entry's type is one of two kinds.

- It is *determined* if it also occurs in the type of an ordinary
  parameter, outside any associated type and any operator. The argument's
  type then says what it is.
- Otherwise it is *explicit*. A call fixes it in one of two ways: by
  writing it as a generic argument, or by passing with `#` an entry in
  whose type it occurs, outside any associated type and any operator, as
  an ordinary argument's type would determine it. Where a call does both,
  or passes two such entries, they must agree. Where it does neither and
  the declaration gives a default, the parameter is the default. It is
  never taken from what the call does not write: not from a permission
  found in scope, and not from an expected type. A call that fixes no
  value for an explicit parameter that has no default is rejected.

r[fn.contract.determined.gives]
For an entry of a `gives` block more is known. A generic parameter is also
determined if it occurs in the type of a result. And the entry's type may
mention the entries of the `needs` block, by name and by state, since each
is fixed before the function returns. In either block an entry may mention
an entry written before it.

r[fn.contract.find]
A permission entry that is not passed explicitly is found among the
permissions in scope by exactly its type, which the call's ordinary
arguments, generic arguments and passed entries give. A call or a return with no permission of that type in
scope is rejected. Otherwise one is taken, however many there are.

r[fn.contract.find.choice]
Where several permissions in scope have the type, the one taken is the one
with no name that came into scope last, or, where every one has a name,
the named one that came into scope last.

## Root permissions

r[perm.root]
`Abort`, `Heap`, `Host` and `Globals` are permission types declared by the
specification, beside `Token`. They take no parameters and have no fields.
No token rule yields one, no literal builds one, and no function returns
one that it was not given. In every other way a root permission is an
ordinary permission: it is never `Copy`, it is `Discard`, it is borrowed by
`&`, and it may be a field ([perm.fields](08-permissions.md)).

| Root | Holding it authorizes |
|---|---|
| `Abort` | Ending the process abnormally |
| `Heap` | Obtaining a block from the system allocator |
| `Host` | Every other interaction with the operating system |
| `Globals` | Acquiring a `static mut` |

What an operation does inside the host is part of the operation and needs
no second root. Returning a block needs the block's token
([mem.alloc.block](09-memory.md)) and no root.

r[fn.entry.roots]
An entry is the function selected as an executable's `main`, or a defined
`extern fn`. The `needs` block of an entry may hold root permissions, by
value, each at most once, and nothing else. When an entry is entered from
outside checked code, one permission of each type it lists exists at the
start of its body. A root permission comes to exist in no other way. A
call of the same function from Proverb code is an ordinary call, and
discharges its `needs` block as any call does. An `extern fn` that lists a
root gives no function pointer, as no function with a `needs` block does
([fn.pointer.from](04-functions.md)).

## Stopping, arithmetic and conversion

r[ops.abort.authority]
`abort` needs `&Abort`: `fn abort() -> ! needs(&Abort)`. In the core,
`abort` takes the borrowed permission as an operand, and the core checker
rejects an `abort` that has none. `assert` is a library function that
calls `abort`, and needs `&Abort`.

r[ops.no-test]
No built-in operation tests at run time. `+`, `-`, `*`, negation, the
compound assignments, a conversion by `as` to a type that does not hold
every value of the source type, and the division of the least value of a
signed type by -1 are proved: that the result is a value of its type is an
obligation at the use, discharged as a hole. Holding `Abort` does not
change this. A test is written, as an `assert` or as an operation that
takes an assurance ([ops.assurance](#stopping-arithmetic-and-conversion)).

r[ops.as.value]
`x as T` is defined where the type of `x` and `T` are both integer types,
and from `char` to `u32`. Its result has the value of `x`. Where every
value of the source type is a value of `T` there is no obligation.
Otherwise, that `x` is a value of `T` is an obligation at the use
([ops.no-test](#stopping-arithmetic-and-conversion)). `as` converts no
other pair of types.

r[ops.assurance]
`Assurance` is the library interface of ways to be sure of a bound.

```
interface Assurance {
    type Token: Fungible;                    // what handling a failure needs
    logic fn exempt() -> Prop;               // whether a false bound is handled at run time
    fn fail() -> ! needs(&Token, @(exempt()));
}
```

`Proved` implements it with `Token = ()` and `exempt()` false, so its
`fail` cannot be reached. `Asserted` implements it with `Token = Abort`
and `exempt()` true; its `fail` calls `abort`, and the lemma
`Asserted::exempted` proves `Asserted::exempt()`. Each operation of
[ops.no-test](#stopping-arithmetic-and-conversion) has a method on its
type with an assurance as a type parameter, which needs `&A::Token` and a
proof of `A::exempt() || p`, where `p` is the bound, and calls `fail`
where `p` is false:

```
fn add<A: Assurance>(self, b: u32) -> (r: u32)
    needs(&A::Token, @(A::exempt() || self + b < pow2(32)))
    gives(@(r === self + b))
```

`A` is an explicit parameter
([fn.contract.determined](#contracts)), so a call writes it:
`a.add<Asserted>(b)`. `a + b` is `a.add<Proved>(b)`, and each operator
likewise. The language knows the operators' methods and nothing else of
the interface.

## Allocation, global state and imports

r[mem.alloc.heap]
`Allocator` has an associated permission, `type Needs: Fungible`, which
its `alloc` borrows. `System` is the system allocator. It has no size and
anyone may make one; its `Needs` is `Heap`, and memory is obtained from
the system allocator in no other way. `free` needs the block's token and
no `Needs`. Every container that allocates takes its allocator at each
call that may allocate or free ([mem.containers](09-memory.md)), and a
call that may allocate needs the allocator's `Needs`. No container is
bound to an allocator by its type alone, and none implements `Drop`: it is
ended by a call that takes the allocator.

r[static.mut.globals]
`acquire` of a `static mut` needs `&Globals`. `release` needs no root.
What `acquire` gives is an ordinary memory permission, and storage reached
through it is read and written by whoever holds that permission.

r[trust.import.roots]
A trusted declaration asserts, besides its frame
([trust.import.all-trusted](11-trust-and-c.md)), that the function
performs no operation of a root ([perm.root](#root-permissions)) unless
its `needs` block borrows that root. A function that performs two needs
both. Returning a block that the function was given needs none.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `fn.contract.only` | Adds that every entry's type is `Fungible` (`fn.contract.fungible`) and determined (`fn.contract.determined`). "An index that the caller should not have to write is an inferred generic parameter" holds only of an index that an ordinary parameter's type determines; any other is written by the caller, as a generic argument or as an ordinary logical parameter, unless it has a default |
| `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `elab.perm-search`, and the row of `elab.table` for a call with a `needs` block | "Exactly one must match" is replaced by `fn.contract.find` and `fn.contract.find.choice`. Types are still compared syntactically after evaluation, and the search still does no arithmetic. A permission passed with `#` fixes an explicit parameter that its type shows; a permission found in scope never does |
| `perm.state.choose` | Withdrawn. A permission of which two values may differ in state is not `Fungible` and is an ordinary parameter, so its example becomes `fn spend(pool: &Pool, k: u32, b: &mut Budget(pool.id)) needs(@(b.left >= k))`. For a `Fungible` permission with state, the propositions a contract states about an entry are checked against the permission taken, and no other is tried |
| `mem.trusted`, `mem.alloc.sys` | `cell_ref`, `range_at`, `range_at_mut`, `range_slice`, `range_slice_mut` and `free` leave `f`, `lo`, `hi` and `n` to the permission found. Those are explicit parameters, so a call fixes them, with a generic argument or by passing the permission with `#`, and none is taken from a permission in scope. With the recommended answer to F7 the declarations change so that an ordinary argument does the writing: the index, as `cell_ref(p, f)`, or the permission, whose type then determines its indices |
| `ops.using`, `life.lend` | `Scope::exit` has a key that `&self` does not determine, so the key is explicit. It is recommended to take it as an ordinary parameter: `fn exit(&self, k: Key) needs(Token<k>)`. `using` passes the key |
| `gen.interface.perm`, `gen.std.iter`, `fn.closure.move.needs`, and `Scope` | The associated permission types `Needs` and `Token<k>` are declared `: Fungible` |
| `mem.tokens`, `mem.alloc.block`, `life.types` | The standard library implements `Fungible` for the five memory permissions, for `Block` and for `Alive` |
| `overview.rule.signatures` | Holds as stated, with `debug` ([text.debug](15-text.md)) named as its one exception |
| `overview.aborts` | A program stops abnormally in one way, `abort`. A failed `assert`, an `Asserted` operation that fails and an allocation failure that the caller turns into an abort are library functions that call it |
| `perm.token`, `perm.define`, `mod.std.builtin` | `Token` and the four roots are the primitive permission types; every other permission is defined from `Token`. The specification declares the roots |
| `types.logical` | Says that `()` is the one type that is both a logical type and a runtime type. It has one value and no size, so no rule tells the two apart |
| `ops.split` | The checked column is withdrawn and its operations join the proved column ([ops.no-test](#stopping-arithmetic-and-conversion)) |
| `ops.abort`, `ops.assert` | Need `&Abort` ([ops.abort.authority](#stopping-arithmetic-and-conversion)) |
| `ops.checked.elide`, `compile.overflow` | Withdrawn: there is no built-in test to omit or to promise |
| `ops.int.convert` | Restated by [ops.as.value](#stopping-arithmetic-and-conversion). `T::narrow<A>(x)` joins `truncate` and `try_from` as the conversion that takes an assurance |
| `core.check.prim`, and the core's `abort` | The checked primitives that may abort leave the core. `abort` takes a permission operand |
| `core.check.foreign`, and the entry obligations of the launcher | Root permissions by value are admitted in the `needs` block of an entry, and nothing else is ([fn.entry.roots](#root-permissions)) |
| `mem.containers.sys` | Withdrawn. There is one family of containers, each taking its allocator: `Vec<a, T>` is the container written `VecIn<a, T>`, and no `Vec<T>` is bound to `System` |
| `mem.alloc.failure` | "A type bound to the system allocator may abort instead" goes. A function that takes an allocator returns a `Result`, and a caller that would rather stop says so with `or_abort`, which needs `&Abort` |
| `mem.alloc.sys` | The trusted declaration of the allocating function needs `&Heap` |
| `mem.alloc.interface` | `Allocator` gains `type Needs: Fungible`, borrowed by `alloc` ([mem.alloc.heap](#allocation-global-state-and-imports)) |
| `static.mut.acquire` | Needs `&Globals` ([static.mut.globals](#allocation-global-state-and-imports)) |
| `trust.import.all-trusted` | Gains the clause of [trust.import.roots](#allocation-global-state-and-imports) |
| `trust.base` | Gains the grant of [fn.entry.roots](#root-permissions) |
