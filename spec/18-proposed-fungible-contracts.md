# 18. Contracts, fungibility and capabilities (RFC 0003)

**Every rule in this chapter is accepted by
[RFC 0003](../design/rfcs/0003-fungible-contracts.md) and none is
implemented yet.** When the build lands, `perm.fungible`,
`perm.fungible.builtin` and `perm.root` move to chapter 8, the
`fn.contract.` rules and `fn.entry.roots` move to chapter 4,
`ops.abort.authority`, `ops.no-test`, `ops.as.value` and `ops.assurance`
move to chapter 6, `mem.alloc.heap` moves to chapter 9, `static.mut.globals`
to chapter 3 and `trust.import.roots` and `trust.import.roots.give` to
chapter 11, and the existing rules listed at the end of this chapter are
revised as it says.

## The interface

r[perm.fungible]
`Fungible` is the interface of logical types of which any two values that
exist at the same time have the same snapshot. Its one member is a law, so
an implementation is a proof of it.

```
trait Fungible: Logical {
    logic fn same(a: &Self, b: &Self) -> @(snap!(a) === snap!(b));
}
```

The two arguments of `same` may be one value, as any two `&` arguments may
be ([perm.rules.validate-two.borrowed](08-permissions.md)). The receiver
kind determines how the call is checked
([logic.fn.kinds](05-logic.md)).

r[perm.fungible.same.kind]
A `same` call is pure when the receiver kind is known to be pure. An
abstract `T: Fungible` call is a permission step unless its signature
establishes that `T` is pure. A permission step requires the ordinary
permission context. The checker validates its proof result as for any
other permission step.

A permission type has the property for one of three reasons. Its type says
everything, so its snapshot is the unit value and there is nothing to
compare. Or two values of it cannot exist together, and `same` is proved
from the contradiction. Or two may exist together and the share rules show
that they agree, as two fractions of one cell agree on the value stored
([mem.frac](09-memory.md)).

r[perm.fungible.builtin]
Every proof type `@P`, `Share<C>(asset, stake)`, every root permission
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
The type of every entry of a `needs` or `gives` block follows from the call's
generic arguments. The permissions and proofs in scope never fix one of these,
however few would fit. A generic argument, logical or type, is what the call
writes, or what an entry passed with `#` shows, if it occurs in that entry's type
outside any associated type and any operator. Where a call does both, or passes
two such entries, that they agree is an obligation at the call, discharged as a
hole, as for the indices of a passed permission (`perm.index-eq`). Where it does
neither, the argument is inferred, by the same steps and with the same defaults
as for a function without a contract: the types of the ordinary arguments, the
type the result must have, a later use of the result and the bounds can each fix
it. A name that the call gives to an outgoing entry is used like a result here.
What is inferred may mention only names in scope at the call. A call that leaves a
parameter of an entry's type without an argument is rejected.

r[fn.contract.determined.gives]
A `gives` entry may refer to the values supplied by the function's named
results, including its logical results, and to named `needs` entries.
A generic argument already appears in the instantiated signature before
the call. If its only ordinary occurrence is in the result type, it is fixed
as any other (`fn.contract.determined`). In either block an entry may mention an entry
written before it.

r[fn.contract.find]
A permission entry that is not passed explicitly is found among the
permissions in scope by exactly its type, which the call's generic
arguments give (`fn.contract.determined`). They are the permissions
in scope at the call, also where a later use of the result fixes an
argument. A call or a return with no permission of that type in
scope is rejected. Otherwise one is taken, however many there are.
An entry that ends in `coerces`, `takes` or `returns` of two types is
proved by comparing them (`coerce.match`).

```
fn make<k: Lifetime>() -> Ref<k, u32> needs(&Alive<k>) { .. }

fn caller<k: Lifetime>() -> Ref<k, u32> needs(&Alive<k>) { make() }    // accept: the result says k
fn dropped<k: Lifetime>() needs(&Alive<k>) { make(); }                 // reject: only the scope has a k

let r = make();
using<k> xs.lend() as x { touch<k>(r); }                               // reject: k is not in scope at `make()`
```

r[fn.contract.find.choice]
Among eligible permissions in scope of the exact type, the one taken is
the unnamed one that came into scope last, or, where every eligible
permission has a name, the named one that came into scope last. Eligibility
includes availability and the requested mode under the ordinary call rules.
At a call, the places used by explicitly written arguments are reserved
before choosing omitted permissions in declaration order. Earlier selections
affect the eligibility of later places. The checker rejects an unmet
requirement without retrying earlier choices.

r[fn.contract.explicit.named]
A positional `#` list supplies every contract entry in declaration order.
A named `#` list may supply a subset of the named entries, each at most
once. The other entries follow ordinary proof discharge or permission
lookup after the call fixes their types. A caller may bind all outgoing
entries positionally or a subset by name. Unbound outgoing entries enter
scope under the ordinary rules for unnamed proofs and permissions.
Named labels come from the selected public declaration, including at a
concrete call of a trait member. An implementation's binder names do not
change them.

r[fn.contract.unit]
An entry whose type is `()` remains in the contract and occupies its
position in a full positional `#` list. An explicit argument supplies a
value or borrows a place according to the entry's mode. For an omitted
argument the call supplies `()` by value, or borrows a fresh initialized
unit temporary in the requested mode. The temporary lasts through the
call. Each omitted borrow has its own place. This rule applies to
syntax-generated calls too. The argument is checked before erasure.

r[perm.tuple.mut]
A mutable tuple requirement borrows one whole place of exactly the tuple
type under the ordinary mutable-borrow rules. Its components satisfy the
requirements of the contract channel, including `Fungible`. Independent
permissions in scope cannot be assembled to discharge that borrow, and a
call does not expand the borrow into multiple contract arguments. A checked
body may borrow disjoint fields of the actual tuple under the usual place
rules.

## Root permissions

r[perm.root]
`Abort`, `Heap` and `Globals` are permission types declared by the
specification, beside `Share`. They take no parameters and have no fields.
No share rule yields one, no literal builds one, and no function returns
one that it was not given. In every other way a root permission is an
ordinary permission: it is never `Copy`, it is `Discard`, it is borrowed by
`&`, and it may be a field ([perm.fields](08-permissions.md)).

| Root | Holding it authorizes |
|---|---|
| `Abort` | Ending the process in any way other than returning from the entry: `abort`, a C `exit` or `_exit`, or raising a signal that ends it |
| `Heap` | Obtaining a block from the system allocator |
| `Globals` | Acquiring a `static mut` |

What an operation does inside the host is part of the operation and needs
no second root. Returning a block needs the block's share
([mem.alloc.block](09-memory.md)) and no root.

r[fn.entry.roots]
An entry for the grant is the function selected as an executable's `main`,
or a test entry generated by the harness ([test.permissions](19-configuration-and-tests.md)).
Its `needs` block may hold root permissions, by
value, each at most once, and nothing else. When an entry is entered from
outside checked code, one permission of each type it lists exists at the
start of its body. A root permission comes to exist in no other way. A
call of the same function from Proverb code is an ordinary call, and
discharges its `needs` block as any call does. Defined `extern fn` signatures
and callbacks continue to follow [trust.abi.definition](11-trust-and-c.md).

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
trait Assurance {
    type Share: ?Discard + Fungible;         // what handling a failure needs
    logic fn exempt() -> Prop;               // whether a false bound is handled at run time
    fn fail() -> ! needs(&Share, @(exempt()));
}
```

`Proved` implements it with `Share = ()` and `exempt()` false, so its
`fail` cannot be reached. `Asserted` implements it with `Share = Abort`
and `exempt()` true; its `fail` calls `abort`, and the lemma
`Asserted::exempted` proves `Asserted::exempt()`. Each operation of
[ops.no-test](#stopping-arithmetic-and-conversion) has a method on its
type with an assurance as a type parameter, which needs `&A::Share` and a
proof of `A::exempt() || p`, where `p` is the bound, and calls `fail`
where `p` is false:

```
fn add<A: Assurance>(self, b: u32) -> (r: u32)
    needs(&A::Share, @(A::exempt() || self + b < pow2(32)))
    gives(@(r === self + b))
```

`A` is an explicit parameter
([fn.contract.determined](#contracts)), so a call writes it:
`a.add<Asserted>(b)`. `a + b` means what `a.add<Proved>(b)` means, and each
operator likewise, but it lowers to a primitive of the core with the bound
as a proof operand: no dictionary is passed and no branch is compiled, in
any build. The language knows the operators' methods and nothing else of
the interface.

## Allocation, global state and imports

r[mem.alloc.heap]
`Allocator` has an associated permission, `type Needs: ?Discard + Fungible`, which
its `alloc` borrows. `System` is the system allocator. It has no size and
anyone may make one; its `Needs` is `Heap`, and memory is obtained from
the system allocator in no other way. `free` needs the block's share and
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

r[trust.import.roots.give]
A trusted declaration may not give a root permission, or a value of a type
that holds one, in its result or its `gives` block, unless its `needs`
block takes that root by value. This is checked on the declaration, so no
trusted contract can bring a root into existence
([fn.entry.roots](#root-permissions)).

## Existing rules this chapter would revise

These revisions are accepted and take effect with the build. Until then the
rules named keep their present text in their chapters.

| Rule | Revision |
|---|---|
| `fn.contract.only` | Admits unit alongside proofs and permissions. Every entry's type is `Fungible` (`fn.contract.fungible`) and determined (`fn.contract.determined`) |
| `fn.contract.discharge`, `fn.contract.return`, `perm.find`, `elab.perm-search`, and the row of `elab.table` for a call with a `needs` block | "Exactly one must match" is replaced by `fn.contract.find` and `fn.contract.find.choice`. Types are still compared syntactically after evaluation, and the search still does no arithmetic. A permission passed with `#` fixes an explicit parameter that its type shows; a permission found in scope never does |
| `fn.contract.explicit` | Allow sparse named input and output lists as specified by `fn.contract.explicit.named` |
| `perm.tuple` | Keep `()` as a checked argument and require a whole tuple place for an exclusive borrow, as specified by `fn.contract.unit` and `perm.tuple.mut`. Existing nonempty shared tuple decomposition continues to apply |
| `perm.state.choose` | Withdrawn. A permission of which two values may differ in state is not `Fungible` and is an ordinary parameter, so its example becomes `fn spend(pool: &Pool, k: u32, b: &mut Budget(pool.id)) needs(@(b.left >= k))`. For a `Fungible` permission with state, the propositions a contract states about an entry are checked against the permission taken, and no other is tried |
| `mem.trusted`, `mem.alloc.sys` | `cell_ref`, `range_at`, `range_at_mut`, `range_slice`, `range_slice_mut` and `free` leave `f`, `lo`, `hi` and `n` to the permission found. Their declarations stand. Those parameters are explicit, so a call fixes them, with a generic argument or by passing the permission with `#`, and none is taken from a permission in scope |
| `ops.using`, `life.lend` | `Scope::exit` has a key that `&self` does not determine, so the key is explicit. Its declaration stands, and `using` fixes the key when it calls `exit` |
| `gen.trait.perm`, `gen.std.iter`, `fn.closure.move.needs`, and `Scope` | The associated permission types `Needs` and `Held<k>` are declared `: Fungible` |
| `mem.deeds`, `mem.alloc.block`, `life.types` | The standard library implements `Fungible` for the five memory permissions, for `Block` and for `Alive` |
| `overview.rule.signatures` | Holds as stated, with `debug` ([text.debug](15-text.md)) named as its one exception |
| `overview.aborts` | A program stops abnormally in one way, `abort`. A failed `assert`, an `Asserted` operation that fails and an allocation failure that the caller turns into an abort are library functions that call it |
| `perm.deed`, `perm.define`, `mod.std.builtin` | `Share` and the three roots are the primitive permission types; every other permission is defined from `Share`. The specification declares the roots |
| `types.logical` | Says that `()` is the one type that is both a logical type and a runtime type. It has one value and no size, so no rule tells the two apart |
| `ops.split` | The checked column is withdrawn and its operations join the proved column ([ops.no-test](#stopping-arithmetic-and-conversion)) |
| `ops.abort`, `ops.assert` | Need `&Abort` ([ops.abort.authority](#stopping-arithmetic-and-conversion)). The source form `abort!()` is a call of `abort`, so its `&Abort` is found as any `needs` entry is. "There are no checked variants of proved operations" goes: each proved operation has a method taking an assurance ([ops.assurance](#stopping-arithmetic-and-conversion)), and `assert` before the operation remains one way to check |
| `test.permissions` | Its "ordinary executable-entry policy" is [fn.entry.roots](#root-permissions): a generated test entry is a grant point as `main` is |
| `test.termination` | `report` has `needs(&Abort)` and no other `needs`; the harness passes it the `Abort` it granted the test |
| `builtin.assert` | The fatal diagnostic written before the abort is part of the `abort` operation ([perm.root](#root-permissions)), so it needs no root beyond `&Abort` |
| `ops.int.div` | "Retains its overflow rule in `ops.split`" now refers to the proved column, since the checked column is withdrawn: signed `MIN / -1` is an obligation at the use ([ops.no-test](#stopping-arithmetic-and-conversion)) |
| `ops.checked.elide`, `compile.overflow` | Withdrawn: there is no built-in test to omit or to promise |
| `ops.int.convert` | Restated by [ops.as.value](#stopping-arithmetic-and-conversion). `T::narrow<A>(x)` joins `truncate` and `try_from` as the conversion that takes an assurance |
| `core.check.prim`, and the core's `abort` | The checked primitives that may abort leave the core. `abort` takes a permission operand |
| `mem.containers` | `VecIn<a, T>` is spelled `Vec<a, T>` throughout, with its declarations unchanged |
| `mem.containers.sys` | Withdrawn. There is one family of containers, each taking its allocator: `Vec<a, T>` is the container written `VecIn<a, T>`, and no `Vec<T>` is bound to `System` |
| `mem.alloc.failure` | "A type bound to the system allocator may abort instead" goes. A function that takes an allocator returns a `Result`, and a caller that would rather stop says so with `or_abort`, which needs `&Abort` |
| `mem.alloc.sys` | The trusted declaration of the allocating function needs `&Heap` |
| `mem.alloc.trait` | `Allocator` gains `type Needs: ?Discard + Fungible`, borrowed by `alloc` ([mem.alloc.heap](#allocation-global-state-and-imports)) |
| `static.mut.acquire` | Needs `&Globals` ([static.mut.globals](#allocation-global-state-and-imports)) |
| `trust.import.all-trusted` | Gains the clause of [trust.import.roots](#allocation-global-state-and-imports) |
| `trust.base` | Gains the grant of [fn.entry.roots](#root-permissions) |
