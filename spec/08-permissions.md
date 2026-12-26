# 8. Permissions

## Permissions are values

r[perm.value]
A permission is a logical value of a permission type. It is moved, passed,
returned and stored like data, and erased at run time. It is never `Copy`:
it is move-only, or linear if declared `!Discard`. Formally a permission is a proof
of a charter proposition that may be used at most once.

r[perm.fields]
A permission may be a field of any struct, enum or union, runtime or
logical. There are no built-in collections of permissions.

r[perm.find]
Where a call needs a permission that is not passed explicitly, the checker
looks for one of exactly that type among the permissions in scope
([fn.contract.discharge](04-functions.md)). The search does no arithmetic.

r[perm.index-eq]
Where a named permission is checked against a known type (a field
assignment, an explicit `#` argument, a return, a typed `let`) and the two
types differ only in indices, each differing pair becomes an equality that
must be discharged as a hole. A library function `cast` exists for
equalities the hole cannot find.

```
let grown = append(self.init, filled);    // Range<T>(buf.addr, 0, n + 1, 1)
self.len = n + 1;
self.init = grown;                        // n + 1 === self.len: discharged as a hole
```

## Charters

r[perm.charter]
A charter is a type that says how permissions over one kind of thing
combine.

```
trait Charter: Logical {
    logic fn join(a: Self, b: Self) -> Self;
    logic fn valid(a: Self) -> Prop;
    logic fn empty() -> Self;

    logic fn comm(a: Self, b: Self) -> @(join(a, b) === join(b, a));
    logic fn assoc(a: Self, b: Self, c: Self) -> @(join(join(a, b), c) === join(a, join(b, c)));
    logic fn unit(a: Self) -> @(join(a, empty()) === a);
    logic fn valid_part(a: Self, b: Self, v: @(valid(join(a, b)))) -> @(valid(a));
    logic fn valid_empty() -> @(valid(empty()));
}
```

r[perm.charter.empty]
Every implementation of `Charter` proves `valid(empty())`.

Here `empty` is the identity for combining stakes: it
describes no ownership. It does not describe an object whose storage is
uninitialized. A stake may be prepared before a share is created;
Create requires the validity of the stake the share receives.

r[perm.asset]
`Asset<C>` is an opaque logical type: an asset governed by the charter `C`.
An asset's charter is fixed.

r[perm.deed]
`Share<C>(asset: Asset<C>, stake: C)` is the one primitive permission type.
Holding it means: of `asset`, I hold the stake `stake`. A stake is a value
of the asset's charter.

r[perm.invariant]
The system maintains one invariant: for every asset, the join of the
stakes of all shares that exist for it is valid. With no shares the join
is `empty()`, whose validity is a law of `Charter` (`perm.charter.empty`).

## The share rules

r[perm.rules]
These permission steps, with One-or-two below, ([logic.fn.kinds](05-logic.md)) are the whole
trusted interface to shares. Each preserves `perm.invariant`. None is a
term: Create in particular yields a different asset every time it is
called.

| Rule | Takes | Gives | Condition |
|---|---|---|---|
| Create | nothing | a fresh `asset` and `Share<C>(asset, v)` | `valid(v)` |
| Split | `Share<C>(asset, join(a, b))` | `Share<C>(asset, a)` and `Share<C>(asset, b)` | none |
| Join | `Share<C>(asset, a)` and `Share<C>(asset, b)` | `Share<C>(asset, join(a, b))` | none |
| Validate | `&Share<C>(asset, a)` | `@(valid(a))` | none |
| Update | `Share<C>(asset, a)` | `Share<C>(asset, b)` | `forall \|f: R\| valid(join(a, f)) ==> valid(join(b, f))` |

r[perm.rules.validate-two]
From Join and Validate: holding `Share<C>(asset, a)` and `Share<C>(asset, b)`
by value proves `valid(join(a, b))`. This is how two holders learn that
their pieces agree, or that a situation is impossible.

r[perm.rules.validate-two.borrowed]
A sixth trusted step says what two borrowed shares show.

| Rule | Takes | Gives | Condition |
|---|---|---|---|
| One-or-two | `&Share<C>(asset, a)` and `&Share<C>(asset, b)` | `@(a === b \|\| valid(join(a, b)))` | none |

Two `&` arguments may be the same share, and one share says nothing about
its join with itself. A share has one stake, so if the two are one share, `a`
is `b`. If they are different shares, they are parts of the whole that
`perm.invariant` keeps valid. Validate-two for borrowed shares follows: with a
proof of `a !== b` it gives `@(valid(join(a, b)))`. Two shares with equal
stakes are validated together by value.

## Defining permissions

r[perm.record]
A *permission record* is declared `perm Name(indices) { fields }`. It is a
struct whose type takes the declared value indices in parentheses, and it
is always `Logical`: the class is not written. Its other classes are
written with `#[derive(..)]` as on a struct. A `struct` declares no indices
in parentheses; `struct Name(index: T) { .. }` is rejected.

```
perm Seat(row: Nat) { held: Nat }       // the type is written Seat(row)
struct Row { n: Nat }                   // a struct has no index list
```

r[perm.define]
Every other permission is defined from `Share` in a library: by choosing a
charter, and usually by wrapping a share in a permission record.

r[perm.state]
A permission that describes something changeable keeps the changeable part
as *state*, not as a type index. It is defined as a permission record with a
logical field for the state and a share whose type depends on that field.
The record's type has only the stable indices.

```
perm PointsTo<T: ?Discard>(id: CellId, a: Addr, frac: Frac) {
    value: Snap<T>,
    share: Share<Heap>(cell_asset(id), cell(a, frac, value)),
}
```

`id` is the erased logical cell identity of `mem.cell.identity`; the
short address notation in chapter 9 leaves this stable index implicit.
Two cells at equal byte addresses are not thereby interchangeable.

`value` describes what is stored and grants nothing. The permissions the
stored value holds are not in this struct; they are in the cell
([mem.cell.owns](09-memory.md)).

r[perm.state.why]
An index names what must stay fixed and must survive being moved through
generic code: an address, a lifetime, an arena. State is what an operation
may change through a `&mut` borrow of the permission. A write changes
`final!(share).value` and leaves the type alone.

r[perm.state.choose]
Two permissions of one type may differ in state. A function says which it
needs by naming the entry and stating propositions about its state. At a
call, the permission is first found by type, and exactly one must match;
then the propositions are checked against that one. The checker does not
try another candidate if they fail.

```
perm Budget(pool: PoolId) {
    left: Nat,
    share: Share<Credits>(pool.asset, share(left)),
}

fn spend(pool: &Pool, k: u32)
    needs(b: &mut Budget(pool.id), @(b.left >= k))
    gives(@(final!(b).left === b.left - k))

spend(&pool, 5);                  // one Budget in scope: found, then b.left >= 5 is checked
spend(&pool, 5) # (&mut b2);      // two in scope: the caller chooses
```

r[perm.tuple]
Permission types form tuples. `&(A, B)` is satisfied by `&A` and `&B`, and
a borrowed `&(A, B)` may be used as `&A` and as `&B`. `()` is the empty
tuple and is always satisfied. One shared permission may satisfy several
positions of a tuple. A tuple of permissions that a tuple scope's `enter`
gives is owned: each component is a permission of its own, which the
component's `exit` consumes ([ops.using.deed](06-operations.md),
[core.check.enter.tuple](13-core.md)). Any other tuple of permissions is
needed shared only.

r[perm.lookup.normalize]
When a call needs a permission whose type is an associated type of a known
implementation, that type is reduced to the implementation's definition
before the context is searched.

r[perm.linear]
A permission type may be declared `!Discard`. Such a permission must be
consumed and cannot be dropped.

## Three library patterns

*(informative)*

- **Exclusive with fractions.** Memory: a full fraction may write, any
  fraction may read, fractions split and rejoin (chapter 9).
- **Authoritative set or map.** One holder owns the whole collection; each
  entry's holder owns a fragment. Validate proves a held entry is in the
  collection. See `examples/arena.prvb`, and `Block` in chapter 9.
- **Alive and dead.** A lifetime's `Alive(k)` is consumed to produce a
  duplicable `@Dead(k)` (chapter 10).
