# 8. Permissions

## Permissions are values

r[perm.value]
A permission is a logical value of a permission type. It is moved, passed,
returned and stored like data, and erased at run time. It is never `Copy`:
it is move-only, or linear if declared `!Discard`. Formally a permission is a proof
of a resource proposition that may be used at most once.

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

## Resources

r[perm.resource]
A resource is a type that says how permissions over one kind of thing
combine.

```
trait Resource: Logical {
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

r[perm.resource.empty]
Every implementation of `Resource` proves `valid(empty())`.

Here `empty` is the identity for combining resource contributions: it
describes no ownership. It does not describe an object whose storage is
uninitialized. A resource value may be prepared before a token is created;
Create requires the validity of the value the token receives.

r[perm.loc]
`Loc<R>` is an opaque logical type: a location that holds a resource of type
`R`. A location's resource type is fixed.

r[perm.token]
`Token<R>(loc: Loc<R>, v: R)` is the one primitive permission type. Holding
it means: of the resource at `loc`, I hold the piece `v`.

r[perm.invariant]
The system maintains one invariant: for every location, the join of the
values of all tokens that exist for it is valid. With no tokens the join
is `empty()`, whose validity is a law of `Resource` (`perm.resource.empty`).

## The token rules

r[perm.rules]
These resource steps, with Validate-two below, ([logic.fn.kinds](05-logic.md)) are the whole
trusted interface to tokens. Each preserves `perm.invariant`. None is a
term: Create in particular yields a different location every time it is
called.

| Rule | Takes | Gives | Condition |
|---|---|---|---|
| Create | nothing | a fresh `loc` and `Token<R>(loc, v)` | `valid(v)` |
| Split | `Token<R>(loc, join(a, b))` | `Token<R>(loc, a)` and `Token<R>(loc, b)` | none |
| Join | `Token<R>(loc, a)` and `Token<R>(loc, b)` | `Token<R>(loc, join(a, b))` | none |
| Validate | `&Token<R>(loc, a)` | `@(valid(a))` | none |
| Update | `Token<R>(loc, a)` | `Token<R>(loc, b)` | `forall \|f: R\| valid(join(a, f)) ==> valid(join(b, f))` |

r[perm.rules.validate-two]
From Join and Validate: holding `Token<R>(loc, a)` and `Token<R>(loc, b)`
by value proves `valid(join(a, b))`. This is how two holders learn that
their pieces agree, or that a situation is impossible.

r[perm.rules.validate-two.borrowed]
A sixth trusted step does the same for two borrowed tokens.

| Rule | Takes | Gives | Condition |
|---|---|---|---|
| Validate-two | `&Token<R>(loc, a)` and `&Token<R>(loc, b)` | `@(valid(join(a, b)))` | `a !== b` |

Two `&` arguments may be the same token, and one token says nothing about
its join with itself. A token has one value, so `a !== b` shows the two are
different tokens, and different tokens are parts of the whole that
`perm.invariant` keeps valid. Two tokens with equal values are validated
together by value.

## Defining permissions

r[perm.define]
Every other permission is defined from `Token` in a library: by choosing a
resource, and usually by wrapping a token in a logical struct.

r[perm.state]
A permission that describes something changeable keeps the changeable part
as *state*, not as a type index. It is defined as a logical struct with a
logical field for the state and a token whose type depends on that field.
The struct's type has only the stable indices.

```
#[derive(Logical)]
struct PointsTo<T: ?Discard>(id: CellId, a: Addr, frac: Frac) {
    value: Snap<T>,
    tok: Token<Heap>(cell_loc(id), cell(a, frac, value)),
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
`final(tok).value` and leaves the type alone.

r[perm.state.choose]
Two permissions of one type may differ in state. A function says which it
needs by naming the entry and stating propositions about its state. At a
call, the permission is first found by type, and exactly one must match;
then the propositions are checked against that one. The checker does not
try another candidate if they fail.

```
#[derive(Logical)]
struct Budget(pool: PoolId) {
    left: Nat,
    tok: Token<Credits>(pool.loc, share(left)),
}

fn spend(pool: &Pool, k: u32)
    needs(b: &mut Budget(pool.id), @(b.left >= k))
    gives(@(final(b).left === b.left - k))

spend(&pool, 5);                  // one Budget in scope: found, then b.left >= 5 is checked
spend(&pool, 5) # (&mut b2);      // two in scope: the caller chooses
```

r[perm.tuple]
Permission types form tuples. `&(A, B)` is satisfied by `&A` and `&B`, and
a borrowed `&(A, B)` may be used as `&A` and as `&B`. `()` is the empty
tuple and is always satisfied. One shared permission may satisfy several
positions of a tuple. A nonempty tuple of permissions is needed shared only. The empty tuple
may also be needed as `&mut ()`: it is discharged without finding, borrowing
or creating a permission, and two such empty requirements never overlap.
This exception does not split `&mut (A, B)` into component borrows and does
not create a general mutable-tuple permission rule.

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
