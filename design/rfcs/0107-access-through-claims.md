# RFC 0107: Access to memory through a claim

- **Status:** proposed
- **Issue:** issues/access-through-claims.md
- **Supersedes:** none

## Summary

RFC 0082 lets a permission lend memory by implementing `Place` or
`PlaceMut`. Those traits need two walks over a type that the compiler must
compute and be trusted for: `stakes<C>`, the join of the Shares a value
owns, and `frame<C>`, the value without them. This RFC replaces them. A
permission holds a `Claim`, which pairs a Corp's stake with a state the
library chooses, and two ordinary generic functions of `foundation::corp`
lend memory through one: `borrow` and `borrow_mut`.

It removes `place.trait` and `ptr.via`, adds `corp.claim`, `ptr.borrow` and
`ptr.offset`, and changes how `heap.grant` states access. Users of a heap
cell write `g.get(p)` and `g.get_mut(p)` where RFC 0082 wrote `p.via(&g)`
and `p.via_mut(&mut g)`.

The owner chose this design on 2026-12-23. The rest of RFC 0082 stands. How
a block reaches a Corp is [RFC 0090](0090-allocators-feed-the-heap.md)'s
subject (`corp.adopt`), and a Corp's claim to a stake is `corp.trait`'s.

A build exists on a branch. There, `Grant`, `Grants`, `Box` and `Vec` use
this design, all of std passes the core checker, and the facts about
`borrow` and `borrow_mut` below are proved in the Lean model. The examples
this RFC adds were run against that build, and each gives its expected
outcome, except the two renamed from RFC 0082 (`grant-read-write` and
`grant-write-half`), which call functions that do not exist yet. Nothing on
the main branch implements the design.

## Motivation

A user's container keeps a count beside a heap cell:

```proverb
pub struct Counted<T: ?Discard, a: Loc> {
    pub writes: u32,
    pub cell: Claim<Heap, Loc, Value<T>, a>,
}
```

Under RFC 0082, lending the cell from a `Counted` needs `PlaceMut` for the
whole struct. The proof `set_frame` then says that a write leaves `writes`
alone, and it is stated with `frame<Heap>(self)`, a value the compiler
builds by replacing every Share, logical field and proof field of the
struct with a placeholder. `load_ok` is stated with `stakes<Heap>(self)`,
which the compiler builds by a second walk. Both walks are defined for
every type, by cases on structs, enums, `Phantom` fields and snapshots,
and a mistake in either is unsound: a stake counted twice is a second
writer.

The first build showed the cost. Core did not compute the walks in general.
It recognized the implementations in std by their paths and by the shape of
their bodies, and supplied the facts for those. A user's own container got
none, and a rename in std would have broken it.

The language already knows that lending one field leaves the others alone.
A loan of `self.cell` cannot change `self.writes`, by the borrow checker's
rules. So the frame needs no proof, if what is lent is the claim itself and
not the struct around it. And no walk is needed to find a value's stake, if
the claim's type and state say what it is.

## Design

### A claim to a state

The library that declares a permission says what the permission knows, as
a type whose snapshots are its possible states. A state is a snapshot, so
it can be copied and can outlive the permission, and then proves nothing
about memory. For one cell that holds a value:

```proverb
#[derive(Phantom)]
pub struct Value<T: ?Discard> { pub now: Snap<T> }

impl<T: ?Discard> State<HeapStake, Loc> for Value<T> {
    logic fn holds(self: Snap<Self>, a: Loc) -> Prop { a === a }
    logic fn stake(self: Snap<Self>, a: Loc) -> HeapStake { cell_of<T>(a, filled<T>(self.now)) }
}
```

`State<S, I>` has two members, both logical and with no obligations of
their own:

```proverb
pub trait State<S: Charter, I: Logical + Copy> {
    logic fn holds(self: Snap<Self>, i: I) -> Prop;
    logic fn stake(self: Snap<Self>, i: I) -> S;
}
```

`I` is what cannot change while the permission is lent: here the cell's
location, and for a run of cells its location and length. `holds` is an
invariant between the state and the index, such as "the list of slots has
the run's length". `stake` is what the state stands for in the books.

A `Claim` is the exclusive right to that stake:

```proverb
pub struct Claim<K, I, G, i: I> { pub state: Snap<G>, /* sealed */ }
```

The Corp's own claim to a stake `x`, which `corp.trait` calls a Share at
the Corp's asset, is the type `Holding<S, K, x>`. A Claim is made from one.
Both have no bytes, may be moved, and cannot be built outside
`foundation::corp`. Both are linear: they can be neither copied nor
dropped. Dropping one would lose what its cells hold, and with it the
obligation to destroy or return it. The state is public to read. Outside `foundation::corp` it cannot
be changed, in any of the ways a field can: a struct literal, an
assignment, an exclusive loan of the field, or a swap of two fields. A
changed state is a changed stake, and only a proof against the books may
change one.

The declaration says this with an ordinary private field whose type names
`state`, so an assignment or loan of `state` alone would leave that field
at the wrong type. No rule is special to `Claim`.

Three erased functions convert:

| Function | Needs | Gives |
|---|---|---|
| `claim(h, x)` | `h` claims the stake `G::stake(x, i)`; `G::holds(x, i)` | a Claim with state `x` |
| `holding(c)` | the caller names the stake, equal to `G::stake(c.state, i)` | the Corp's claim to it |
| `valid(&c)` | nothing | `G::holds(c.state, i)` |

Splitting, joining and exchanging stakes stay as `corp.trait` has them, on
the Corp's claim: a library turns its Claim into one, works on the stake,
and makes a Claim of the result.

### Lending

```proverb
pub fn borrow<T, .., i: I>(p: Ptr<T>, c: &Claim<K, I, G, i>, v: Snap<T>) -> (e: &T)
    needs(@(may_read<..>(c.state, i, p.loc(), v)))
    gives(@(snap!(e) === v));

pub fn borrow_mut<T, .., i: I>(p: Ptr<T>, c: &mut Claim<K, I, G, i>, old: Snap<T>,
    next: Snap<T> -> Snap<G>, after: Snap<G> -> Snap<T> -> Prop) -> (e: &mut T)
    needs(
        @(may_write<..>(c.state, i, p.loc(), old, next)),
        @(forall |v: Snap<T>| after(next(v), v)),
    )
    gives(@(snap!(e) === old), @(after(final!(c).state, snap!(final!(e)))));
```

`may_read(x, i, a, v)` is `reads<K, T>(G::stake(x, i), a, v)`, and
`may_write(x, i, a, old, next)` says that for every value `v`,

- `reads<K, T>(G::stake(x, i), a, old)`,
- `G::holds(next(v), i)`, and
- `writes<K, T>(G::stake(x, i), a, v, G::stake(next(v), i))`.

`reads` and `writes` are `corp.trait`'s, stated against the Corp's books.

`next` is the state after a write, as a function of the value written. It
has to be given before the loan, because the value is not known until the
loan ends. Then the claim's state is `next(v)` for the value `v` left in
the place.

`after` is the fact the caller wants of the two at the end, such as
`|s, v| s.now === v`. It is proved for every `v` before the loan, and the
caller gets it for the real one. It exists because a function that returns
the lent place cannot prove anything about its own `final!(self)` in its
body: the value does not exist yet. A caller with nothing to say passes
`|s, v| true` and still gives its proof.

The wrapper from the motivation lends its cell as follows:

```proverb
pub fn get_mut(&mut self, p: Ptr<T>, old: Snap<T>) -> (e: &mut T)
    needs(@(p.loc() === a), at: @(self.cell.state.now === old))
    gives(
        @(snap!(e) === old),
        @(final!(self).cell.state.now === snap!(final!(e))),
        @(final!(self).writes === self.writes),      // no proof: `writes` is another field
    )
```

The full program, with its lemmas, is
`litmus/machine/claim-own-wrapper.accept.prvb`.

`*p` on a `Ptr` stays an error, as RFC 0082 decided: a pointer alone says
nothing about who owns what it leads to.

### Pointers to elements

`v[i]` needs a pointer to the `i`-th cell of a run. C allows pointer
arithmetic only inside one block, so `offset(p, &c, n)` needs a proof that
the books place the cell's bytes inside a live block. It lends the claim
only to read what its stake says, and touches no memory.

### The Heap's cells

`Grant<T, a, f>` holds a Claim whose index is `(a, f)` and whose state has
the slot. std proves once that a filled slot may be read, and written at
fraction 1. A user's own container can start from a Grant: `into_holding`
turns a whole Grant into its Holding, and the lemmas `cell_reads` and
`cell_writes` prove `may_read` and `may_write` for it. Other users see only:

```proverb
let g = init(p, g, Point { x: 1, y: 2 });
g.get_mut(p).x = 5;
let s = g.get(p).x + g.get(p).y;       // 7
```

`g.get(p)` needs `p.loc() === a` and an `Init` slot. `g.get_mut` is a
method of a Grant at fraction 1 only.

### Why it is sound

In the Lean model, a Claim owns exactly the stake `G::stake(c.state, i)`,
and the global invariant says that each Corp's books accept its memory with
the join of all stakes owned.

- **`borrow`**: from the invariant and `may_read`, the memory at the
  location holds `v`. The shared loan keeps the claim, and with it the
  stake, unchanged while the reference lives.
- **`borrow_mut`**: from the invariant and `may_write`, the memory holds
  `old`; storing any `v` does not fault; and the invariant holds again when
  the claim owns `G::stake(next(v), i)`. No other claim changes. While the
  loan lasts the claim cannot be used, since it is lent exclusively.
- **Making one**: `claim` neither adds nor removes a stake.

- **`holding` and `valid`**: `holding` gives back the stake `claim` took.
  `valid` rests on `claim` and `borrow_mut`, which each ask for `holds` of
  the state they set, and on nothing else setting one.
- **`offset`**: its proof says that the books place the cell in a live
  block. The stake is owned, so the books hold it now.

The Lean model has theorems for the two borrows. The arguments for the
other four are the ones above, and have no theorem.

What is trusted is that the six functions do what their contracts say, for
every Corp and every permission. They are the only ones that work on a
Claim. A Holding has its own trusted operations, which this RFC leaves as
they are: it is split, joined and exchanged, and `init` and `take` move a
value into and out of the cell it covers.

## Rules

| Rule | Examples |
|---|---|
| `corp.claim` | `litmus/machine/claim-own-wrapper.accept.prvb`, `litmus/machine/claim-forge.reject.prvb`, `litmus/machine/claim-from-snapshot.reject.prvb`, `litmus/machine/claim-duplicate.reject.prvb`, `litmus/machine/claim-other-index.reject.prvb`, `litmus/machine/claim-assign-state.reject.prvb`, `litmus/machine/claim-swap-states.reject.prvb`, `litmus/machine/claim-dropped.reject.prvb`, `litmus/machine/claim-invariant.accept.prvb`, `litmus/machine/claim-without-invariant.reject.prvb`, `litmus/machine/claim-wrong-stake.reject.prvb`, `litmus/machine/claim-given-back-wrong.reject.prvb` |
| `ptr.borrow` | `litmus/machine/claim-own-wrapper.accept.prvb`, `litmus/machine/grant-read-write.accept.prvb`, `litmus/machine/borrow-without-proof.reject.prvb`, `litmus/machine/borrow-mut-without-proof.reject.prvb`, `litmus/machine/claim-stale-after-write.reject.prvb`, `litmus/machine/claim-write-other-field.reject.prvb`, `litmus/machine/grant-write-half.reject.prvb`, `litmus/machine/star-on-ptr.reject.prvb` |
| `ptr.offset` | `litmus/machine/offset-in-run.accept.prvb`, `litmus/machine/offset-past-run.reject.prvb` |
| `heap.grant` | `litmus/machine/heap-cycle.accept.prvb`, `litmus/machine/halves-read.accept.prvb`, `litmus/machine/nested-grant-halves.accept.prvb`, `litmus/machine/read-after-take.reject.prvb` |

`place.trait` and `ptr.via` are removed.

## Reworded rules

| Rule |
|---|
| `mach.assign` |

## Decided examples this changes

No outcome of a kept question changes. The programs change because the
operations they call no longer exist.

| Example | Change |
|---|---|
| `heap-cycle`, `halves-read`, `nested-grant-halves`, `read-after-take`, `assign-replace-then-drop` | `p.via(&g)` is written `g.get(p)`, and `p.via_mut(&mut g)` is written `g.get_mut(p)` |
| `star-on-ptr` | Cites `ptr.borrow` |
| `via-read-write` | Renamed `grant-read-write` |
| `via-mut-half` | Renamed `grant-write-half`. The error is P0200, since `get_mut` is a method of the whole Grant, not P0225 for a missing trait |
| `place-own-wrapper` | Replaced by `claim-own-wrapper`: a user's type reaches a cell |
| `place-without-proof` | Replaced by `borrow-without-proof` and `borrow-mut-without-proof` |
| `place-snapshot-stake` | Replaced by `claim-from-snapshot` and `claim-duplicate`: a permission cannot be had twice |
| `place-set-frame`, `place-direct-share-frame` | Replaced by `claim-write-other-field`: a write cannot be said to change a field beside the permission |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `foundation::corp` gains `State`, `Claim` and six functions. `Place`, `PlaceMut`, `stakes` and `frame` are gone. Code generic over any permission that can read a `T` uses an ordinary trait with a `get` method. |
| Contracts, logic and proofs | A permission's author writes `holds` and `stake` and proves `may_read` and `may_write` once. `borrow_mut` takes the state after a write as a function. |
| Ownership and permissions | A Claim can be neither copied nor dropped, as a Holding cannot. Lending a field leaves its siblings usable, by the existing rules. |
| Erasure and runtime behavior | Claims have no bytes. `borrow` and `borrow_mut` compile to the pointer, and `offset` to pointer arithmetic. |
| Modules, compilation and caching | Core recognizes no library declaration by its path or shape. Foundation marks `borrow`, `borrow_mut` and `offset`, which are not erased, as language items for code generation. |
| C interoperability | None. |
| Diagnostics | A missing proof is P0312. Assigning or lending `state` is P0313. |
| Trust model and Lean model | `trusted.claim-access` is added. The two borrows are proved in `lean/Proverb/Machine/Claim.lean` by the build. `claim`, `holding`, `valid` and `offset` are argued above and not proved. |

## Alternatives

**Keep RFC 0082's traits.** The compiler computes `stakes` and `frame` for
every type. A generic bound `P: Place<T, a>` comes for free, and a returned
`&mut T` could draw on several Shares held in one struct. Core trusts two
type walks, and indexing needs a second trusted trait, since `Place` is
about one cell. The owner decided against it.

**Declare each permission's access with its own trusted function.** There
would be no `State` and no `Claim`, but each Corp would add to the trusted
code, and a user's Corp could not be built without doing so.

**Make the state a type index, and not a field.** `Claim<K, G, x>` with no
field needs no seal. But then lending a claim exclusively could not change
its state, since a loan keeps its type, and `get_mut` would have to take
and return the claim by value.

**Leave out `after`, and give `final!(c).state === next(snap!(final!(e)))`.**
This is the simpler contract. A wrapper would then have to derive its own
`gives` from it, about values that do not exist when its body is checked.
The specification permits such proofs (`logic.final.pending`), and the
compiler does not support them yet. `after` works without them, and with
`after` set to `|s, v| s === next(v)` it is this contract.

### What is given up

A returned `&mut T` needs the whole right to write in one Claim. A struct
that keeps two halves of it must join them first:

```proverb
struct Both<T, a: Loc> { left: Grant<T, a, HALF>, right: Grant<T, a, HALF> }
// `get_mut(&mut self, ..)` cannot lend the cell; keep one whole Grant and lend that
```

RFC 0082 could add up both halves. The owner accepted this loss. A borrow
that takes two Claims can be added later without changing the rest.

## Prior art

Iris states the right to an access as an accessor: opening an invariant
gives a resource, and closing it returns a possibly updated one. `next` is
the update and the end of the loan is the closing step. RustHorn and
Creusot describe a `&mut` by its current and its final value, as Proverb
does with `final!`. Verus's `PointsTo` ties a pointer permission to a fixed
state, which its library chooses and not the user.

## Unresolved questions

No choice is left to the owner beyond accepting the text.
[The decision issue](../../issues/access-through-claims.md) records what
was chosen.

The build comes in this order: the Lean theorems, then the functions in
foundation, `Grant`, `Grants`, `Box` and `Vec`, then deleting the matching
in Core. It is verified by the Lean kernel tests, by comparing the Rust and
Lean checkers on the exported programs, and by the examples above. The
examples kept from RFC 0082 still call its paper functions `alloc` and
`free`, which RFC 0090 replaces, so they stay unrun until then.
