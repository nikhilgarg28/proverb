# RFC 0118: A Corp says who owns each stored value

- **Status:** proposed
- **Issue:** issues/a-corp-names-the-owner-of-each-value.md
- **Supersedes:** none

## Summary

A program can write a Corp of its own and lose a value in its memory: the
value is never dropped, ended or handed on, and the program returns normally.
The compiler accepts this today, also for a value that must be ended.

This RFC closes that. `trait Corp` gets one more member, `owns`, and three
laws about it, so a Corp says which claims own the value at a place. A store
of a value that may not be lost then has one more condition: no claim that is
still out beside the writer's owns a part of that place.

With both, a program that returns with nothing in its hands has left no such
value in memory. That is proved in the Lean model, for any number of Corps
whose memory holds each other's claims.

The Heap proves the laws. `Box`, `Vec`, arenas and every program that uses
them stay as they are. Only code that writes a Corp of its own, or is generic
over one, has more to prove.

The cost is a limit: a place whose claim is shared, such as the inside of a
lock, can't hold a value that may not be lost. So a `Mutex<Vec<u8>>` or a channel
of `Box`es needs a later RFC. No such type exists in std today.

## Motivation

The [issue](../../issues/a-corp-can-lose-a-linear-value.md) has the program.
It writes a Corp, `Sink`, and with it this function, for every type:

```proverb-loose
fn forget<V: ?Discard>(v: V) needs(&Globals, &Abort)
```

`forget` puts `v` into a block of `Sink`. The store trades the claim to the
block for a claim to nothing, and `Sink`'s books allow that, because they say
nothing about a block that nobody claims. Then no claim is left, and `v` lies
where nothing can reach it.

Decision C3
([soundness-of-permission-free-linear-types](../../issues/soundness-of-permission-free-linear-types.md))
promises that on normal exit each linear value has been consumed or handed on.
[RFC 0116](0116-books-account-for-every-claim.md) made that true of the Heap.

A law on the books alone does not close the gap. Two values can hold each
other's claims, or one can hold the claim to its own place. Every value then
has an owner, and still the program can reach none of them. It is how two
`Rc`s that point at each other leak in Rust. So a rule must also look at where
the owner is at the time of a store.

## Design

### The Corp says who owns a place

```proverb-loose
pub trait Corp {
    // ...the members it has today

    // Is `x` the claim to what is stored at `l`, or a part of it?
    logic fn owns(x: Self::Stake, l: Loc) -> Prop;

    // 1. A claim to nothing owns nothing.
    logic fn owns_empty(l: Loc) -> @(!Self::owns(empty(), l));

    // 2. Two claims joined own what the two own.
    logic fn owns_join(x: Self::Stake, y: Self::Stake, l: Loc, v: @(valid(join(x, y))))
        -> @(Self::owns(join(x, y), l) <==> (Self::owns(x, l) || Self::owns(y, l)));

    // 3. Where the books hold a value that may not be lost, a claim owns it.
    logic fn owns_stored(
        v: View,
        x: Self::Stake,
        l: Loc,
        r: Rec,
        held: @(Self::books(v, x)),
        at: @((v.recs)(l) === Option::Some(r)),
        linear: @(r.copyable === false),
    ) -> @(Self::owns(x, l));
}
```

`empty`, `join` and `valid` are those of `Self::Stake`. The `x` in `books(v, x)`
is all the claims that are out, joined.

A claim may own a *part* of a place. The Heap lends a cell in two halves, each
of which can read it, and then both halves own a part of the cell. A Corp whose
books never let a value lie in its memory can answer `false` everywhere.

### What a store asks

Every right that a Corp gives to put a value at `l` says which claim `y` the
writer gets back. It holds only if the books hold afterwards. It now also asks
this, if the value may not be lost:

```proverb-loose
// No claim that may be out beside `y` owns a part of `l`.
pub logic fn alone<K: Corp>(y: K::Stake, l: Loc) -> Prop {
    forall |rest: K::Stake| valid(join(y, rest)) ==> !K::owns(rest, l)
}
```

These rights are `writes` and `stores` of `corp.trait`, and `replaces`, which also
changes the type of the value. `corp.trait` has named only `writes` until now, so
this RFC writes `stores` down as `foundation::corp` has it. Moving a run of values
is a take and a store of each, so it asks this at each place that a value goes to.

`Sink` can't prove law 3, whatever its `owns` says. Its books hold while a
value lies in a block and no claim is out, and by law 1 nothing owns the value
then. And if its books did claim every value, the store in `forget` could not
give back a claim to nothing.

### Why this is enough

Right after a store, the writer holds a claim that nobody shares the place
with. So no value in memory owns a part of it, not even the new value itself.

Now go from a stored value to a value that owns a part of its claim, and on
from there. A store can't close a circle, because a circle through the new
place needs a value that owns a part of it. Nothing else puts such a value in
memory. So every such walk ends, and where it ends, the program itself holds a
part of the claim (laws 2 and 3). A program that holds no claim owns nothing
(law 1), so then no such value is left.

An exchange of claims needs no new condition. It has to keep the books for
all other claims, whatever they are, and by law 3 the values stay owned.

### Which values count

A value may be lost if it holds nothing linear and no Share. That is what the
memory's record of a stored value says (`copyable` in `mach.model`), and a write
over any other value, or a retire of its block, faults already. So a `Vec` counts
as one that may not be lost, although a program may drop it: it holds the claim
to its cells, and losing it does not run its drop.

The rule asks nothing new of a store of a `u32`. But no proof can use that yet.
`copyable<T>()` is only a name to a proof, also where `T` is `u32`. So until
proofs know its value, every store proves `alone`, and a Corp that lets a `u32`
lie in its memory has to say who owns it. This RFC does not change that, because
a change needs care: with a known `copyable`, a borrow through one claim would
have to exclude writes through another
([issue](../../issues/proofs-do-not-know-which-values-may-be-lost.md)).

### The Heap

In the Heap, a claim owns a cell if it has at least one side of it. Its books
claim each stored value's cell whole (RFC 0116), which gives law 3. A `FULL`
grant is alone, because nobody else can have a side of a cell that is claimed
whole. So `Ptr`, `Grant`, `Box`, `Vec` and arenas need no change.

### What can no longer be written

- **A store that hides the claim.** The value can't contain the claim to its
  own place, and the claim can't end up in some other stored value during the
  store. Afterwards the writer may put it anywhere.
- **A shared place, for a value that may not be lost.** After the store, someone
  else than the writer still owns a part of the place, or takes it over. None of
  the claims is alone then. This is about owning, not about who may write: it
  also refuses a handle that puts a value into a place that a root claim, held
  somewhere else, is responsible for.

The second is the real cost. These need it, at a type like `Vec<u8>` or `Box<T>`:

- a `RefCell` or a `Mutex` that several handles share,
- a channel, or any queue that one side fills and the other empties,
- the slot in which a task leaves its result for the one who waits for it.

In Rust, the first of these is exactly what makes a leak by a circle possible.
std has none of them today. Allowing them later means either showing in some
other way that there is no circle, or letting a type say that its values may be
lost, as Rust's proposed `Leak` trait would. Either one accepts more programs
and refuses none that this RFC accepts.

## Rules

| Rule | Examples |
|---|---|
| `corp.owns` | `litmus/machine/corp-own-books.accept.prvb`, `litmus/machine/corp-value-unowned.reject.prvb`, `litmus/machine/store-with-owner.accept.prvb`, `litmus/machine/store-without-owner.reject.prvb`, `litmus/machine/write-with-owner.accept.prvb`, `litmus/machine/write-without-owner.reject.prvb`, `litmus/machine/unclaimed-value.accept.prvb` |
| `corp.trait` | `litmus/machine/corp-own-books.accept.prvb`, `litmus/machine/corp-empty-books.reject.prvb`, `litmus/machine/corp-invalid-born.reject.prvb` |

`corp-own-books` is a Corp outside std that proves all laws.
`corp-value-unowned` is the same Corp, but it says that no claim owns
anything, and law 3 is refused. The two `store-` examples differ only in the
new condition, and so do the two `write-` examples. `unclaimed-value` proves, for
every Corp, that a value nobody claims may be lost.

A Corp with a charter of its own takes about 600 lines, too many for an example.
The program from the issue is one. The build has it as a test that must be
refused, next to a copy whose books claim each value, which must run.

The two older examples of `corp.trait` get the new members, and so does
`litmus/machine/birth-corp-binding.accept.prvb` of `env.birth`. Their verdicts
stay. The books in `corp-invalid-born` now also say that no value in memory
must be ended, so that it still has just the one error it is about.

On the prototype merged with a branch that has proof strategies (RFC 0101), five
of the seven new examples behave as written. In `corp-own-books` and
`corp-value-unowned`, the proof of `born_ok` is refused too: a strategy can't use
an equation between two claims yet. That is a gap in strategies. With `rewrite`
in its place, all seven gave the marked results on the prototype. The three older
examples have never run. They use RFC 0082's `Mem` and `Owned`, which no build has.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `trait Corp` has four members more. An implementation without them is refused with P0225. The Heap is the only one today. |
| Contracts, logic and proofs | `stores`, `writes` and `replaces` say more. Code that gets them from the Heap does not change. Code that proves them for a Corp of its own proves `alone` too. |
| Ownership and permissions | Point 4 of `core.sound.statement` now holds for values stored in a program's own memory too. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | std has about 320 more lines of proof about the Heap, and `foundation::corp` about 190. On the branch with typed memory, a cold check of std takes 31 to 34 s with and without them, and 4.3 instead of 4.0 GB. That needs [PR 621](https://github.com/nikhilgarg28/proverb/pull/621): before it, the four members cost 8 s, because each call of a trait's logic fn copied the whole trait. |
| C interoperability | None. A C allocator binds to a Corp as before. |
| Diagnostics | None new. A missing law is P0225, a missing proof P0312. |
| Trust model and Lean model | No new trusted function and no new axiom. The trusted store and write have a stronger premise. The model proves that it is enough. |

**What the model proves.** `lean/Proverb/Machine/Owns.lean`, on the build
branch, has two theorems, for any number of Corps:

- `led_to`: each stored value that may not be lost is owned by the program or
  through other values. The program holds a part of its claim, or a stored value
  does for which the same is true.
- `nothing_lost`: a program that starts with empty memory, and ends with
  nothing in its hands, has left only values in memory that may be lost.

They cover stores, writes through a borrow, takes, exchanges, births, retires,
and blocks that a Corp adopts from an allocator and releases again, in a program
that runs one step at a time and does not abort. As in the model of RFC 0107, a
write through a borrow is one step, at the end of the borrow: the model does not
say what other steps do while it is open. It has no bulk move, which counts as
takes and stores. The model's trait has the same three laws. That the trait in
`foundation` matches the model's was compared by reading, as for the other laws
of `Corp`.

## Alternatives

- **Two claims never own the same place.** This was the third law in the issue
  before this RFC, and it is simpler: a store asks that the claim that comes
  back owns the place. But it is false for the Heap, which lends a cell in two
  halves. And where a place can have two owners, it is not enough that the
  writer is one of them: the other half could lie inside the new value. So the
  store asks that the writer is alone.
- **Let only std write a Corp.** It takes one line, and can be lifted later.
  But no other library could keep books for its own memory until then.
- **Accept the loss.** Rust does. C3 would have to be weakened, and no type
  could rest its safety on being ended.
- **Refuse circles by levels.** Each place gets a number, and a value may only
  hold claims to places with a higher one. This allows places with several
  writers. But every container would carry levels in its type, also the ones
  that can't form a circle.
- **Check on exit that the books are empty.** That is only possible for one
  whole program with a known list of Corps, and it says nothing about a library
  by itself.

## Prior art

- [Iron](https://popl19.sigplan.org/details/POPL-2019-Research-Papers/36/Iron-Managing-Obligations-in-Higher-Order-Concurrent-Separation-Logic)
  (POPL 2019) proves that no memory is leaked, by counting all of it exactly.
  RFC 0116 did the same for the Heap's books.
- [Connectivity graphs](https://www.cs.cmu.edu/~balzers/publications/cgraphs.pdf)
  (POPL 2022) proves the absence of leaks and deadlocks from the fact that the
  graph of who holds what has no circle. The proof here is of that kind, with
  values as the nodes and parts of claims as the edges.
- [Higher-order leak and deadlock free locks](https://www.cs.cmu.edu/~balzers/publications/locks.pdf)
  (POPL 2023) allows a lock with several holders, by a rule on how the holders
  may be connected. It is a candidate for lifting the limit above.
- [LinearActris](https://cpv.au.dk/pdfs/2024-popl-linear-actris.pdf) (POPL 2024)
  brings this into separation logic, for channels.
- Rust accepts leaks: `mem::forget` is safe, and `Rc` can form circles. Types
  that need to be ended have to be used through a closure instead.

## Unresolved questions

None that blocks this RFC. When std gets a place that several handles share, its
RFC has to say what the place may hold.

The build is one pull request: the Lean model, the trait and the three rights
in `foundation`, the laws for the Heap, and the two test programs. It needs
[PR 611](https://github.com/nikhilgarg28/proverb/pull/611), which lets a law
of a trait deny a member of the same trait, as law 1 does. A prototype of all
of it but the tests exists on `claude/corp-owns`.
