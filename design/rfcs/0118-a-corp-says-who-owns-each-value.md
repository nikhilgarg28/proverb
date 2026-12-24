# RFC 0118: A Corp says who owns each stored value

- **Status:** draft
- **Issue:** issues/a-corp-can-lose-a-linear-value.md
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

The cost is a limit: a place that several holders may each write can't hold a
value that may not be lost. No such place exists in std today.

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
of which can read it, and then both halves own a part of the cell. A Corp that
stores only values that may be lost can answer `false` everywhere.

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

These rights are `writes` of `corp.trait`, and `stores` and `replaces` of
RFC 0090. For a value that may be lost, they ask what they ask today.

`Sink` can't prove law 3, whatever its `owns` says. Its books hold while a
value lies in a block and no claim is out, and by law 1 nothing owns the value
then. And if its books did claim every value, the store in `forget` could not
give back a claim to nothing.

### Why this is enough

Right after a store, the writer holds a claim that nobody shares the place
with. So no value in memory owns a part of it, not even the new value itself.

Now go from a stored value to a value that owns a part of its claim, and on
from there. A store can't close a circle, because a circle through the new
place needs a value that owns a part of it. Nothing else puts a value in
memory. So every such walk ends, and where it ends, the program itself holds a
part of the claim (laws 2 and 3). A program that holds no claim owns nothing
(law 1), so then no such value is left.

An exchange of claims needs no new condition. It has to keep the books for
all other claims, whatever they are, and by law 3 the values stay owned.

### Which values count

A value may be lost if its type is `Copy`. The memory's record of a stored
value says only that (`mach.model`), and a retire already faults on any other
value. So a `Vec` counts as one that may not be lost, although a program may
drop it: losing it does not run its drop, and it loses the claims inside.

A right for a generic `T` takes `copyable<T>()`. No lemma says yet that it is
true for a type that is `Copy`, so a Corp that proves its rights for every `T`
has to prove `alone` too. This RFC does not add that lemma.

### The Heap

In the Heap, a claim owns a cell if it has at least one side of it. Its books
claim each stored value's cell whole (RFC 0116), which gives law 3. A `FULL`
grant is alone, because nobody else can have a side of a cell that is claimed
whole. So `Ptr`, `Grant`, `Box`, `Vec` and arenas need no change.

### What can no longer be written

- **A store that hides the claim.** The value can't contain the claim to its
  own place, and the claim can't end up in some other stored value during the
  store. Afterwards the writer may put it anywhere.
- **A place with several writers, for a value that may not be lost.** Say a
  Corp lets each of several claims write a cell, as a `RefCell` shared by
  several `Rc`s would need. None of these claims is alone, so the cell can
  hold a `u32` but not a `Vec` or a `Box`. In Rust, exactly this cell is what
  makes a leak by a circle possible.

The second is the real cost. std has no such type today. Allowing it later
means either showing in some other way that there is no circle, or letting a
type say that its values may be lost, as Rust's proposed `Leak` trait would.
Either one accepts more programs and refuses none that this RFC accepts.

## Rules

| Rule | Examples |
|---|---|
| `corp.owns` | `litmus/machine/corp-own-books.accept.prvb`, `litmus/machine/corp-value-unowned.reject.prvb`, `litmus/machine/store-with-owner.accept.prvb`, `litmus/machine/store-without-owner.reject.prvb`, `litmus/machine/unclaimed-value.accept.prvb` |
| `corp.trait` | `litmus/machine/corp-empty-books.reject.prvb`, `litmus/machine/corp-invalid-born.reject.prvb` |

`corp-own-books` is a Corp outside std that proves all laws.
`corp-value-unowned` is the same Corp, but it says that no claim owns
anything, and law 3 is refused. The two `store-` examples differ only in the
new condition. `unclaimed-value` proves, for every Corp, that a value nobody
claims may be lost.

The two examples of `corp.trait` get the new members, and so does
`litmus/machine/birth-corp-binding.accept.prvb` of `env.birth`. Their verdicts
stay. The books in `corp-invalid-born` now also say that no value in memory
must be ended, so that it still has just the one error it is about.

The prototype checked all five new examples: three are accepted, and two are
refused at the marked line with the marked error. Its branch does not have proof
strategies (RFC 0101) yet, so there the proofs that open a definition were
written with `rewrite`. Strategies of the same form were checked on main, with a
trait of the same shape.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `trait Corp` has four members more. An implementation without them is refused with P0225. The Heap is the only one today. |
| Contracts, logic and proofs | `stores`, `writes` and `replaces` say more. Code that gets them from the Heap does not change. Code that proves them for a Corp of its own proves `alone` too. |
| Ownership and permissions | Point 4 of `core.sound.statement` now holds for values stored in a program's own memory too. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | std has about 320 more lines of proof about the Heap, and `foundation::corp` about 190. @@TIME@@ |
| C interoperability | None. A C allocator binds to a Corp as before. |
| Diagnostics | None new. A missing law is P0225, a missing proof P0312. |
| Trust model and Lean model | No new trusted function and no new axiom. The trusted store and write have a stronger premise. The model proves that it is enough. |

**What the model proves.** `lean/Proverb/Machine/Owns.lean`, on the build
branch, has two theorems, for any number of Corps:

- `led_to`: from each stored value that may not be lost, the program can get to
  the value. It holds a part of its claim, or a stored value does that it can
  get to in the same way.
- `nothing_lost`: a program that starts with empty memory, and ends with
  nothing in its hands, has left only values in memory that may be lost.

They cover stores, writes through a borrow, takes, exchanges, births and
retires, in a program that runs one step at a time and does not abort. The
model's trait has the same three laws. That the trait in `foundation` matches
the model's was compared by reading, as for the other laws of `Corp`.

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

None that blocks this RFC. When std gets a cell with several writers, its RFC
has to say what the cell may hold.

The build is one pull request: the Lean model, the trait and the three rights
in `foundation`, the laws for the Heap, and the program from the issue as a
test that must be refused. A prototype of all of it but the test exists on
`claude/corp-owns`.
