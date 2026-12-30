# RFC 0193: What a claim to memory says of its types

- **Status:** accepted
- **Issue:** issues/what-a-claim-says-of-its-types.md
- **Supersedes:** none

## Summary

`Holding` and `Claim` are the rights to memory that every pointer type is built on. They name what they lead to only
in a logical argument. RFC 0134 says that they may not go to another thread until a proof says what they own, but the
proof it asks for is not enough for that, and the compiler doesn't ask for any. So today a value that belongs to one
thread can be taken to another.

This RFC says what has to be proved. For `Send` it is proved once for each kind of memory, and not for each type that
uses it. For the check that no value owns itself, it stays a short proof for each kind of claim. The proofs are written
and pass for the Heap, `Box`, `Arc` and `Weak`, in a copy of std. The compiler doesn't use them yet.

## Motivation

```proverb
struct Local { n: u32, here: OneThread }        // may not leave its thread

struct Parcel<a: Loc, s: Snap<Slot<Local>>> {
    h: Holding<HeapStake, Heap, { cell_of<Local>(a, s) }>,   // the right to a `Local` on the heap
}
```

A `Parcel` must not go to another thread, since whoever has it can take the `Local` out. The compiler accepts it,
because it looks for types without `Send` only among the parts and the type arguments, and `Local` stands in neither.
Nothing in std is affected: its types name their `T`. But nothing stops a library from writing a `Parcel`, and
`Rc<T>`, `LocalMutex<T>` and `ThreadLocal<T>` will rest on such a value staying where it is.

RFC 0134 has the claim's author prove that every value the claim owns has one of the types it names. That is right for
ownership circles. For `Send` it leaves a way out: a claim that owns nothing now can become one that does. A `Weak` is
such a claim. One written without its `T` would own nothing, go to another thread, and be upgraded there.

## Design

### Memory that threads share holds only what may be shared

The books of a Corp say which memories are possible. If they accept only values whose types have `Send`, no claim to
that memory can lead to anything else, whatever it says and whatever becomes of it. So one proof about the books
settles it for every claim:

```proverb
pub trait SendOnly: Corp {
    logic fn send_only(
        v: View, x: Self::Stake, l: Loc, r: Rec,
        h: @(Self::books(v, x)),
        at: @((v.recs)(l) === Option::Some(r)),
    ) -> @(sends(r));
}
```

`sends(r)` is a new statement of `foundation`: the value in the record `r` may be used on every thread. It holds for
the record of a `T` with `Send`, and for a place for atomic steps, which holds a number or a pointer. Nothing else
shows it.

`Counted`, the memory behind `Arc` and `Weak`, is such a Corp. Its functions that store a value now ask for a `T` with
`Send`, which `Arc<T>` has anyway. Locks and channels will be the same.

### Heap claims tell what they own

The Heap also holds values that stay on one thread, so its books can't promise this. There a claim's state has to say
which types it owns, and the Corp proves that a claim keeps to what it owns. That is the trait `Exact`, in words:

1. **Unseen.** If a claim doesn't own a value, that value might as well not be there. So nobody can read it with that
   claim alone.
2. **Kept.** No exchange makes a claim own a value that it didn't own.
3. **Stays.** Nobody else changes a value that a claim owns, or owns a part of. So nobody can put another type there
   after the claim was sent.
4. **Alone.** Nothing of value is left at a place for others to pick up (`mach.atomic.step`).

A claim to such memory has `Send` if its state implements `Over` and all the types it names have `Send`. For
`Grant<T, a, q>`, the right to a `T` that `Box` and `Vec` are built on, that type is `T`.

These hold for places with atomic steps too, since such a place can become an ordinary one again.

A claim to memory that is neither lacks `Send`. So does a `Holding` of the Heap, which has no state, and a `Taken`, which
is what an atomic step took before its order is settled. To send one, make a claim of it. A kind of memory that belongs
to one thread, as `Rc<T>` will have, says so by `Reach = OneThread` (`corp.apart`), and then no claim to it has `Send`.

### Who owns what

The check for circles needs to know which types a claim owns, whether others own them too, and whether they can change
while the claim is lent. RFC 0134 has four traits for that, on permissions. They become three, on the states of
claims, where the proofs are:

```proverb
pub trait Over<K: Corp, I>: State<K::Stake, I> { type Of: Types; .. }   // every value it owns is of a type in `Of`
pub trait Sole<K: Corp, I>: State<K::Stake, I> { .. }                   // nobody else owns it
pub trait Still<K: Corp, I>: State<K::Stake, I> { .. }                  // it doesn't change while the claim is lent
```

`impl Over<Heap, Loc> for Full<T> { type Of = (T,); .. }` is what `Box<T, A>` rests on. `Bare`, the fourth, goes: a
claim that owns nothing of value has an `Of` that doesn't list it. `Weak<T>` lists only a private type of std. `Still`
isn't needed for memory that is `Exact`, where the third and fourth laws say it for all claims.

A claim whose state says nothing leads to every type, as before. `Of` is always a tuple of types, so nobody can fill it
with a type that stands for all of them. A permission that only trusted code makes, such as the right to a `static mut`,
has no claim to look at and leads to its type arguments, as in RFC 0134.

### What was run

In a copy of std, checked by the compiler of PR 864 (type levels):

- `Counted`'s books accept only values with `Send`, and every step on its counts still has its proof. `sends` had a
  stand-in with a body there, since the compiler can't yet declare such a statement.
- The Heap's four laws are proved as lemmas.
- `Over`, `Sole` and `Still` are proved for `Box`, `Over` and `Still` for `Arc` and `Weak`. What `Over` needs for a
  `Grant`, whole or a fraction, is a lemma: what it owns is the value in its slot.

`Vec` and `Atomic` were not tried. Neither were `Spent`, `Receipt` and the arenas, which hold a bare `Holding` today.
`Box` has a `Receipt`, so these have to become claims with a state that owns no value before the check for `Send` is
turned on, or `Box<u32>` would lose it.

The traits themselves can't be declared in std today. A trait can't yet use the members of a trait that bounds its
parameter, such as `K::Stake`, in its laws, and the full set of the Heap's laws hits the same limit. That is the first
step of the build.

### A correction

`mach.atomic.step` asked that where a deposit owns something, some other stake "allows a step" at that place. What was
built, and what makes the deposit reachable, is that another stake owns the place. The rule now says so.

## Rules

| Rule | Examples |
|---|---|
| `corp.send` | `litmus-packages/threads/claim-that-names-its-type.accept.json`, `litmus-packages/threads/claim-that-hides-a-local-value.reject.json` |
| `types.class.send` | `litmus-packages/threads/claim-that-hides-a-local-value.reject.json`, `litmus-packages/threads/claim-that-does-not-say-what-it-owns.reject.json` |
| `types.owner` | `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/node-owns-itself.reject.json` |
| `types.owner.circle` | `litmus-packages/threads/links-that-cannot-close.accept.json`, `litmus-packages/threads/circle-through-once.reject.json` |
| `types.owner.hidden` | `litmus-packages/threads/callback-that-says-what-it-keeps.accept.json`, `litmus-packages/threads/callback-keeps-more.reject.json` |
| `mach.atomic.step` | `litmus-packages/threads/lock-block.accept.json` |
| `corp.apart` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |

No earlier example changes its verdict. The changes to the last four rules are small: they speak of claims where they
spoke of permissions, and `corp.apart` points to `corp.send`.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Five traits in `foundation::corp`, the statement `sends`, and `Types` for the tuples in `Of`. Whether a type has `Send` still follows from its declaration. |
| Contracts, logic and proofs | Who writes a new kind of memory proves `SendOnly` or `Exact` once, or its claims stay on one thread. Who writes a new state for claims proves `Over` in a few lines, and `Sole` or `Still` where it holds. |
| Ownership and permissions | A permission states nothing of its own any more. What it is follows from its claims. |
| Erasure and runtime behavior | None. All of it is proofs. |
| Modules, compilation and caching | One look-up for each claim in a declaration. std has a few hundred lines of proofs more, checked when the compiler is built. |
| C interoperability | None. |
| Diagnostics | The error at a send names the claim and what is missing: "a `Holding` doesn't say what it owns", or the type in `Of` without `Send`. |
| Trust model and Lean model | One new trusted statement, `sends`, with two ways to show it. The Lean model of the type checker gets `corp.send`, and its model of ownership takes the three traits per claim. |

## Alternatives

**One more member of every Corp**, a law that a claim always names the types near it. It was tried first. It has to
cover everything that can be exchanged for the claim, by anyone, also after it was sent. That is false for simple
versions of the law, and hard to prove for the counts of an `Arc`.

**Only std may say that a claim has `Send`**, as a trusted mark. That is less work, but libraries could not write their
own pointer types for threads, and Rust's `unsafe impl Send` would be back.

**No claim ever has `Send`.** Then no pointer could go to another thread.

**All memory holds only values with `Send`.** One proof would do for everything, but `Rc` and `Box<Local>` would have
nowhere to live.

## Prior art

In Rust the author of a pointer type writes `unsafe impl<T: Send> Send for Box<T>`, and nothing checks it. RustBelt
(POPL 2018) proves such claims by hand, one type at a time, by showing that a type's ownership doesn't depend on the
thread. Here the proof is about the memory, and each type gets it by naming what it holds.

## Unresolved questions

**A hidden root permission.** Statics may not lead to a root such as `Abort`, and a function is compiled as one that
waits if a parameter leads to `Suspend`. Both use the same notion of what a type reaches. A library with its own kind
of shared memory could write a claim like a `Weak` without its `T`, and so hide a root in it. A thread would then use a
right that no signature shows. No memory is misused by that. RFC 0134 has the same gap, and this RFC doesn't close it.

[The issue](../../issues/what-a-claim-says-of-its-types.md) records the owner's acceptance of this RFC. The build has three
steps: traits whose laws use their parameters' members, in the compiler and the Lean model; the traits and proofs here;
then the two checks, for `Send` and for circles.

One adversarial review found no way around the two traits. It found that the first text forgot `Taken`, left out atomic
places from `Exact`, let anyone define what `Of` may be, and didn't agree with `corp.apart`. All four are repaired.
