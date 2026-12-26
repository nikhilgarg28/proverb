# RFC 0160: When a `Relaxed` step may take a claim

- **Status:** accepted
- **Issue:** issues/relaxed-steps-that-take.md
- **Supersedes:** none

## Summary

RFC 0134 lets an atomic step take a claim without an acquire "if it says nothing that `x` does not". That clause
of `mach.atomic.step` is too wide: a thread that uses it twice can race with another one, although each step meets
the rule. This RFC replaces the clause. A step may take a claim without an acquire if it could take the same claim
whatever deposit lay there. `Arc::clone` still needs only `Relaxed`. The compiler has no atomics yet, so no program
changes.

The proofs also showed that `corp.apart`, the rule on what a Corp says about threads, asked for the wrong thing in
two places. This RFC repairs them too.

Both the hole and a theorem for the new clause are proved in Lean, for a model of executions that is being built as
step 1 of RFC 0134. "What is proved" below says what the theorem assumes.

## Motivation

Six passes guard `data`. Reading takes two and writing five, so nobody writes while somebody reads. `spare` counts
the passes that nobody has. One of them is never given out, so at least one always lies there.

```
// thread 1, has 2 passes
data.read();
spare.fetch_add(2, Release);                       // 1 becomes 3

// thread 2, has 2 passes. A step that fails takes nothing
spare.compare_exchange(3, 2, Relaxed, Relaxed);    // takes one, has 3
spare.compare_exchange(2, 1, Relaxed, Relaxed);    // takes one, has 4
// gets a fifth pass from thread 3, through another place and with an acquire
data.write(5);
```

The write races with the read, because no acquire makes thread 2 wait for what thread 1 released.

Take the first of the two steps under the old clause. Thread 2 has two passes and takes a third. Three passes allow
only reading, as two do. At least one pass always lies in `spare`, so whatever is valid beside two passes and that
one is valid beside three. The step therefore "says nothing new". The second step is judged from three passes, and
the same words hold again. Each step counts on the one pass that always lies there, and there is only one.

## Design

The clause becomes:

> A part of what is taken needs no order if the same part could be taken whatever lay there. That is so when, for
> each value `v` and each deposit `d` with `brings(l, v, d)` that the books accept together with what is kept and
> what is sent, the Corp allows an exchange of these three for what is kept, that part, and a deposit that may lie at
> `l`. A Corp says at which locations a `store` may be used, and at such a location the deposit has to be `d` itself.

**`Arc::clone` meets it.** For each count that a deposit may have, one more owner can be made and the count goes up
by one. What the new owner gets is the same each time, and nobody had it before. That the count does not wrap is
what std already has to show for every `clone`.

**The passes don't.** With one pass in `spare`, taking it would leave none, and `spare` never holds none. So the
first step already needs `Acquire`.

**The clause asks about claims, not about what the instruction does.** A `clone` written as a loop around
`compare_exchange` takes something only when the count is the expected one. It is `Relaxed` all the same, since the
exchange exists for every other count too.

**`store` is a case of its own.** A step that reads and writes in one hands on the deposit it found. A `store`
throws it away and puts down one that its own thread made. The proof for places with a `store` works only if the
deposit stays the same. No execution is known in which a weaker condition would race, so this part may be stricter
than it has to be. It matters for one plan: Rust's `Arc::get_mut` unlocks the count of weak handles with a `store`.
In std this has to be a `swap`, or `Weak::clone` could not be `Relaxed`.

The old clause also asked that what is taken allows no new access. The proof doesn't need that, so it goes.

### What a Corp says about threads

Four sentences of `corp.apart` and `mach.atomic.step` change.

**A write needs a stake that allows it.** `corp.apart` asked a Corp to prove that `writes` holds only for accesses
the stake allows. The Heap can't prove that. `writes` asks that the books still hold after the write, and they do
when the same value is written again:

```
// both threads have half of `x`, which is 5: enough to read, not to write
thread 1:  x = 5;
thread 2:  println(x);
```

On one thread nobody can tell. With two it is a race, whatever the value. So an access through a claim now needs the
stake to allow it, at each byte, besides what `corp.trait` asks. For the Heap that means that a plain write needs the
whole of the cell.

**Two stakes are compared by the books.** `corp.apart` asked that two stakes that are *valid* together never allow
conflicting accesses. For the Heap, two cells that overlap are valid together, although no Heap has both. The rule
now asks it of stakes that the books accept together. `mach.atomic.step` says "valid together" in the same sense and
changes with it.

**One demand goes.** An exchange no longer has to show that it adds no access. The proof doesn't
use it: with two stakes compared by the books, an access that conflicts with another thread's is ruled out anyway.

**One comes in.** A stake allows accesses only in live blocks of its own Corp. The proof needs it for two Corps side
by side.

### What is proved

Three theorems, about executions as C++20 describes them, with stakes that move along their steps:

1. The six passes meet every condition with the old clause, and race.
2. If every step is an exchange that the Corps allow, what is sent has a release, what is taken has an acquire, and
   what is taken without one meets the new clause, then two accesses that conflict are always ordered by
   happens-before. Fences, loads that see an old value and places written with `store` are covered.
3. The Heap meets the new `corp.apart`, and an execution as in 2 on the memory of chapter 82 keeps all books and
   never faults.

With the new clause a lock, the counts of `Arc` and a queue with one thread at each end are proved step by step, and
each is refused with a weaker order.

The last two theorems assume two things that C++20 does not give:

- A claim to an atomic step says that the place is there: it was made with a plain write and is not ended. That is
  for each Corp to show, from its books.
- The steps can be put in one order that agrees with happens-before and in which none sees the value of a later
  one. iRC11, the model used for proofs about Rust's library, assumes this too. C++20 allows more: a `Relaxed` load
  may see a `Relaxed` write that comes after it in another thread, which in turn saw a later write of the first
  one. RFC 0134 (`mach.thread`) excludes only cycles in which a value comes out of nothing.

The second point is a gap between the theorem and `mach.thread`, and it was there before this RFC. The build of
`mach.atomic.step` has to close it. [An issue](../../issues/relaxed-loads-and-later-writes.md) has the choices.

## Rules

| Rule | Examples |
|---|---|
| `mach.atomic.step` | `litmus-packages/threads/lock-block.accept.json` |
| `corp.apart` | `litmus-packages/threads/lent-to-a-thread.accept.json`, `litmus-packages/threads/write-from-two-threads.reject.json` |

Both rules are about the proofs of a Corp. As in RFC 0134, a program in Proverb reaches only a part of it, and
the program listed uses the rule but not this clause. The example for the clause is in the Lean model: the six
passes, which it refuses.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | Who writes a lock-free structure proves the new clause for each `Relaxed` step that takes something. The proof that the step works for every value already contains most of it. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | A step that the old clause wrongly allowed needs `Acquire`. On x86-64 that costs nothing. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | The missing fact names the deposit for which the step could not take the same. |
| Trust model and Lean model | Nothing new is trusted. The model proves the rule before the core gets it. |

## Alternatives

**No exception.** Every step that takes something would need an acquire. That is simplest, but `Arc::clone` would be
slower than in Rust on ARM, where counting up is common and `Relaxed` is enough.

**An exception only for claims that are newly made**, with a word for "new" in the Corp. It would cover
`Arc::clone`, but each Corp would have to say what is new, and the exchange says it already.

**Keeping the old clause for one use per thread.** Nothing in a proof counts how often a thread has done something.

## Prior art

FSL and iRC11, the logic of "RustBelt Meets Relaxed Memory" (POPL 2020), have a similar limit: what a `Relaxed` read
learns stays unusable until an acquire fence, unless it is of a kind that holds for every thread. RFC 0134 has such
fences as well. That paper also proves a version of Rust's `Arc`, whose `clone` is `Relaxed`. The condition here, an
exchange that exists for every deposit, is our own.

## Unresolved questions

[The issue](../../issues/relaxed-steps-that-take.md) asked whether the owner wants these repairs, and they do. It blocks step 3 of RFC 0134's build,
where the core gets `mach.atomic.step`. The recommendation is to accept it.

RFC 0134 is decided and stays as it is. Where it explains `Arc::clone` with a claim that "tells its thread nothing
new", this RFC gives the reason that holds.

One adversarial review found no race that the new clause allows. It found that the first example here did not meet
the old rule, that the theorem assumed facts about executions that C++20 gives only where there is no race, and
several sentences that claimed too much. The theorem was proved again without those facts, and the text repaired.
