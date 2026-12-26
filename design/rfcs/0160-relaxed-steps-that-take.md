# RFC 0160: When a `Relaxed` step may take a claim

- **Status:** proposed
- **Issue:** issues/relaxed-steps-that-take.md
- **Supersedes:** none

## Summary

RFC 0134 lets an atomic step take a claim without an acquire "if it says nothing that `x` does not". That clause
of `mach.atomic.step` is too wide: a thread that uses it twice can race with another one, although each step meets
the rule. This RFC replaces the clause. A step may take a claim without an acquire if it could take the same claim
whatever deposit lay there. `Arc::clone` still needs only `Relaxed`. Nothing else in RFC 0134 changes, and no
program changes, since the compiler has no atomics yet.

The hole and the repair are both proved in the Lean model of threads, which is being built as step 1 of RFC 0134.
That model is in a pull request of its own.

## Motivation

Six passes guard `data`. Reading takes two and writing five, so nobody writes while somebody reads. `spare` counts
the passes that nobody has. One of them is never given out, so at least one always lies there.

```
// thread 1, has 2 passes
data.read();
spare.fetch_add(2, Release);        // 1 becomes 3

// thread 2, has 2 passes
spare.fetch_sub(1, Relaxed);        // 3 becomes 2
spare.fetch_sub(1, Relaxed);        // 2 becomes 1
// gets a fifth pass from thread 3, through another place and with an acquire
data.write(5);
```

The write races with the read, because no acquire makes thread 2 wait for what thread 1 released.

Take the first `Relaxed` step under the old clause. Thread 2 has two passes and takes a third. Three passes allow
only reading, as two do. A pass always lies in `spare`, so whatever is valid beside two passes and that one is valid
beside three. The step therefore "says nothing new". The second step is judged from three passes, and the same words
hold again. Each step counts on the one pass that always lies there, and there is only one.

## Design

The clause becomes:

> What is taken needs no order if the same could be taken whatever lay there. That is so when, for each
> value `v` and each deposit `d` with `brings(l, v, d)` that is valid together with `x`, the Corp allows an exchange
> of `x` and `d` for what is kept, what is taken and a deposit that may lie at `l`. At a location that is
> also used with `store`, that deposit has to be `d` itself.

**`Arc::clone` meets it.** Whatever the count is, one more owner can be made and the count goes up by one. What the
new owner gets is the same each time, and nobody had it before.

**The passes don't.** With one pass in `spare`, taking it leaves none, and `spare` never holds none. So the step
needs `Acquire`, at once and not only the second time.

**A step that goes by the value it saw** usually needs an acquire. A `compare_exchange` that takes a pass only when
it saw three is an example. Where it saw one it would take nothing, so what it takes depends on what lay there.

**Why `store` is a case of its own.** A step that reads and writes in one hands on the deposit it found. A `store`
throws it away and puts down one made of what its own thread sends. So a thread that has not acquired anything
can't know that a changed deposit is what lies there next.

The old clause also asked that what is taken allows no new access. The proof doesn't need that, so it goes.

### What is proved

The model has one theorem for all protocols: two accesses that conflict are ordered by happens-before if each step
is an exchange that the Corps allow, what is sent has a release, what is taken has an acquire, and what is taken
without one meets the new clause. It covers fences, loads that see an old value and places that are written with
`store`. A second theorem says that the six passes above meet everything but the new clause, and race.

The first theorem assumes that nodes can be put in one order in which no step sees the value of a later one. RFC 0134
already promises that no value comes out of a cycle of `Relaxed` reads and writes. The assumption is stronger: it
also excludes executions where a `Relaxed` load sees a `Relaxed` write that its thread's later write led to, through
other threads, without any dependency. How the proof covers those is part of the model's pull request, and the
clause is not used by the compiler before that is settled.

## Rules

| Rule | Examples |
|---|---|
| `mach.atomic.step` | `litmus-packages/threads/lock-block.accept.json` |

The rule is about the proofs of a Corp. As in RFC 0134, a program in Proverb reaches only a part of it, and the
examples for the clause are executions in the Lean model: the six passes, which it refuses.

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

Logics for C++20's memory model draw the same line. In GPS and in iRC11, the logic of "RustBelt Meets Relaxed
Memory" (POPL 2020), what a `Relaxed` read learns stays unusable until an acquire fence, unless it holds for every
thread. RFC 0134 has such fences as well. That paper also proves Rust's `Arc`, whose `clone` is `Relaxed`.

## Unresolved questions

[The issue](../../issues/relaxed-steps-that-take.md) asks whether the owner wants this repair. It blocks step 3 of RFC 0134's build,
where the core gets `mach.atomic.step`. The recommendation is to accept it.
