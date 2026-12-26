# Code generic over a Corp cannot be used at `Heap`

- **Kind:** task
- **Status:** closed
- **Closed by:** [PR 864](https://github.com/nikhilgarg28/proverb/pull/864)
- **Rules:** `corp.trait`, `core.check.evidence`

## Goal

Code generic over a Corp works at `Heap` as it does at any other Corp.

## What happens today

A function that is generic over a Corp checks. Used at `Heap`, or at any
Corp whose stakes say what its cells hold, it is refused, whatever it does:

```
#[derive(Phantom, !Discard)]
struct Tok<K: ?Discard> { n: Nat }

fn make<K: Corp>() -> (t: Tok<K>) gives(@(t.n === 3)) {
    let t: Tok<K> = Tok { n: 3 };
    t
}

let t = make<Heap>();   // P0907, `core.check.evidence`
```

The same cause shows in three more forms:

- A logic fn over `K: Corp`, used at `Heap`, is P0312. If its result is an
  equality of stakes, even `x === x`, it is P0907.
- `impl Sub for Heap` for a `trait Sub: Corp` is P0907: the evidence does not
  prove the supertrait.
- `trait In<S: Logical + Copy>`, implemented for a type at `S = Rec` or
  `S = HeapStake`, is P0907.

## Why

A `HeapStake` holds `Rec`s. A `Rec` can hold the snapshot of a value of any
type, so its type is one universe above those types. Generic code is checked
with `<K as Corp>::Stake` in the lower universe, so nothing proved there
applies to the Heap's stakes. The elaborator keeps a second copy in the
higher universe (`$semantic.`) only of traits that take a `Charter`
parameter and of the trusted functions of `foundation::corp`, and it writes
out the bodies of a few logic fns in place.

## Ways to fix it

1. A definition takes universe levels as parameters, as in Lean. Generic
   code is then checked once. The kernel is trusted, and today only its
   built-in definitions have levels.
2. The elaborator makes a second copy of each generic definition that is used
   at such a type. The kernel stays as it is, and those definitions are
   checked twice.
3. A Corp's `Stake` is always in the higher universe. There is one copy, and a
   Corp with ordinary stakes has to say that its stake type is of that kind.

## Required behavior

The programs above are accepted. Until then the error is a P0300 that names
the limit, not a compiler bug.

Out of scope: containers over any Corp. [Containers generic over the
Corp](containers-generic-over-corp.md) need this first.

Verified by running the programs, by a litmus example of each form, and by
the Lean reference reaching the same verdicts.

## Log

### 2026-12-26, project thread "Build machine model, Box and Vec"
Found while trying `Box` and `Vec` over any Corp. That work is paused, so
nothing waits for this.

### 2026-12-26, project thread "Make generic code work with Heap"
The owner asked for an RFC and a plan for the first way.
[RFC 0159](../design/rfcs/0159-type-levels.md) proposes it, and its choices are in
[type-levels](type-levels.md).

The owner accepted it the same day. [type-levels-build](type-levels-build.md) has the
plan and the hand-off notes.

### RFC 0159 implementation

The driver accepts `function-at-heap`, `lemma-at-heap`, `subtrait-of-corp`
and `trait-at-record` in [the package suite](../litmus-packages/type-levels).
These examples now run in the driver regression test. The Lean checks cover
the Core rules and the exported std proofs. They do not run the source
packages directly.
