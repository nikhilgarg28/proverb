# Implementations for snapshot types are accepted

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `types.logical.snapshot.closed`

## Goal

`types.logical.snapshot.closed` says "No implementation is written for a
snapshot type and nothing replaces how a type is snapshotted." The compiler
accepts implementations for one:

```proverb
use std::logical::{Nat, Snap};
struct W { g: Nat }
impl Snap<W> { logic fn size(self) -> Nat { self.g } }
fn f(w: &W) needs(@(0 <= snap!(w).size())) {}
```

The same holds for a trait of the package's own, for a run-time `fn` in such a
block, and for the snapshot of a type from another package
(`impl Snap<std::vec::Vec<u32, Malloc>> { .. }`, although P0109 refuses the
same on `List`).

Either the compiler refuses these or the rule is changed to say which it
allows. Changing the rule is the owner's decision.

## Can it prove anything false?

No way was found. This is not a proof that there is none. The methods are
ordinary declarations that the proof kernel checks, so they assume nothing.
Tried and refused:

- `impl Model for Snap<W>` and `impl PartialEquiv for Snap<W>` (P0109), so how
  a snapshot is modelled or compared can't be replaced.
- Reading a field of `Snap<W>` that the block can't see on `W` (P0204).

Inherent `logic fn`s named `model`, `equiv` and `exact` on `Snap<W>` are
accepted and do not make two snapshots provably equal.

## Out of scope

Where logical code looks a method up.

## Verification

Each program above is refused, or the rule's text allows it, with a `reject`
and an `accept` example for the rule.

## Log

### 2026-12-30, the LevelDB port's gaps
Found while answering whether logic methods could be written on snapshot and
model types only. Tried on `main` at 116e56edf7.
