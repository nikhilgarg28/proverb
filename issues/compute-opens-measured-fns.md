# `compute` opens a logic fn with a measure

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.fn.opaque`

## Goal

A logic fn is opaque at calls, so `compute` does not evaluate one. It does when
the fn has `#[decreases]`:

```proverb
logic fn next(n: Nat) -> Nat { n + 1 }
logic fn a() -> @(next(2) === 3) { prove!(next(2) === 3) by compute }    // P0312

#[decreases(n)]
logic fn sum(n: Nat) -> Nat { if decide!(n === 0) { 0 } else { sum(n - 1) + n } }
logic fn b() -> @(sum(3) === 6) { prove!(sum(3) === 6) by compute }      // accepted
```

Nothing wrong is proved: the kernel checks either one. But a proof can depend on
a body that its author did not open, so a change to that body can break it.

## Cause

`Definition::opaque_body` is set for a fn without a measure. A fn with one is
defined by `f.body` and `f.fuel`, which are not opaque.

## Required behavior

One rule for both. Either `compute` opens no logic fn, or, which is more useful,
it evaluates those that the proof names. Programs and tests that evaluate a
measured fn this way would then name it, `source-runs/logic-fns-in-a-cycle.prvb`
among them.

## Log

### 2026-12-26
Found while building RFC 0127. The behavior is older than that RFC.
