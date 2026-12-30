# Open a `Prop` fn whose recursive call needs the left side of `&&` for its measure

- **Kind:** task
- **Status:** open
- **Blocks:** nothing
- **Rules:** `logic.unfold.application`, `logic.decide.fn`

## Goal

The left side of `&&` is a fact on its right, also for the proof that a measure
is smaller. A `Prop` fn may use it, but then it has no equation with its body:

```proverb
#[decreases(n)]
logic fn small(n: Nat) -> Prop { 0 < n && small(n - 1) }                  // accepted

logic fn opens(n: Nat) -> @(small(n) === unfold!(small(n))) { _ }         // P0312 today
```

With `#[decidable]` the fn is refused (P0300), because the proof that its decider
decides it uses that equation. The same body in a `bool` fn works, and so does an
`if` in place of the `&&`:

```proverb
logic fn small(n: Nat) -> Prop { if decide!(0 < n) { small(n - 1) } else { false === true } }
```

## Cause

Core states the body as `0 < n && (forall |h: @(0 < n)| small(n - 1))`, where the
call's proof uses `h`. The equation is proved by congruence through the body, for
two recursions that agree at every call. Under `h` that gives two propositions,
equal for each `h`. That the two `forall`s are then equal needs extensionality of
propositions, which Core does not have.

## Required behavior

`unfold!` opens such a fn, and `#[decidable]` decides it. Two ways to look at:

- give a `Prop` fn the equivalence `f(xs) <==> body` where it has no equation. The
  decider needs no more than that;
- state the call's proof outside the `forall`, where the left side has a decider.

An assumption added to Core would be the owner's decision.

## Verification

The two programs above, accepted, and a call whose measure the left side does not
make smaller, rejected.

## Log

- 2026-12-25: found while the equation learned to pass the right side of `&&`, `||`
  and `==>`.
