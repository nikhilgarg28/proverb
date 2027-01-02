# `decide!` works as in Lean (RFC 0113, accepted, not built)

2026-12-23

- Before, `decide!` took comparisons of numbers and `bool`s and their
  connectives. It now takes every proposition with a decider: `===` at a type
  that derives `DecidableEq`, a logic fn marked `#[decidable]`, `match`,
  `matches!`, `if` and a `forall` over a bounded `Nat` (`logic.decide.forms`).
- A branch of `if decide!(P)` knows `P` or `!P` for each of them
  (`logic.decide.facts`).
- `classical!(P)` splits on a proposition that has no decider. It never
  computes, and rests on a new assumption, `assumed.classical`.
