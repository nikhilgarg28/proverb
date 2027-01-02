# Proofs are found by strategies (RFC 0101, accepted, being built)

2026-12-23

- A proof strategy is a `logic fn` from `Goal` to `Option<Proof>`, and
  `prove!(P) by s` runs it (`logic.prove.strategy`). `std::proof` has the steps to
  compose, `names!(..)` gives them the definitions and lemmas they may use, and the
  kernel checks the proof that comes back.
- `compute` and `linear` are strategies and no longer named procedures, so a
  parameter or fn of that name hides them (`logic.prove.procedure` is removed).
