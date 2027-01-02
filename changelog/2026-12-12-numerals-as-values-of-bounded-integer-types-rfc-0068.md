# Numerals as values of bounded integer types ([RFC 0068](../design/rfcs/0068-bounded-integer-numerals.md))

2026-12-12

- An unsuffixed numeral, or its negation, is a value of a bounded integer
  type (the snapshot of a fixed-width integer, such as `Nat32` for `u32`)
  where one is expected and the value is in range; out of range is an
  error, as for a run-time literal. Other arithmetic stays a mathematical
  integer, and bounded integer types gain no operators
  (`types.logical.snapshot.int`).
- Proof search knows that a bounded value equals such a numeral exactly
  when its mathematical value does.
