# Proof slots on proved operations ([RFC 0036](../design/rfcs/0036-proof-slots.md))

2026-12-09

- Accepted, not yet in force: every Core primitive operation that has an
  obligation (integer arithmetic, negation, shifts, division, narrowing
  `as`, array and slice indexing and ranges) and `prove!` can be given its
  proof explicitly with `e by p`. Without `by` the obligation is found in
  scope, as before. `by` ends an expression; anything after it is P0021.
  `by` where nothing is owed, or on a library member, is P0323; a proof
  whose operands are calls is P0324.
