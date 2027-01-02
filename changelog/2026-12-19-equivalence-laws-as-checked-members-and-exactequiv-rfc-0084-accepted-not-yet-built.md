# Equivalence laws as checked members, and `ExactEquiv` (RFC 0084, accepted, not yet built)

2026-12-19

- `PartialEquiv` gains `symm` and `trans`, and `Equiv` gains `refl`: logic
  members whose bodies the kernel checks, replacing the check of a
  relation's form and std's exemption from it (`gen.std.logical.laws`,
  `gen.std.logical.refl`).
- `std::logical::ExactEquiv: Equiv` states `a == b` gives `a === b`
  (`gen.std.exact-equiv`), with the helper `exact(h)`; std implements it for
  every exact std relation, never floats; derives write it
  (`gen.derive.exact-equiv`).
- Proof search reads these laws through six one-step rules
  (`logic.hole.laws`), and a catch-all arm knows the earlier arms missed
  (`logic.match.rest`).
