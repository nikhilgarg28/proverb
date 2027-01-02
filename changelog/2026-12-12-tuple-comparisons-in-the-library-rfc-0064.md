# Tuple comparisons in the library (RFC 0064)

2026-12-12

- The standard library implements `PartialEq`, `Eq`, `PartialOrd` and `Ord`
  for `()` and for tuples of 1 to 12 components, with the model relations
  they require; nothing is generated at build time. Longer tuples have no
  comparisons. Amends RFC 0005 T1-T2 (`gen.std.tuple-impl`,
  `gen.std.equality`, `gen.std.ordering`).
