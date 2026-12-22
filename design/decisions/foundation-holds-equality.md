# `PartialEq` and `Eq` move into `foundation` with their impls for `bool`, `char`, the integer types, `()`, tuples and `Option`, because `Option`'s model equivalence is bounded by `T: PartialEq`; `PartialOrd` and `Ord` stay in `std`

- **Aliases:** —
- **Date (UTC):** 2026-12-19 19:38Z
- **Rules or area:** `mod.foundation.basics`, `mod.coherence`
- **Source:** project thread "Build the sequential machine model up to Heap" (card)
- **Serves:** RFC 0085 Q1
- **Recorded in:** RFC 0085
- **Audit:** —
