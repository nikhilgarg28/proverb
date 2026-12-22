# `foundation` holds the basics it needs (the marker traits, `Option`, and the logical basics such as `Nat`, `List` and `Snap`), and `std` re-exports them, as Rust's `core` and `std` do; every `std::` path keeps working. The move is made after #270 lands

- **Aliases:** —
- **Date (UTC):** 2026-12-19 02:25Z
- **Rules or area:** packages, `mod.prelude`
- **Source:** project thread "Build the sequential machine model up to Heap" (card)
- **Serves:** —
- **Recorded in:** RFC 0082 step 1c; RFC 0085
- **Audit:** —
