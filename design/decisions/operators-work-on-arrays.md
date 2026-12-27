# Operators such as `a + b` work on whole arrays through std's traits, and `a == b` compares whole arrays

- **Aliases:** —
- **Date (UTC):** 2026-12-27 00:16Z, 00:35Z
- **Rules or area:** `lanes.ops` (proposed)
- **Source:** the owner, in the thread on native SIMD types: "Yes, we can definitely support ops for arrays and compiler can try to map them to simd on its own?", and "yep" to array operators written with loops across lanes, `==` for whole arrays and `lanes::eq` lane by lane
- **Serves:** —
- **Recorded in:** RFC 0167 (draft); [lanes](../../issues/lanes.md)
- **Audit:** —
