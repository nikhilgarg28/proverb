# `PartialEquiv`'s laws are Lean's two members, `symm(a, b, h: @(a == b)) -> @(b == a)` and `trans(a, b, c, h1: @(a == b), h2: @(b == c)) -> @(a == c)`, with no default bodies: every implementation writes them, and derives write them for derived relations

- **Aliases:** —
- **Date (UTC):** 2026-12-19 03:08Z
- **Rules or area:** `gen.std.logical.laws` (RFC 0083, E1 and E2)
- **Source:** project thread "Write RFC for ExactEquiv trait" (card)
- **Serves:** P1
- **Recorded in:** RFC 0083 (PR #291), issues/exact-equivalence.md
- **Audit:** —
