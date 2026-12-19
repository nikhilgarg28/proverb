# Proof search gets four built-in reading rules from the equivalence laws: at exact types a fact `a == b` gives `a === b` and `!(a === b)` gives `!(a == b)`; at `Equiv` types a goal `a == b` follows from `a === b` and a fact `!(a == b)` gives `!(a === b)`; each applied once

- **Aliases:** —
- **Date (UTC):** 2026-12-19 02:01Z
- **Rules or area:** `logic.hole.exact` (RFC 0083, D3)
- **Source:** project thread "Write RFC for ExactEquiv trait" (card)
- **Serves:** P1
- **Recorded in:** RFC 0083 (PR #291), issues/exact-equivalence.md
- **Audit:** —
