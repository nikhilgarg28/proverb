# `rewrite` keeps needing `===` or `<==>`; std adds `std::logical::exact(h)` to turn `h: @(a == b)` at an exact type into `@(a === b)`

- **Aliases:** —
- **Date (UTC):** 2026-12-19 02:02Z
- **Rules or area:** `gen.std.exact-equiv.helper`, `logic.rewrite` (RFC 0084, D4)
- **Source:** project thread "Write RFC for ExactEquiv trait" (card)
- **Serves:** P1
- **Recorded in:** RFC 0084 (PR #291), issues/exact-equivalence.md
- **Audit:** —
- **Superseded by:** [rewrite-is-removed](rewrite-is-removed.md) (what it says of `rewrite`; `exact(h)` stays)
