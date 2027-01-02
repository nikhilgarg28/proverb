# Core does not end a value whose `drop` was skipped (RFC 0114, accepted)

2026-12-23

- An open place whose type implements `Drop` does not end, by `end` or at a
  `return` (`core.check.end`, `core.check.return`, `core.check.drop-def`).
  `values.open.owned` already said so for source programs, and Core's rules
  left it out.
- A `return` accepts the same open locals as `end` (`core.check.return`).
  It asked for "moved-out or plain", which the model never did.
