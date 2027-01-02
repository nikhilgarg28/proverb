# `unreachable` in logical code (RFC 0055)

2026-12-13

- `logic.unreachable.logic` is no longer provisional: in logical code,
  `unreachable(p)` is the empty match on `p` at the expected type, and its
  argument may be a hole that the facts in scope fill with a proof of
  `False`. The owner accepted the RFC on 2026-12-13.
