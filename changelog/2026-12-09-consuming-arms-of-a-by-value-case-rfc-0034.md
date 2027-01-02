# Consuming arms of a by-value `case` (RFC 0034)

2026-12-09

- A by-value Core `case` arm written with a binder list moves the
  scrutinee, even an empty one (`V() =>`); `V =>` leaves it. A moving arm
  takes the payload's permissions into `L`.
- Elaboration drops a non-plain enum with a `case` whose every arm has a
  binder list. A one-path move in a source `match` stays rejected
  (`values.open.join`).
- The owner accepted the RFC on PR #139 (2026-12-09).
