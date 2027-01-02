# Partial moves at branches and exits (RFC 0237, accepted)

2027-01-01

- At a branch, loop exit or `try` exit, a path that still owns a field
  consumed on another path drops it before the merge. Remaining siblings
  stay available. Linear fields still require explicit use (`values.open.join`).
- Core checks the common shape at each exit. Entry and back edges retain
  the loop head rule (`core.check.join`, `core.check.loop`).
