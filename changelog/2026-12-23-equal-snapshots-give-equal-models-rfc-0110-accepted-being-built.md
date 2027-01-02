# Equal snapshots give equal models (RFC 0110, accepted, being built)

2026-12-23

- From `snap!(a) === snap!(b)`, a hole knows `a === b` (`logic.hole.fact`).
  Before, it needed `rewrite snap!(a) => snap!(b);` or `congr`.
