# A denied conclusion denies the premise (RFC 0119, accepted, being built)

2026-12-24

- From `p ==> q` and `!q`, a hole knows `!p` (`logic.hole.fact`). It reads the
  negation of `||`, `&&`, `==>` and a comparison by form as well, so after
  `if outside(i, lo, hi) { return; }` it knows `i < hi`. Before, each such step had
  to be stated.
