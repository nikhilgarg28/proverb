# `x & y` is at most each operand (RFC 0156, accepted, built)

2026-12-26

- An unsigned `r = x & y` gives the one fact `r <= x && r <= y` (`ops.result-facts`), so `xs[h & 15]` is
  proved for an array of 16.
