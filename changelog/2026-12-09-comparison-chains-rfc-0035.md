# Comparison chains (RFC 0035)

2026-12-09

- Comparisons chain in one direction: `0 <= i < n` is `0 <= i && i < n`,
  `a == b == c` is `a == b && b == c`. A chain holds `<`, `<=` and `==`,
  or `>`, `>=` and `==` (`===` as `==`); `!=` and `!==` never chain, and
  a mixed direction is an error.
- Each operand is evaluated at most once, left to right, stopping at the
  first false link; a middle place is borrowed until its second link.
- The owner accepted the RFC on PR #141 (2026-12-09).
