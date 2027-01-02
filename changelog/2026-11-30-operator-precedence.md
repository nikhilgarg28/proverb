# Operator precedence

2026-11-30

- Operators bind and group as a table in chapter 6 says: Rust's order,
  with `===` and `!==` among the comparisons, and `==>`, grouping to the
  right, and `<==>` below `||`. Comparisons do not chain, and neither do
  ranges. Before, the specification gave no precedence; the parser's
  table was the only statement of it. (`ops.precedence`,
  `ops.precedence.chain`)
