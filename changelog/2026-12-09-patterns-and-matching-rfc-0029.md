# Patterns and matching (RFC 0029)

2026-12-09

- Chapter 31 states the patterns (or, ranges, slices, `n @ pattern`,
  constants), the order arms are tried, exhaustiveness, what each arm
  knows, `if let` with let chains, `let .. else` and `while let`.
- Named branches: `if h: c` gives `h` a proof of `c` in its branch and of
  `!c` in later branches; `h: pat =>` proves the scrutinee equals the
  pattern.
- The owner accepted the RFC on PR #136 (2026-12-09).
