# `matches!`, and named arms of any shape ([RFC 0039](../design/rfcs/0039-logical-matches.md))

2026-12-09

- `matches!(e, p)` and `matches!(e, p if c)`: a proposition in logic, a
  `bool` at run time (`logic.matches`, `ops.matches`). As a condition the
  run-time form makes the proposition known.
- A proof of `matches!` is used through its meaning, a logical `match`:
  excluded arms close with `unreachable(_)`, the selected arm knows its
  guard (`logic.matches.use`). Arms of a match on a run-time place see
  their facts refined (`logic.match.refine`); a hole takes a goal at `v`
  for a known `x === v` with `v` closed or constructor-headed
  (`logic.hole`).
- Named arms may hold `_`, `..`, `@`, ranges and alternatives, proving a
  `matches!` with each name tied; a fully named arm proves `s === p`
  (was `s == p`) (`ops.match.named`). Every arm knows its proposition
  (`ops.match.facts`).
