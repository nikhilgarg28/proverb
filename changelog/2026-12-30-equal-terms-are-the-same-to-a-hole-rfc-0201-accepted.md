# Equal terms are the same to a hole (RFC 0201, accepted)

2026-12-30

- Where the facts make two terms equal, `_` treats them as the same term everywhere: from `i === j` and `v[i] < 7`
  it proves `v[j] < 7` (`logic.hole.equal`). Definitions stay closed, and `forall` facts are left alone.
