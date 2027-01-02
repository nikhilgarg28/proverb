# Trials for RFC 0193

- `vouch.prvb`: the five traits (`Over`, `Sole`, `Still`, `SendOnly` under its
  trial name `Crosses`, `Exact`) with the implementations for the Heap and
  for `Counted`. Checks as a module of std with branch
  `claude/trait-parameter-proofs`.
- `keep-record-hit.patch`: the lemma in foundation that the Heap's proofs use.
- `trait-on-a-corp-p0907.prvb`: passes; kept only since a note names it.
- `exists-in-a-law-*.prvb`: refused with P0907 by PR 864 at 3fb1050a82, and
  checked by the branch above.
