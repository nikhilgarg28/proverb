# A rewrite takes its proof after `by` (RFC 0086, accepted, being built)

2026-12-19

- `rewrite t => u by p;` replaces `rewrite t => u using p;`, so `by`
  always introduces a proof and `using` always enters a scope
  (`logic.rewrite`, `logic.rewrite.by`, `syntax.stmt`). The proof has the
  form of `e by p` (`ops.by`): a postfix proof, `_`, `compute` or
  `linear`. A `by` after the right side is the rewrite's, even when the
  right side ends in a `prove!`, a quantifier or a closure.
- `rewrite .. using p;` is a syntax error, P0017 (a spelling Proverb no longer has), whose fix-it writes `by`.
  There is no period in which both are accepted.
