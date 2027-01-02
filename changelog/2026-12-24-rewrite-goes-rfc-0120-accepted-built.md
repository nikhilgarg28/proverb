# `rewrite` goes (RFC 0120, accepted, built)

2026-12-24

- `rewrite t => u;` is no longer a statement. Equals are replaced where a proof asks for
  it, by a step of a strategy: `open`, `learn`, `substitute`, `simplify` or `search`
  (`logic.eq.replace`). A value takes another type by `t by h`.
- `logic.rewrite`, `logic.rewrite.by`, `logic.rewrite.compare` and
  `logic.rewrite.limits` are removed, and RFC 0086 is superseded.
- `rewrite` is a reserved word, and P0017 says what to write (`syntax.lex.rewrite`).
- `unfold!` stays, usable anywhere.
