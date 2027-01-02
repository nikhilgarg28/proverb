# Binding the success proof of `?` (RFC 0002)

2026-12-18

- A let names only the outermost operation's contract results.
  `let x # known = f()?;` binds the continuing proof from `Try::branch`.
  Bind `f()` separately to name its results too (`fn.contract.explicit`,
  `ops.try.fact`).
