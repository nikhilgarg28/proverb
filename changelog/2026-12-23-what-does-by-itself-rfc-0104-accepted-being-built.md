# What `_` does by itself (RFC 0104, accepted, being built)

2026-12-23

- `_` means `prove!(_) by check`. It takes only steps that need no input and that
  prove nothing twice (`logic.hole.principle`).
- It no longer proves a goal once in each case of a fact `p || q`, or of a fact that
  is an `if`. It uses such a fact where the other facts rule one side out
  (`logic.hole.ruled-out`). Otherwise write the two cases.
- It now proves `f(a) === f(b)` from `a === b`, `a === c` from `a === b` and
  `b === c`, and `p` from `decide!(p) === true`, and it reads an equation both ways
  (`logic.hole.goal`, `logic.hole.fact`).
