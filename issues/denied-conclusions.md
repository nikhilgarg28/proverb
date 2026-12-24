# Does a denied conclusion deny the premise?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-24, accepting RFC 0119
- **Blocks:** nothing
- **Rules:** `logic.hole.fact`

## Question

When a hole knows `p ==> q` and `!q`, should it also know `!p`, as
[RFC 0119](../design/rfcs/0119-a-denied-conclusion-denies-the-premise.md)
proposes?

## Options

1. Yes, and read the negation of `||`, `&&` and a comparison by form as well.
   Recommended.
2. Yes, for `p ==> q` with the fact `!q` only.
3. No. The programmer states `!p` as a step of its own.

## Log

### 2026-12-24, raised

Found while making proof search faster (PR #590): `_` proves `!(x < 7)` from
`r <==> x < 7` and `!r`, but not `x >= 7`.

### 2026-12-24, the owner on `p ==> q` with `!q`

Asked "when it knows `p ==> q` and `!q`, should it also know `!p`?", with yes
recommended, the owner answered "Yep sure" at 02:55Z in the project thread
"Brainstorm compiler verification".

### 2026-12-24, the owner on reading it by form

A trial showed that a helper such as `outside(i, lo, hi)` also needs `!(a || b)`,
`!(a && b)` and opposite comparisons, and that what one fact gives must be known to
the next. Asked "Should the rule cover these too?", with option 1 recommended, the
owner answered "Sure" at 03:28Z. That is option 1, and RFC 0119 is accepted with it.
