# Facts of the left operands of `&&`, `||` and `==>`, and their names

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0042; explicit proofs in later operands of `&&`, `||` and `==>`
- **Rules:** `logic.facts.flow`, `logic.facts.flow.named`

## Scope

The owner confirmed `logic.facts.flow` (Dafny's rule) for proof search,
extended to `==>`, and asked that the fact be nameable.
[RFC 0042](../design/rfcs/0042-operand-facts.md) proposes `(h: c)`.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | How is an operand's fact named? | (a) `(h: c) && d`, parentheses required, the name before the condition as in `if h: c`; (b) `c &&[h] d`; (c) no syntax: `prove!(c)` or `if h: c { d } else { false }` | (a) |
| F2 | Where may a name go, and where is it in scope? | (a) any operand of a chain of one operator but the last, and any test link of an `if`/`while` but the last; in scope in the later operands; (b) the first operand only, in scope in the immediate right operand | (a) |
| F3 | Does `==>` give and name its left operand? | (a) yes: `logic.facts.flow` revised to cover `==>`, and `(h: c) ==> d` binds `h: @c`; (b) `==>` gives the fact but takes no name | (a) |
| F4 | May `(h: c) \|\| d` name an undecided proposition `c`? | (a) only a decided `c` (a run-time `bool`, a comparison, a proposition the logic decides), else an error; (b) any `c`, which makes the logic classical there | (a) |

## Log

### 2026-12-09, RFC 0042

The owner chose the Dafny rule for search: the left operand of `&&` is
known in the right, `!a` for `||`, and the same for `==>`. He asked
that the fact be nameable. Raised with RFC 0042.

### 2026-12-09, review

A fresh review found these problems, all fixed:
- `==>` was named but not covered by `logic.facts.flow`. That rule is now revised.
- A middle operand could not be named. Scope is now over the flattened chain.
- `let` link chains had no rule.
- The `||` proof needs `c` to be decided. This is now F4.
- Several placement cases had no rule: under `!`, extra parentheses, `_`, and the last operand.
- One fixture cited the wrong rule.
- One fixture duplicated `litmus/logic-facts/short-circuit-fact.accept.prvb`.
