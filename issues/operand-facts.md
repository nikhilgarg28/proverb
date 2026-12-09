# Naming the fact of the left operand of `&&` and `||`

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0042; explicit proofs in the right operand of `&&`, `||` and `==>`
- **Rules:** `logic.facts.flow`, `logic.facts.flow.named`

## Scope

The owner confirmed `logic.facts.flow` (Dafny's rule) for proof search.
The fact it gives has no name, so a user cannot pass it explicitly.
[RFC 0042](../design/rfcs/0042-operand-facts.md) proposes `(h: c)`.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| F1 | How is the left operand's fact named? | (a) `(h: c) && d`, parentheses required, the name before the condition as in `if h: c`; (b) `c &&[h] d`; (c) no syntax: `prove!(c)` or `if h: c { d } else { false }` | (a) |
| F2 | Where is the name in scope? | (a) every later operand of the same chain of `&&` (or `||`), not across other operators, not after the expression; (b) the immediate right operand only | (a) |
| F3 | Does `==>` take a named left operand? | (a) yes, `(h: c) ==> d` binds `h: @c` in `d`; (b) no, `==>` stays unnamed | (a) |

## Log

### 2026-12-09, RFC 0042

The owner chose the Dafny rule for search (left of `&&` known in the
right, `!a` for `||`, `==>` unchanged). The coordinator relayed his
standing principle that the fact must be nameable. Raised with RFC 0042.
