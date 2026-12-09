# Logical `matches!` and named arms of any shape

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0039; `matches!` in the parser, type checking and elaboration; named arms with `_`, `..`, ranges or alternatives
- **Rules:** `logic.matches`, `ops.match.named`, `builtin.syntax`, `syntax.expr.builtin`

## Scope

Named arms (`h: p =>`, RFC 0029) prove `s == p`, which cannot be written
when `p` has a part it does not name. The owner suggested a logical
`matches!` to state such facts. [RFC 0039](../design/rfcs/0039-logical-matches.md)
proposes it.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | What is `matches!(e, p)`? | (a) a logical form, the match `match e { p => true, _ => false }`, with an optional guard `if c` over `p`'s bindings; (b) the same without guards | (a) |
| M2 | What does a named arm prove? | (a) `s === p` when `p` names every part, else `matches!(s, q if x === y ..)`, binding each of its names; (b) always `matches!(s, p)`, names not tied; (c) keep RFC 0029 (`s == p`, no `_`/`..`/ranges/alternatives) | (a) |
| M3 | Is `matches!` allowed in run-time code? | (a) not in this RFC: an error suggesting `if let`; (b) yes, a `bool` as in Rust | (a) |
| M4 | Fully named arms: `===` or `==`? | (a) `===`, sameness, which a case gives; (b) `==`, as RFC 0029 wrote, which needs an equivalence lemma per type | (a) |

## Log

### 2026-12-09

Raised with RFC 0039, after the first build of named arms (PR #146)
covered only patterns that name every part, and after the owner suggested
a logical `matches!`.
