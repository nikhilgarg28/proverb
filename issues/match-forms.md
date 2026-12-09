# Patterns and matching for the end-to-end subset

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0029; or-patterns, ranges, slice patterns, `if let`, `let .. else` and `while let` in the subset; the match compiler in elaboration
- **Rules:** `values.match.modes`, `values.match.move`, `logic.match.refine`, `logic.prop.match`

## Scope

The owner put every match form in the end-to-end subset except binding a
value while testing it ([match-binding-spelling](match-binding-spelling.md)).
The specification has no rule for which patterns exist, for the order in
which arms are tried, for exhaustiveness, or for what an arm knows about
the arms before it. [RFC 0029](../design/rfcs/0029-patterns-and-matching.md)
states all of them and adds the new forms.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | Can a slice pattern bind its middle, as Rust's `[first, rest @ .., last]`? | (a) not yet: `..` binds nothing until match-binding-spelling is decided; (b) a spelling of its own now, such as `..rest` | (a) |
| M2 | Which range patterns? | (a) `a..=b`, `a..b`, `a..`, `..=b` and `..b`; (b) only `a..=b` | (a) |
| M3 | An arm no value reaches | (a) an error; (b) allowed | (a) |
| M4 | `if let P = e && c` (let chains) | (a) not now; (b) in the subset | (a) |
| M5 | Does an arm know that the arms before it did not match? | (a) yes, each earlier arm's test, with its guard, is known false; (b) only its own pattern | (a) |

## Log

### 2026-12-09

Raised with RFC 0029. M1 to M5 are recommendations for the owner.
