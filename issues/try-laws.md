# What `?` proves, stated by each type

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-23, accepting RFC 0098 (PR #444)
- **Blocks:** merging the build of `try` and `?` (PR #440)
- **Rules:** `ops.try.fact`, `ops.try.trait`, `ops.try.laws`, `ops.try.standard`

## Question

Should Proverb accept
[RFC 0098](../design/rfcs/0098-try-laws-each-type-states.md), which writes out
the form of `Try` the owner chose?

The error code is a struct of one `i32`, negative for an error, whose
`Output` is that `i32`. The type with two successes is
`Load { Clean(u32), Stale(u32), Missing }`, whose `Output` is the `u32`. In
both, `from_output` accepts every value and returns.

| Form | `Option` learns `input === Some(x)` | The error code | Two successes | Code generic over any `Try`: wrapping a value, then `?`, gives it back |
|---|---|---|---|---|
| Each type states it (**chosen**) | directly | learns its sign | fits | not known |
| Say how to rebuild the value | directly | fits, sign not learned | does not fit | not known |
| Rebuild, plus a proof per type that different branches rebuild different values | directly | does not fit | does not fit | known |
| `view`, as RFC 0002 has it | through a lemma | does not fit | fits | known |

At a known type, all four let a program prove the last column when it is true.

## Log

### 2026-12-23, form chosen

The owner asked for `try` to be useful beyond `Option` and `Result`, and
chose the first row in the project thread "Build try blocks and `?`". What was
open is whether the RFC's text and rules say it as meant.

### 2026-12-23, accepted

The owner accepted RFC 0098 (PR #444) after an independent review of its text.
