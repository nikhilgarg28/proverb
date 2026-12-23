# What `?` proves, stated by each type

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0098; merging the build of `try` and `?` (PR #440)
- **Rules:** `ops.try.fact`, `ops.try.trait`, `ops.try.laws`, `ops.try.standard`

## Question

Should Proverb accept
[RFC 0098](../design/rfcs/0098-try-laws-each-type-states.md), which writes out
the form of `Try` the owner chose?

| Form | `Option` learns `input === Some(x)` | An error code | A type with two successes | Generic code: wrap, then `?`, gives the value back |
|---|---|---|---|---|
| Each type states it (**chosen**) | directly | learns its sign | fits | only for a known type |
| Say how to rebuild the value | directly | fits, sign not learned | cannot implement `Try` | only for a known type |
| Rebuild, plus a proof per type that the two outcomes differ | directly | cannot implement `Try` | cannot implement `Try` | yes |
| `view`, as RFC 0002 has it | through a lemma | cannot implement `Try` | fits | yes |

## Log

### 2026-12-23, form chosen

The owner asked for `try` to be useful beyond `Option` and `Result`, and
chose the first row in the project thread "Build try blocks and `?`". What is
open is whether the RFC's text and rules say it as meant.
