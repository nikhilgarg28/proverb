# What a loop's exits prove

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0040; named loop conditions and loop `gives` in the parser, type checking and elaboration
- **Rules:** `ops.loop.named`, `ops.loop.gives`, `logic.facts.loop-exit`, `syntax.expr`

## Scope

After a loop that a `break` leaves, nothing about its exits is known
except through kept bindings (`logic.facts.loop-exit`). The owner asked
for a way to know after a loop that its condition ended, breaks included,
with every proof explicitly capturable.
[RFC 0040](../design/rfcs/0040-loop-exits.md) proposes it.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| L1 | How is a fact after a loop with breaks stated? | (a) a loop `gives(h: @Q)`, proved at every exit, `h` after the loop; (b) `while h: c` gives `@(!C \|\| P1 \|\| ..)` from `break # (pi)`; (c) kept bindings only, as today | (a) |
| L2 | Does `while h: c` name the condition? | (a) yes: `@C` in the body, `@!C` after a loop no `break` leaves, out of scope otherwise; (b) in the body only | (a) |
| L3 | How does a `break` pass proofs? | (a) `break # (p)` / `break e # (p)`, as `return e # (p)`; holes otherwise; (b) holes only | (a) |
| L4 | Which loops take `gives`? | (a) `while`, `while let`, `for` and `loop`; (b) `while` only | (a) |
| L5 | May a loop's `gives` hold permissions? | (a) not in this RFC: proofs only; permissions stay kept bindings; (b) yes, each exit passing them by exact type | (a) |

## Log

### 2026-12-09

Raised with RFC 0040 at the owner's request.
