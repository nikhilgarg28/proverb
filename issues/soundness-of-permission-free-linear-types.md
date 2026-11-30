# Soundness says nothing about a linear type that holds no permission

- **Kind:** soundness
- **Status:** open
- **Rules:** `core.sound.statement`

## Question

Soundness says nothing about a linear type that holds no permission.
`core.sound.statement` speaks of stuck states and of the ledger. A
`!Discard` struct with no permission in it (a ticket, a protocol state)
appears in neither: duplicating or dropping one reaches no stuck state and
changes no token. The checker does reject both. Of the randomly generated
programs that the checker rejected, only about a quarter reach a stuck state when run
anyway; most of the rest are leaks and reuses of such values. Either the theorem
gains a clause for them (each linear value is consumed exactly once along
every path that returns), or the text says their linearity is a checked
discipline outside the theorem.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 4).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.
