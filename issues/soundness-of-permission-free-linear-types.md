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

## Decision

C3 is accepted: include linear ownership in the soundness guarantee,
including `!Discard` values that contain no permissions. Ownership cannot
be duplicated. On normal exit, each linear obligation has been consumed
or transferred; returning a value or retaining it in a returned aggregate
transfers its obligation rather than destroying it. The guarantee does
not promise termination or cleanup after an abort.

The formal model may use proof-only bookkeeping; this decision requires
no runtime ownership bookkeeping. The specification, model, compiler and
litmus reconciliation is deferred to the end of the core section in
[core-semantics-reconciliation](core-semantics-reconciliation.md).
This soundness issue remains open until that work is complete.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C3)

The owner accepted adding linear ownership to the soundness guarantee,
with consumption or transfer on normal exit and no duplication. Record
the decision now; defer specification, Lean, Rust, litmus and validation
work until the end of the section, as requested for this review.
