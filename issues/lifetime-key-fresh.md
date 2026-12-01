# A lifetime's key must be new at every entry

- **Kind:** soundness
- **Status:** open
- **Rules:** `ops.using.key`

## Question

A lifetime's key must be new at every entry. `ops.using.key` says
the key is local to the block. It must also differ from every key made
before, including by an earlier pass through the same statement in a loop.
Otherwise a reference from an ended lifetime could be read with the token
of a later one that happens to have the same key. The model takes the key
from its counter of fresh names. The rule should say "fresh".

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 12).

## Decision

Every dynamic entry into a lifetime scope creates a semantically fresh
lifetime, including each entry through the same statement in a loop. It
must not reuse an earlier lifetime's identity so that an old reference
could become usable with a new `Alive` token. This is a promise of the
trusted lifetime rule *New* and the lending `enter` declarations that rest
on it, recorded in the trust model and soundness obligations.

Fresh logical variable names alone do not establish distinct values:
different call results may be equal. The general core binds the result
and checks the declared contracts; it does not gain a lifetime-specific
freshness rule. Lifetime keys and tokens remain erased, without native
runtime counters or token tracking required by this decision.

This is the C14 consequence of the scope design the owner accepted after
reviewing PR #27's corrected freshness explanation. The decision is
settled; this soundness issue remains open until the specification, trust
obligations and affected implementations have been reconciled and
validated through
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, core revision

The key is a logical result of `enter`. That it differs from every key made
before, including on an earlier pass through the same statement, is the
promise of the rule *New*, on which the lending scopes' `enter` rests, for
each run of the call (`life.rules`). It is listed among the assumptions of
`trusted.lifetimes` and stated as a proof obligation in
`core.sound.trusted`. The core binding each call's results to new variables
does not give it: two variables may stand for equal values.

### 2026-12-01, owner, C14 consequence of the accepted scope design

The owner adopted the reviewed PR #27 scope design after its freshness
claim was corrected to rely on *New*, not different result names. Record
the semantic guarantee now and retain implementation verification as an
open soundness task; do not claim that review of the text proves it.
