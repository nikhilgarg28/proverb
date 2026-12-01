# A lifetime's key must be new at every entry

- **Kind:** soundness
- **Status:** closed
- **Closed by:** the accepted record [design/core-contents.md](../design/core-contents.md)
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
