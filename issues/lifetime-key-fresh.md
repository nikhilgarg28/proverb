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

The key is a logical result of `enter`, and every logical result of a call
is a fresh variable about which only the callee's `gives` block is known
(`core.check.call`, `core.check.enter`). An earlier pass through the same
statement gives a different variable.
