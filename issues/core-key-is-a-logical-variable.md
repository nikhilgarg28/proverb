# A key has no name in the surface language but needs one in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the accepted record [design/core-contents.md](../design/core-contents.md)
- **Rules:** `ops.using.key`

## Question

A key has no name in the surface language but needs one in the
core. In the surface, `ops.using.key` leaves the key unnamed. In the core
every logical value is an explicit variable, so `var r2: Ref<k, T>` can be
written there. The model generates keys and so cannot write that type; a
local declared with type `_` takes the type of its first value instead.
The core chapter should say that `lend` binds the key as a logical
variable, which is what makes such a declaration possible. Functions
generic in a lifetime are modelled: the lifetime parameter is bound by
matching the type of a reference passed.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 13).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, core revision

Decided: the key is a logical result of the `enter` statement, bound to a
name as every logical result of a call is (`core.check.enter`), so a type
that mentions it can be written in the core.
