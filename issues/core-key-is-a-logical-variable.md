# A key has no name in the surface language but needs one in the core

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's adoption of PR #27's scope design in the C12 review on 2026-12-01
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

## Decision

The key is an explicit logical result of core `enter`, bound to a logical
variable like other logical call results. Types inside the scope may name
that variable, including `Ref<k, T>`. Elaboration supplies the binding even
when the source omits the name; the surface may explicitly bind it with
`using (k, name) = e`, as `ops.using.key` already permits.

This is the C13 consequence of the accepted C12 scope design, not a
lifetime-specific core naming mechanism. It introduces no runtime key
storage and does not itself prove that different keys have distinct
values; semantic freshness is recorded separately in
[lifetime-key-fresh](lifetime-key-fresh.md). Reconcile the pipeline through
[core-semantics-reconciliation](core-semantics-reconciliation.md).

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, core revision

Decided: the key is a logical result of the `enter` statement, bound to a
name as every logical result of a call is (`core.check.enter`), so a type
that mentions it can be written in the core.

### 2026-12-01, owner, C13 consequence of the accepted scope design

The owner adopted the reviewed PR #27 scope design, whose `enter` binds
the logical key explicitly. Record this already-settled consequence with
C12. The original question's claim that the surface cannot name the key
predates the current `using (k, name)` rule. Implementation and validation
remain deferred.
