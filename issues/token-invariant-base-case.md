# The invariant on tokens needs a base case

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C2 decision in the core-semantics review on 2026-11-30
- **Rules:** `perm.invariant`, `perm.resource`

## Question

The invariant on tokens needs a base case. `perm.invariant` says the
join of all tokens at a location is valid. With no tokens the join is
`empty`, and `valid(empty)` is not one of the laws of `Resource`. The model
states the invariant over locations that have at least one token. The
alternative is a fifth law. (It follows from the other four whenever any
valid value exists.)

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 3).

## Decision

Add `valid_empty() -> @(valid(empty()))` as the fifth law of `Resource`.
Keep the invariant over every location, including those with no tokens.
The accepted record is [resource-empty](../design/resource-empty.md).
Empty ownership is distinct from uninitialized storage; preparing a
resource value before creating its token remains allowed.

The specification records the decision. Model, compiler and example
updates are tracked by [core-semantics-reconciliation](core-semantics-reconciliation.md)
and will be completed together at the end of the core section.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-11-30, owner, core-semantics review (C2)

The owner accepted the explicit empty-validity law after confirming that
it does not prevent preparing or modifying a logical resource value
before creating a token. The owner requested batching the related Lean,
Rust and litmus changes at the end of the section so the decision review
can continue without implementation delays.
