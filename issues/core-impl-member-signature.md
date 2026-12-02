# How the core checks an implementation's member against its trait

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's G2 exact-signature decision on 2026-12-02, recorded in core-generics-choices.md; specification and implementation reconciliation remain pending
- **Rules:** `core.check.trait`, `gen.trait.contract`, `gen.trait.default.contract`

## Decision

A source implementation method and the function named for it in the core
have exactly the trait member's signature, after substituting `Self` and
associated types and consistently renaming parameters. Parameter/result
types, borrowing modes, generic bounds, `needs` and `gives` must match.
The implementation's body must prove the declared trait contract.

The trait method exposes this contract through both generic and concrete
calls. A body may prove more internally; an implementation that wants to
publish a stronger guarantee or weaker requirement uses a separate ordinary
method. For example, the trait method may promise `r < 10` and return seven,
while an ordinary method separately promises `r === 7`.

The owner chose a stricter source rule than either original proposal:
there is no automatically generated contract adapter for a differing source
signature and no dedicated core refinement check. This does not settle the
separate runtime representation or calling convention of dictionaries.

[Generic-core decision G2](core-generics-choices.md) is the cross-record.
Closing this question records the owner's decision; the specification,
draft RFC, std declarations, Rust/Lean checks and examples still need their
section-end reconciliation.

## Log


### 2026-12-01, core revision

Raised with [design/core-contents.md](../design/core-contents.md), which
keeps interfaces abstract in the core.

### 2026-12-02, owner decides G2 during generic-core discussion

The original alternatives were a generated adapter with the trait's exact
signature, or a core check that the implementation contract refined the
trait's. The owner instead required exact matching at the source as well:
no stronger or weaker trait-method contract is exposed by an implementation.
Separate ordinary methods may publish other contracts. Recorded and closed
by G2; implementation and specification changes are deferred with the rest
of the section.
