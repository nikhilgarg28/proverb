# Generic scope dispatch and cleanup

- **Kind:** task
- **Status:** open
- **Rules:** `ops.using`, `ops.using.binding`, `ops.using.group`, `ops.using.needs`, `ops.using.storage`, `core.check.enter`, `core.check.enter.token`, `elab.hold`, `life.lend`

## Goal

Build the checked `Scope` protocol through ordinary generic calls, beginning
with a user-defined scope whose entry and exit both have observable effects.
The design is RFC 0015. General permission contracts in RFC 0003 are the
prerequisite. The [explicit borrow-mode design](scope-hook-receiver-mode.md)
supplies the receiver mode for generic dispatch. This supersedes the
per-type bridge in PR #35 and the mutable-only design in PR #58 when the
replacement is accepted.

## Acceptance

1. Specify the grammar for mode declarations, references and annotations
   in signatures. Model abstract borrow checking in Lean first, then add
   parsing and resolution, Rust signature and ownership checking, and
   elaboration into independently validated Core. Retain mode identity
   through associated substitution and exact implementation signature
   checking. Check forwarding of the same mode, rejection of writes
   without exclusive evidence, and place overlap and restoration across
   calls. Compare Rust and Lean frontend and Core checks.
2. Add the independent Lean checking rules for scope identity, entry and
   cleanup call contracts, and token pinning. Check wrong-implementation
   exit, missing path-local authority, conflicting borrows, a moved token,
   and early exits while entering a group. Check an exit using the wrong
   same-typed token from another hold and an omitted need with the same
   type as the reserved token. Then implement Rust Core admission.
3. Parse and elaborate the optional binding and body forms and grouped
   scope operands. Preserve block result evaluation, mode and overlap
   diagnostics, lexical key scope, and reverse cleanup.
4. Execute a user-defined scope with calls that use the same authority the
   body borrows between them. Exercise missing exit authority and test
   zero-sized results whose entry and exit still have effects. Check the
   actual event order for fully entered groups and for early transfer
   during later operand evaluation.
5. Migrate standard `Lend` and `LendMut` dispatch and retain the approved
   trust marking, fresh lifetime semantics, and mutable binding rules.
   Check shared and mutable references and reborrowed subplaces. Follow
   the [hook receiver decision](scope-hook-receiver-mode.md).
6. Run one generic wrapper with both a shared scope and an exclusive lender
   through development dictionaries and release specialization. Reject a
   shared alias of the exclusive lender and verify the exact receiver
   place is restored after exit. A fixed mode can specialize to the
   existing passing convention. Measure the compile-time impact and any
   development ABI adapters.
7. Compare Rust Core and the independent model, then run source fixtures
   and the C, Cranelift and LLVM matrix in development and release. Track
   `?` that crosses scopes with RFC 0002. Variadic authority, value-returning
   exits, and broader benchmark collection have separate scope.

## Log

### 2026-12-06, scope reconciliation

The owner chose `using expr [as pattern]`, grouping scopes by their written
places, independent shared and mutable associated needs, and ordinary
fungible lookup at each hook. Implicit unit entries are supplied by the
call. A nonempty mutable tuple needs one actual tuple place. Carry forward
E8 and E9 from #35 and the call-scoped authority from #58. Generic Core has
landed, so the per-type bridge and reference-checker merge gate are obsolete.

### 2026-12-06, explicit borrow modes added to the plan

The owner agreed to support explicit borrow modes in the grammar and
asked to plan the full pipeline work. The first client is the associated
receiver mode on `Scope`. Keep independent `Needs` and `NeedsMut` entries
for hooks requiring both forms of authority.
