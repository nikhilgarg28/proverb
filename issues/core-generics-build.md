# Generic declarations in the model and compiler

- **Kind:** task
- **Status:** open
- **Termination choice:** size-change analysis accepted in generic-termination-criterion.md; implementation and validation pending
- **Rules:** `core.check.generic`, `core.check.instance`, `core.check.impl`, `core.ty.assoc`, `core.check.impl.founded`, `gen.recursion`, `gen.assoc.discard`, `types.param.copy`, `elab.specialize`, `elab.dictionary`

## Goal and verification

Implement the accepted G1-G11 and G7a milestone in
[core-generics-reconciliation](core-generics-reconciliation.md), whose full
pipeline, coverage, performance and completion contract is authoritative
for this task. RFC 0007 reconciles the old PR #44 proposal. Generic source
must prove its contracts and execute through both profiles and backends.

Include logical members, laws, contracts, default bodies, development
dictionaries, release specialization and declared Copy/Discard behavior.
Exact source signatures replace contract refinement/adapters. Preserve all
index relationships and checked equality evidence before erasure, runtime
intrinsic identity, and independent frontend/core checking. No change to
Try, Scope or assurance semantics is implied. Const generics and derive
generation are explicit later build follow-ups; no other G1 requirement is
silently excluded. This task remains open until that contract is fulfilled.

## Log

### 2026-12-01, RFC 0001 drafted

Raised with [RFC 0001](../design/rfcs/0001-generic-declarations-in-the-core.md).
No work starts until the owner has decided it.

### 2026-12-02, review of PR #44

Widened to the whole pipeline and to trusted runtime bindings, with a
statement of when it is done.

### 2026-12-02, accepted decision reconciliation

Replaced the superseded runtime-only, always-specialize scope with the
owner's full milestone. The historical RFC 0001 link above names the old
PR #44 draft; the current record is RFC 0007. Reconciliation is not complete.
