# Try blocks, lawful carriers and linear cleanup

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0002, 2026-12-14
- **Blocks:** adoption and implementation of RFC 0002
- **Rules:** `ops.try`, `ops.try.linear`, `ops.try.fact`, `ops.try.block`, `ops.try.target`, `ops.try.residual`, `ops.try.control`, `ops.try.trait`, `gen.assoc.discard`, `ops.try.laws`, `ops.try.standard`, `ops.try.cleanup`, `ops.try.join`, `elab.table`

## Question

Should Proverb adopt [RFC 0002](../design/rfcs/0002-try-blocks.md), its
proposed rules and paper examples?

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| T1: local propagation | `try { ... }`, automatic success wrapping and lexical `?` destinations; other exits retain their targets | Keep explicit matches/helpers; no local syntax |
| T2: carrier typing | Expected type from an annotation/signature, exact nominal Residual agreement, explicit conversion | Infer a family with a new generics mechanism or special-case std; that needs a separate decision |
| T3: lawful user protocol | A total pure snapshot view and checked contracts for branch/from_output/from_residual; linear Self and associated payloads allowed | Unchecked conventions weaken proofs; a closed Option/Result switch excludes user types |
| T4: live linear values | Check the scopes actually crossed; outer resources may survive a local exit, inner ones must be consumed/transferred | Preserve the blanket ban, losing the explicit-cleanup pattern |
| T5: joins and scopes | Keep existing join compatibility, pinned tokens, lifetime nonescape and ordered cleanup; no rollback or new drop flags | Infer conditional ownership or arbitrary deferred cleanup, a broader feature |
| T6: examples before parser support | Per-file `unparsed` reasons in RFC package fixtures, reported as pending and removed once parseable | New-syntax RFCs cannot pass artifact checks before their parser is implemented |

The owner accepted T1-T5 with the RFC on 2026-12-14; T6 is how the paper
examples stay checkable until the parser lands.

## Related work

[Generic-core decision G6](core-generics-choices.md) accepts the shared
associated-type class rule: Discard by default, explicit ?Discard to allow
linear instantiations, and Copy only when supported by a bound or known
type equality. Reconcile the generic part of `gen.assoc.discard` with that
decision during specification work. This does not accept the Try-specific
Self/associated-type declarations or any T1-T6 choice above; this issue
remains open.

[Cleanup on early exit](cleanup-on-early-exit.md) remains open for resources
created inside a fallible block and cleanup needing runtime arguments.
The proposal supplies a local destination, not general defer/errdefer.
The existing implemented-core/interface gap also remains an implementation
constraint; no specialization or trusted-body bypass is authorized here.

## Log

### 2026-12-01, RFC 0002

Raised at the owner's request for try blocks, a lawful Try interface,
user-defined carriers and linear cleanup. The RFC is design-only apart
from explicit paper-fixture validation in xtask. No semantic case or law
proof has been executed.

### 2026-12-02, generic-core G6 accepted independently

The owner accepted G6 A in the generic-core discussion. Cross-recorded the
common associated-type class semantics, without accepting RFC 0002's Try
protocol, carrier behavior or cleanup choices. No proposed rule or paper
example was changed here; reconciliation remains pending.

### 2026-12-13, syntax refresh

The RFC text and paper examples were brought up to today's syntax
(`trait`, `snap!(x)`, `#[derive(!Discard)]`). No rule or expected outcome
changed. The owner asked to build try blocks and `?` together.

### 2026-12-14, view returns Branch's model

The owner agreed to drop the separate `TryView` enum: `Try::view` maps the
carrier's model to the model of `Branch<Output, Residual>`, and the laws
use Branch's constructors. This follows `logic.capture`: a runtime value
named in a contract reads as its model, and a runtime enum's constructors
in logic build its structural model, as `Option::unwrap` and
`Iterator::step` already use. A payload with its own `Model` is therefore
preserved up to its model, as every other contract sees it. (A snapshot
form was considered and dropped: logic has no constructors for snapshots.)
The std declarations check through Core in this form.

### 2026-12-14, accepted

The owner accepted RFC 0002 (PR #249) with `view` over models. The build
follows: Lean model first, then parser, type checker and lowering.

### 2026-12-18, binding the success proof (D134)

The owner chose outermost binding. In `let x # known = f()?;`, the
continuing arm names the proof from `Try::branch` specialized to
`Continue(x)`. Bind the carrier first to name proofs from `f` too.

### 2026-12-23, `view` replaced and the build merged

RFC 0098 replaces `view` with two statements each type writes, `took` and
`made`: see [what `?` proves](try-laws.md). Try blocks and `?` were built in
PR #440. The two paper cases with a `using` block wait for general scopes.
