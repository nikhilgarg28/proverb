# Use after move is not undefined behaviour by itself

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's C4 decision in the core-semantics review on 2026-12-01

## Question

Use after move is not undefined behaviour by itself. By
`core.dyn.steps`, `move` reads cells and changes nothing, so the
interpreter happily reads a moved-out local. That is as specified; the
harm comes later (a second free). It means the dynamic semantics cannot be
used alone to test the move rules, which is why the random tests plant
frees and reads through pointers.

## Where it was found

The Lean model of the core ([lean/LOG.md](../lean/LOG.md), entry 8).

## Decision

Keep the runtime move semantics: a move reads storage without marking its
source unavailable in the ordinary interpreter. The checker rejects
use-after-move; the separate ownership accounting required by C3 detects
ownership violations even when raw execution would not get stuck.

Ownership-aware model checks and tests must cover invalid moves without
depending on a later memory error. Generated native code gains no move
flags or ownership assertions. Making moved-out reads stuck in the
ordinary interpreter was the alternative, not a proposal to instrument
native code. Native runtime instrumentation is outside this decision.

Record and implement the affected model and test work with
[core-semantics-reconciliation](core-semantics-reconciliation.md) at the
end of the section.

## Log

### 2026-11-30, restructure

Moved here from the list of open questions.

### 2026-12-01, owner, core-semantics review (C4)

The owner accepted keeping ordinary runtime moves as reads, with ownership
checked separately in the checker and strengthened formal model. The
discussion clarified that neither this choice nor interpreter-only
invalidation adds protections or move-state overhead to generated native
code. Only this decision is recorded now; implementation and validation
remain deferred to the end of the section.
