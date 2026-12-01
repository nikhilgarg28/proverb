# Initial memory ordering for native threads

- **Kind:** decision
- **Status:** open
- **Blocks:** Atomic contracts and backend semantics
- **Rules:** `mem.cell.owns`, `trust.base`

## Question

Should the first concurrent language expose only sequentially consistent
atomics or include weaker memory orders?

## Options

1. SC-only atomics and explicit creation/join/lock publication. Recommend
   this as the initial contract; the source and both backends must agree.
2. Expose weaker orders immediately. This requires additional source
   semantics, litmus outcomes, and proof obligations for reorderings.

## Validation

Specify race freedom separately from an atomic-step interpreter: use an
explicit race predicate, happens-before/access histories, or equivalent
instrumentation. The model must detect an unchecked conflicting-access
counterexample. Prove or explicitly assume the target refinement result;
do not infer SC behavior of arbitrary racy foreign code from seq_cst alone.

## Log

### 2026-12-01, threading review

Recorded this question separately after reviewing the threading proposal.
No normative rule or trust entry changes here.
