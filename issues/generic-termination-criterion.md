# Exact acceptance boundary of the generic termination check

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner accepted size-change analysis on 2026-12-02
- **Rules:** `core.check.impl.founded`, `gen.recursion`

## Decision

Use size-change analysis over the combined bound-resolution and associated-
normalization graph. In particular, `(Wrap<T>, D) -> (T, Wrap<D>)` is
admitted when the complete cycle retains a well-founded descending thread
through the receiver, with infinitely many strict decreases on an infinite
path. Unknown projection sizes supply no relation without a justified bound;
reject when the remaining analysis cannot establish termination. This accepts the material boundary; the precise
analysis and its termination argument still require independent Lean and
Rust validation. It does not relax G4's finite-instantiation rule or add a
runtime test.

## Question considered

G8 accepts conservative static structural termination, fixed-argument
wrappers and progress around combined bound/normalization cycles. It
explicitly asks that further material boundaries exposed by a precise
criterion be returned to the owner. Review found the following boundary.

A simple sufficient criterion measures the sum of sizes of the normalized,
projection-free receiver and ordinary trait arguments. Every recursive edge
is non-increasing for every substitution; the subgraph of non-strict edges
must be acyclic. A fixed `u32` destination contributes the same size, so the
accepted `Wrap<T>` example passes. Symbolic size inequalities reduce to
constructor constants and parameter occurrence counts. No fuel is needed.

This rejects a terminating definition that removes one wrapper from the
receiver but adds a wrapper to another argument. A lexicographic or
size-change criterion can accept that definition when the receiver alone
bounds recursion. Likewise, temporary growth followed by a larger decrease
can be safe but is rejected by the simple per-edge rule. These are material
acceptance boundaries, not consequences already settled by G8.

An associated projection is not a fixed-size constructor: its normalized
output can grow arbitrarily. For example, `Next<Seed> = Wrap<Wrap<Seed>>`
can restore the size removed from `Wrap<Wrap<T>>` when recursion uses
`T::Next`. Measuring the projection's written spelling would unsoundly
accept the cycle. Supertrait/associated bounds and nested normalization
must also participate in the dependency graph.

## Options

- Sum-of-sizes check as above: simple, fast and easy to validate, but rejects
  receiver descent with compensating growth elsewhere.
- Size-change analysis over normalized arguments: accept cycles with a
  well-founded descending thread, including useful argument permutation;
  more graph work and more involved validation. Unknown projection sizes
  still need a justified bound or conservative rejection.

The owner accepted the recommended size-change analysis, validated
independently in Lean, with explicit conservative treatment of unknown
projections. This issue
does not reopen G8's wrapper acceptance or G4's type-growing-call rejection.
The implementation and validation remain in core-generics-reconciliation.md.

## Log

### 2026-12-02, reconciliation review of PR #44

Raised the material boundary required by G8 after independent review.
The old draft's every-argument-strict rule rejects the accepted wrapper;
a raw syntactic projection-size test is unsound. No criterion was accepted.

### 2026-12-02, owner accepts size-change analysis

While requesting end-to-end implementation in PR #59, the owner chose
"Use size-change analysis (recommended)" for the shrinking-receiver and
growing-destination example. Recorded the decision and closed this question;
the compiler work and validation obligations remain open.
