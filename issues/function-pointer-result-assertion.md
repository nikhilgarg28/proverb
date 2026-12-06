# Assert and proof of a function pointer result

- **Kind:** decision
- **Status:** open
- **Blocks:** the expected verdict for `fn-pointer/fn-pointer-result-fact.reject.prvb`
- **Rules:** `fn.pointer.call`, `ops.assert`, `core.check.call-pointer`

The rejected example currently writes `assert(f(1) == 2)`. The
`ops.assert` rule defines this as a runtime test that aborts when false.
The pointer call supplies a fresh result, and a successful runtime test
establishes the tested fact about that result.

One resolution keeps the pointer's result opaque to static proof and
tests that rule with `let result = f(1); prove(result === 2);`. The
example remains rejected. An explicit runtime check remains available
for callers that need to establish the fact. This is the recommendation.

Keeping the current example as an assertion rejection would need a
restriction on the runtime assertion rule. Such a restriction would
also need to specify whether storing the pointer's result in a local
before testing it changes admissibility.

## Log

### 2026-12-06

The in-progress function pointer frontend gets the example through elaboration.
The Core checker gives the call a fresh result and accepts the explicit
runtime test. The example's recorded verdict and source are kept pending
the owner's decision.
