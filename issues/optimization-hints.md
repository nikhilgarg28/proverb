# Advisory optimization hints

- **Kind:** decision
- **Status:** open
- **Blocks:** std::hint, function preferences and their backend support
- **Rules:** `hint.function`, `hint.condition`, `hint.value`, `hint.prefetch`

## Question

Should [RFC 0094](../design/rfcs/0094-optimization-hints.md) add seven ordinary
functions and Cold, Inline and Optimize to the closed attribute table?

Recommend the full advisory set. Prefer biases the inliner, Always requests
every eligible direct call and Never discourages inlining even of tiny
helpers. All permit a portable fallback. The smaller alternative keeps only
the functions and leaves placement and size to the build profile. Making
Always a build requirement would couple source acceptance to backend
eligibility and body availability across modules.

All options preserve [D8](../design/decisions/std-items-marked-by-language-attribute.md).
The recommendation preserves signature-only checking and requires no
new trusted declarations. Acceptance authorizes the proposed rules and
examples. It leaves instruction guarantees and loop directives out of scope.

## Log

### 2026-12-21, RFC 0094

Opened to collect the owner's decision on the combined proposal, including
the intermediate Prefer mode.

### 2026-12-21, API revision

The owner requested separate `select` and `unpredictable` functions.
This lets a lazy branch carry the prediction and an eager selection
use any prediction or none. The full RFC remains open for decision.
