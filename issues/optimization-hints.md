# Advisory optimization hints

- **Kind:** decision
- **Status:** open
- **Blocks:** std::hint, function preferences and their backend support
- **Rules:** `hint.function`, `hint.condition`, `hint.match`, `hint.value`, `hint.prefetch`

## Question

Should [RFC 0094](../design/rfcs/0094-optimization-hints.md) adopt the
proposed placement table and advisory semantics for `#[hint(...)]`,
with black_box and the two prefetch functions in std::hint?

Recommend the full table. Restricting predictions to boolean tests loses
direct control over enum arms. General expression annotations require
additional placement and propagation rules for individual operands.
The proposed directive preserves [D8](../design/decisions/std-items-marked-by-language-attribute.md)
by extending the closed directive set without expanding attr placement.
Function hints travel on declarations. No new trusted operation is needed.

## Log

### 2026-12-21, RFC 0094

Opened to collect the owner's decision on the combined proposal, including
the intermediate Prefer mode.

### 2026-12-21, API revision

The owner requested separate `select` and `unpredictable` functions.
This lets a lazy branch carry the prediction and an eager selection
use any prediction or none. The full RFC remains open for decision.

### 2026-12-22, directive revision

The owner chose a dedicated directive and declaration-owned function
preferences. The current proposal replaces the earlier prediction functions
with branch hints and defers a separate select operation. Placement details
and acceptance of the full RFC remain open.
