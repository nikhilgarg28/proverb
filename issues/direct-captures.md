# Runtime closure environments

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0091 and migrating chapter 4 and the examples of RFC 0024
- **Rules:** `fn.capture.mode`, `fn.capture.names`, `fn.capture.storage`, `elab.capture.environment`

## Question

Does [RFC 0091](../design/rfcs/0091-direct-captures.md) implement the
direct-list decision with the following boundaries?

| Choice | Recommendation | Alternative and cost |
|---|---|---|
| Capture list or array followed by bars | Prefer a complete closure header. Parenthesize an array in the ambiguous case. | Require a new marker, changing the chosen syntax. |
| When an argument starts holding its captures | At literal evaluation so subsequent arguments see the hold. | Retain RFC 0024's late hold, making borrowed and owned entries sample different times. |
| Stored borrowed environments | Keep ordinary second-class restrictions, as in [escaping closures](escaping-closures.md). | Adding borrowed fields requires new escape and layout rules. |
| Proof dependencies | Retain checked stable dependencies. | Capturing every eligible fact increases rechecking costs. |

## Log

### 2026-12-20, owner discussion on iterators

The owner chose exhaustive direct entries, including `[mut x]`, and an
empty environment on omission. No inference, move prefix, rest entries,
initializers, type annotations or implicit capture lending. Review the
timing and grammar above before migrating decided fixtures.
