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
| Stored borrowed environments | Keep ordinary second-class restrictions, as in [escaping closures](escaping-closures.md). | Adding borrowed fields requires new escape and layout rules. |
| Proof dependencies | Retain checked stable dependencies. | Capturing every eligible fact increases rechecking costs. |

## Log

### 2026-12-20, owner discussion on iterators

The owner chose exhaustive direct entries, including `[mut x]`, and an
empty environment on omission. No inference, move prefix, rest entries,
initializers, type annotations or implicit capture lending. Review the
timing and grammar above before migrating decided fixtures.

### 2026-12-25, the borrowed places are arguments

The owner decided that `&` and `&mut` mean the same in a list as in a call
([record](../design/decisions/captures-mean-what-arguments-mean.md)), and
that a later argument may change a place that an earlier one borrows, for
calls and for closures
([record](../design/decisions/later-arguments-may-change-a-borrowed-place.md)).
This settles when an argument starts holding its captures: when the call
starts. Owned entries are still sampled where the literal stands.
