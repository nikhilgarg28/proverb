# Automatic lending in receiver lookup

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0092 and implementing automatic method calls through lending scopes
- **Rules:** `ops.receiver.lend`, `ops.receiver.only`, `elab.receiver.extent`, `elab.receiver.exit`

## Question

Review the precise search and extent in [RFC 0092](../design/rfcs/0092-receiver-lending.md).

| Choice | Recommendation | Alternative and cost |
|---|---|---|
| Exclusive fallback | After shared lookup, only on writable places. | Require an explicit block for every exclusive receiver. |
| Receiver after dereference | Search lending once on the original receiver. | Searching every target creates additional ambiguity. |
| Scope boundary | First complete independent consumer, including pattern and loop lifetimes. | Statement extent holds places across unrelated arguments. |
| Existing loop shorthand | Preserve the separate borrowed-head rules and named iterator. | General argument lending would reverse the existing decision about `&p`. |

## Log

### 2026-12-20, owner discussion on iterators

The owner limited sugar to receivers, kept regular capture modes and
deferred general `.access`. No automatic entry of arbitrary scope values.
D77's accessor design supplies the explicit block expansion.
