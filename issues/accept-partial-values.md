# Accept the rules of partial values

- **Kind:** decision
- **Status:** open
- **Blocks:** the `Partible` trait and derive, and turning a full array of slots into an array without a loop
- **Rules:** `partial.slot`, `partial.slot.convert`, `partial.trait`, `partial.derive`, `partial.finish`, `partial.spare`

## Question

Should partial values work as
[RFC 0216](../design/rfcs/0216-partial-values.md) says?

## Options

1. Yes (recommended). One step is added to the trusted core: a `Slot<T>` that is
   `Init(x)` has the bytes of `x`.
2. Only the slots, without the derive and the conversion. Arrays can then skip
   their initialization, but a full array of slots becomes an ordinary array only
   by a loop that copies it.

## Log

### 2026-12-30, project thread on `Partible` and partial values

The owner called the design ready for implementation. This is its text as rules.
