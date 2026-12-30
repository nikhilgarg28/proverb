# Accept the rules of partial values

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0216, accepted 2026-12-30
- **Blocks:** the `Partible` trait and derive, and turning a full array of slots into an array without a loop
- **Rules:** `partial.slot`, `partial.slot.convert`, `partial.trait`, `partial.derive`, `partial.finish`, `partial.spare`

## Question

Should partial values work as
[RFC 0216](../design/rfcs/0216-partial-values.md) says?

## Options

1. Yes (recommended). `std` gets one trusted fact, that a `Slot<T>` that is
   `Init(x)` has the bytes of `x`. The core gets no conversion rule.
2. Only the slots, without the derive and the conversion. Arrays can then skip
   their initialization, but a full array of slots becomes an ordinary array only
   by a loop that copies it.

## Log

### 2026-12-30, project thread on `Partible` and partial values

The owner called the design ready for implementation. This is its text as rules.

Asked why the core needs a rule for this, and whether a trusted function would do,
the text was changed: the fact about `Slot` is given by a trusted function of `std`.

### 2026-12-30, project thread on `Partible` and partial values

The owner accepted the RFC with the trusted function in place of a rule of the core
("yes I do").
