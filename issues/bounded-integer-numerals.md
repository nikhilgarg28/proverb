# Numerals as values of bounded integer types

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0068, 2026-12-12
- **Blocks:** acceptance of RFC 0068; typing `snap!` in run-time bodies
- **Rules:** `types.logical.snapshot.int`

## Scope

[RFC 0068](../design/rfcs/0068-bounded-integer-numerals.md) lets an
in-range numeral be a value of a bounded integer type (`Nat32`, the
snapshot of `u32`), as a runtime literal is a value of its expected
integer type.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| B1 | May a numeral be a value of a bounded integer type? | (a) yes, where one is expected and in range; (b) no: write `model!` or construct the value with its range proof | (a), decided |
| B2 | Do bounded integer types gain operators with it? | (a) no; (b) comparison operators | (a), decided |

## Log

- 2026-12-12: owner chose B1 (a) in the thread "Bring resolution and type checking up to subset", after `litmus/values-element/fact-about-old-version-kept.accept.prvb` was found comparing a `Snap<u32>` field with `1`. RFC 0068 drafted.
- 2026-12-12: owner accepted RFC 0068 (PR #197), which settles B2 as (a): no new operators.
