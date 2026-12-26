# A statement can ignore a value without a word

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `ops.statement.value`

## Goal

A program that ignores a value, such as a failed push, says so.

## Observed

`v.push(40);` is accepted when `push` returns a `Result`, and so is
`x.wrapping_add(1);`. Nothing is reported.

## Question

Accept [RFC 0146](../design/rfcs/0146-a-statement-ignores-no-value.md): a
statement `e;` that gives anything but `()`, `!` or a proof is an error, and
`let _ = e;` ignores a value on purpose. Recommendation: accept.

## Log

### 2026-12-25, thread "Build machine model, Box and Vec"

The owner asked why such a rule should cover only `Result` (21:43Z), and agreed to
the general rule as a proposal (21:52Z). The owner accepted RFC 0146
(22:19Z). What is left is the build.
