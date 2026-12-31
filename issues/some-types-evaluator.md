# Implement compile-time Some in the macro evaluator

- **Kind:** task
- **Status:** open
- **Blocks:** completion of the compile-time part of RFC 0066
- **Rules:** `gen.some.compile-time`, `gen.some.identity`, `gen.some.let`, `gen.some.result`

## Goal

Once the compiler supports code values and the macro evaluator, implement
the compile-time identity rules of [RFC 0066](../design/rfcs/0066-some.md).
The [release decision](some-types-macro-dependency.md) allows the runtime
implementation to land separately.

## Required behavior

Classify a compile-time-only function from its signature. Type-check
its body once. Each execution can hide a different witness, with the
value and its evidence kept together. Calls have distinct opaque
identities. Reject an attempt to carry such an identity out of its
block, including across iterations. Keep runtime identity per function
and generic arguments unchanged.

## Verification

Run the original fixtures after `std::macros::Expr` resolves.

- [Per call](../litmus-packages/some-types/compile-time-per-call.accept.json)
  must accept both calls and select the right implementation for each.
- [Freshness](../litmus-packages/some-types/compile-time-fresh.reject.json)
  must reject treating two call results as one type.
- [Escape](../litmus-packages/some-types/compile-time-escape.reject.json)
  must reject moving the opaque local outside its block.
- [Runtime control](../litmus-packages/some-types/same-function-same-type.accept.json)
  must still accept two results of the same runtime instantiation.

A failure to import a code type does not establish either rejection.

## Out of scope

Changes to runtime representation, the `using` protocol and RFC 0069.

## Log

### 2026-12-26, owner review

The owner approved staging runtime support first and keeping these
three cases open. The pinned base lacks the code type and evaluator.
