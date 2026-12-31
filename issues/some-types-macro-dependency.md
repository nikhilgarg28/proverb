# When can the runtime part of Some ship?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-26, approving runtime support first
- **Blocks:** merge scope for RFC 0066
- **Rules:** `gen.some.compile-time`, `gen.some.identity`, `gen.some.let`, `gen.some.result`

## Question

May the runtime implementation of [RFC 0066](../design/rfcs/0066-some.md)
land before the macro evaluator? The accepted identity rules stay the
same under either schedule.

1. Land the runtime part first. Keep the three compile-time cases open
   against the evaluator and state that limitation in the build PR. This
   lets runtime callers use opaque results without a dependency on the
   design of code values. This is the recommended schedule.
2. Wait for the evaluator and verify the two kinds of identity together.
   This keeps all of RFC 0066 in one release but delays runtime support.

## Verification

The [three original cases](../litmus-packages/some-types/) all import
`std::macros::Expr`. On the pinned base the import fails. A missing
import proves neither freshness nor containment.

- `compile-time-per-call` must allow two calls of the same function to
  hide different witnesses. Check each call through its declared bound.
- `compile-time-fresh` must reject identifying two calls' witnesses.
- `compile-time-escape` must reject a value leaving the block that
  introduced its hidden type.

Keep the runtime control case `same-function-same-type` passing. A
runtime result has one identity per function and generic arguments.

## Log

### 2026-12-26, integration on a4e20d57e

The base has neither the code type used by these examples nor the
evaluator described by RFC 0066. The build leaves all three programs
and their decided outcomes intact.

### 2026-12-26, owner review

The owner chose option 1. Stage runtime `Some` and existing `Any`
first. Keep the [three compile-time cases](some-types-evaluator.md)
open for the evaluator. RFC 0069 remains proposed and the runtime
work does not extend `using`.
