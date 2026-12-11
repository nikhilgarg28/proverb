# Calls through function pointers at generic types

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0062; development builds of generic code that calls a pointer at its type parameter; trait value bodies with function pointers
- **Rules:** `elab.pointer.specialize`, `gen.any.fn-type`, `gen.any.fn-call`

## Question

A shared generic body cannot call `f: fn() -> T`, because the pointer's
calling convention depends on `T`. A trait value's destructure is always
shared. [RFC 0062](../design/rfcs/0062-generic-pointer-calls.md) writes out
the chosen direction. Should it be accepted?

## Decisions

### P1. How shared code calls such a pointer

- **(a) Specialize in development builds; reject in trait values** (chosen
  by the owner, 2026-12-11).
- **(b) One by-address convention for every function pointer.** Any body can
  call any pointer, at a copy on every call.
- **(c) Leave it unsupported.**

### P2. How "needs specialization" is found

- **(a) From the bodies reached, recorded as a dependency** (recommended).
  No change to signatures. Acceptance inside a destructure depends on a
  callee's body, as RFC 0058's `types.layout.fits` already does.
- **(b) From a signature class (`T: Closed`).** Modular, but users write a
  bound that only states how code is compiled.

### P3. Also reject calls inside a destructure, not only fn types in bodies

- **(a) Yes** (recommended). A member such as `fn maker() -> fn() -> Self`
  hands a destructure a pointer at the opened type without any body type
  mentioning it.
- **(b) No.** Those programs would reach erasure and fail there.

## Log

- 2026-12-11: running `proverb run --chapter13` on the trait values build
  branch found that development builds refuse a call through `fn() -> T` in
  a shared body. The owner chose P1 (a). RFC 0062 drafted.
