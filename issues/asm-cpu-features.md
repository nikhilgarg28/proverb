# How code learns that the CPU has a feature

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0171 on a decision card, 2026-12-26
- **Blocks:** the build of `has_f()`
- **Rules:** `asm.arch.has`

## Question

RFC 0121 lets proofs know `Has(F)` in two ways: by calling `has_f()`, and without a call where the build's target
has the feature. The second needs an axiom in the core. Is it worth that?

[RFC 0171](../design/rfcs/0171-only-a-test-proves-a-cpu-feature.md) recommends to keep only the call, which is the
constant `true` where the target has the feature. The recommendation is to accept.

## Log

- 2026-12-26: opened. The owner was asked whether the core should read the build's target or only the call should
  prove a feature, and suggested that `has_popcnt()` be a function that returns `true` where the target has it, and
  else checks and keeps the answer. They then agreed that only the call proves it.
  RFC 0171 writes it down.
- 2026-12-26: the owner accepted RFC 0171.
