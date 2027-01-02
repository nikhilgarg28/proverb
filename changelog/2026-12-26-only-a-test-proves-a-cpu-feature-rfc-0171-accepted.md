# Only a test proves a CPU feature (RFC 0171, accepted)

2026-12-26

- `has_popcnt()` is the one way to learn that the CPU has `popcnt`. It is the constant `true` where the program is built
  only for CPUs that have it. Before, proofs knew the feature in such a build without a call (`asm.arch.has`).
