# Proof-kernel implementation

2026-11-30

- The reference compiler will implement its proof kernel independently in
  Rust and compare it with Lean's kernel on the same terms, claimed types
  and logical environment. Before, the compiler record left the kernel
  implementation open. This settles the architecture for M5; it changes
  no language rule and adds no trusted axiom. Implementation and
  comparison are still to come.
