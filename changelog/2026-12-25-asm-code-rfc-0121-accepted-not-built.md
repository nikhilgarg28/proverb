# Asm code (RFC 0121, accepted, not built)

2026-12-25

- An `asm x86_64 { .. }` block runs exactly the instructions that it names, for
  x86-64 and aarch64 ([chapter 121](../spec/121-proposed-asm-code.md)).
  Registers are places, each instruction is a function of `foundation::arch` with
  a trusted contract, and control flow is labels and jumps. The rest is proved.
- An `if` whose test is `cfg!(..)` leaves out the branch that is not selected, in
  all code (`cfg.helpers`). Before, both branches were checked.
- `cfg!` is an error in a signature or a contract (`cfg.placement`). Before, a
  contract could contain it.
- A contract may speak of the address of a parameter, `xs.ptr().addr()`
  (`asm.mem.address`).
