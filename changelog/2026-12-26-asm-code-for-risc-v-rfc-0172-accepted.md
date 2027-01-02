# Asm code for RISC-V (RFC 0172, accepted)

2026-12-26

- Asm code can be written for 64-bit RISC-V, `asm riscv64 [a0 = x] { .. }`, with the names of the calling convention.
  There are no flags, an address has no index, and loads and stores ask for alignment (`asm.arch`, `asm.reg`,
  `asm.mem.address`). An assembler that writes one line as two instructions is ruled out (`asm.exact`).
