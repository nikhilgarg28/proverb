# A register that assembly code has not given a value cannot be read until it is written

- **Aliases:** —
- **Date (UTC):** 2026-12-24 04:09Z
- **Rules or area:** `asm.reg.contents` (proposed)
- **Source:** the owner, in the thread on low-level control: "if asm signature bounds to a register but doesn't initialize it, read shouldn't be possible on it unless write has been done"
- **Serves:** —
- **Recorded in:** RFC 0121, draft; the design itself is open in [asm-code](../../issues/asm-code.md)
- **Audit:** —
