# An address in asm code is written with methods, `rdi.index(rcx, 8).at(16)`, not with operators

- **Aliases:** —
- **Date (UTC):** 2026-12-24 21:18Z
- **Rules or area:** `asm.mem.address` (proposed)
- **Source:** the owner, in the thread on low-level control: "Agree with your recommendation for the first question.", where the other form was `mem(rdi + rcx * 8 + 16, &xs[i])`
- **Serves:** —
- **Recorded in:** RFC 0121; [asm-code](../../issues/asm-code.md)
- **Audit:** —
