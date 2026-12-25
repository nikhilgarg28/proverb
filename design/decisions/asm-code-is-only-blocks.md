# Asm code is only the inside of `asm` blocks, which call only marked instructions: there are no functions of asm code

- **Aliases:** —
- **Date (UTC):** 2026-12-25 02:10Z
- **Rules or area:** `syntax.asm`, `asm.code`, `asm.instr`, `asm.instr.params` (proposed)
- **Source:** the owner, in the thread on low-level control: "What if we said that we only have ASM blocks in the language and they can only contain calls to functions with compiler [marked] intrinsic or something of the, or maybe instruction or something like that, and that's it. There's nothing else." (00:25Z), and "Yes please do" to rewriting RFC 0121 in this way. It replaces `asm fn` with a body and `inline f(..)` in asm code (2026-12-24 21:07Z)
- **Serves:** —
- **Recorded in:** RFC 0121; [asm-code](../../issues/asm-code.md); [call-qualifiers](../../issues/call-qualifiers.md)
- **Audit:** —
