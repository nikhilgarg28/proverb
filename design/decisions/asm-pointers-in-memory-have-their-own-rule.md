# In asm code a pointer in memory has a rule of its own, and `bool` and `char` wait for `transmute`

- **Aliases:** —
- **Date (UTC):** 2026-12-26 07:14Z
- **Rules or area:** `core.asm.mem.at`, `core.asm.mem.ptr` (proposed)
- **Source:** the owner, in the thread on low-level control: "Is there a downside to waiting for transmute to land vs inventing own adhoc rules?" (07:11Z), and "yep" (07:14Z) to the proposal that `bool` and `char` in memory wait for `transmute` (RFC 0111), and that a pointer gets one rule, under which the register gets its `addr()`
- **Serves:** —
- **Recorded in:** [asm-pointers-core](../../issues/asm-pointers-core.md); RFC 0158 has the rules
- **Audit:** —
