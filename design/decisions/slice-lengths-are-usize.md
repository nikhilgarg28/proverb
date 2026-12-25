# The length of a slice is a `usize` when the program runs too, and LLVM may rely on a slice having at most `isize::MAX` bytes

- **Aliases:** —
- **Date (UTC):** 2026-12-25 09:59Z
- **Rules or area:** `types.slice`, `core.check.len`, `mach.value.size`, the C, Cranelift and LLVM backends
- **Source:** project chat, the owner's yes to the plan of the thread "Store slice lengths as usize"
- **Serves:** —
- **Recorded in:** issue `target-width-slice-lengths`; the limit on a value's size is RFC 0112's. Memory from C is to be checked against it where it enters
- **Audit:** —
