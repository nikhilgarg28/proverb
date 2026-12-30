# The core gets no declaration for constants: they are built from logic fns and functions

- **Aliases:** —
- **Date (UTC):** 2026-12-30 15:46Z
- **Rules or area:** `core.syntax.const.item`, `core.check.const.item`
- **Source:** Nikhil, choosing "Yes, from what the kernel has" on the card "Build trait constants from functions, instead of a new kernel declaration?" in the thread "Design how consts should behave"
- **Serves:** —
- **Recorded in:** RFC 0210 (draft), issue constants
- **Audit:** Changes how [RFC 0138](rfc-0138-accepted.md) puts constants into the core. That a const parameter of another type than `usize` is built the same way is proposed in RFC 0210 and not decided
