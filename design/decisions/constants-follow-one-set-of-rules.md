# Constants follow one set of rules in modules, functions, impls and traits, and call no function

- **Aliases:** —
- **Date (UTC):** 2026-12-25 09:09Z
- **Rules or area:** `const.item`, `const.expr`, `const.local`, `const.impl`, `const.trait`, `const.proof`, `types.arg.const`, `gen.compile.const` (proposed)
- **Source:** Owner, thread "Design how consts should behave", answering the proposal; that initializers call no function, thread "Add static and stack memory blocks", 2026-12-25 05:42Z
- **Serves:** —
- **Recorded in:** RFC 0138 (proposed), issue constants, K1 to K5
- **Audit:** Reverses C1, C6 and C11 of [RFC 0058](rfc-0058-const-generics.md) and keeps the rest of it
