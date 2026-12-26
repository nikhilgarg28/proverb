# Between Proverb functions, arrays of `u8`, `u16` or `u32` of 9 to 32 bytes travel in vector registers

- **Aliases:** —
- **Date (UTC):** 2026-12-25 05:26Z
- **Rules or area:** `trust.abi.foreign`
- **Source:** project thread "Pass bigger values in registers" (2026-12-25 05:26Z), chosen over integer registers and over leaving byte arrays in memory. Four to six times faster than today for code that works on the whole array, up to five times slower in a test that touched only two bytes
- **Serves:** —
- **Recorded in:** RFC 0129 (PR #687)
- **Audit:** —
