# Let the permissions of threads and fibers be used without an import

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0192, accepted 2026-12-29
- **Blocks:** the build of `spawn` and `join` (RFC 0134)
- **Rules:** `mod.prelude`

## Question

The examples of RFCs 0134 and 0150 use `Spawn`, `Suspend`, `Deadlock` and `Schedule` without an import, and
`mod.prelude` doesn't list them. Shall RFC 0192 add them?

1. **Accept RFC 0192.** They are used like `Abort`, `Heap` and `Globals`.
2. **Import them.** The accepted examples change.

**Recommendation:** 1.

## Log

- 2026-12-29: found by `cargo xtask check` on the build of `spawn`.
- 2026-12-29: the owner accepted RFC 0192.
