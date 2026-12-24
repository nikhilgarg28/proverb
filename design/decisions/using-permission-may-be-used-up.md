# Nikhil: a `using` block may use up the permission it holds, as long as it holds one of the same type again at every exit

- **Aliases:** —
- **Date (UTC):** 2026-12-23 07:10Z
- **Rules or area:** `ops.using.deed`; Core `core.check.enter.pinned`
- **Source:** decision card in the machine model thread. The options were to let the block use the permission up (chosen) and to keep allowing only `&` and `&mut`.
- **Serves:** a stack block can be lent to an allocator through `using`, with no trusted function for it
- **Recorded in:** RFC 0109, U1 in `issues/using-permission-back.md`
- **Audit:** —
