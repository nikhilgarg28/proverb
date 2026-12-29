# RFC 0134 accepted: threads that are joined, atomics whose steps are proved, locks that are a block, shared statics, and types that cannot own themselves

- **Aliases:** —
- **Date (UTC):** 2026-12-26 08:30Z
- **Rules or area:** `types.borrow.still`, `mach.thread`, `mach.race`, `corp.apart`, `mach.atomic`, `mach.atomic.step`, `mach.atomic.size`, `types.class.send`, `thread.start`, `fn.closure.generics`, `thread.current`, `thread.join`, `thread.scoped`, `perm.root.spawn`, `perm.root.deadlock`, `perm.root.duplicate`, `static.shared`, `static.shared.globals`, `static.shared.class`, `static.mut.shared`, `static.lazy`, `static.thread`, `types.owner`, `types.owner.circle`, `types.owner.hidden`, `std.lock.block`, `std.lock.guard`, `std.lock.order`, `std.sync.own`, `asm.instr.atomic`
- **Source:** the owner, in the project thread "Design concurrency for Proverb": chose "Accept all four" when asked "Accept the four concurrency RFCs (0134, 0150, 0151 and 0049) now?"
- **Serves:** correctness enforced by the compiler: no data races, no deadlock between lock blocks, and no leaked circles
- **Recorded in:** RFC 0134, issues/threads-and-shared-memory.md
- **Audit:** Builds on the decisions of 2026-12-25 and 26 on threads, atomics, locks and statics, one file each
