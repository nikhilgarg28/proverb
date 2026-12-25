# A static page is a `static mut` of type `MemBlock`: there is no type of its own for a static's bytes, and every `static mut` hands out its permission as a value

- **Aliases:** —
- **Date (UTC):** 2026-12-25 02:41Z, 03:05Z
- **Rules or area:** `static.mut.acquire`, `static.mut.release`, `mem.block`
- **Source:** project thread "Build machine model, Box and Vec"
- **Serves:** issues/allocators-feed-the-heap.md
- **Recorded in:** RFC 0090 (proposed) drops `StaticBlock`; RFC 0128 will state `static mut`
- **Audit:** —
