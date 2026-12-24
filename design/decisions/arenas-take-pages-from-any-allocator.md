# An arena takes its pages from any allocator its caller gives it, `Arena<k, B: Allocator = Global>`; it can start in a page of the caller's, and has a fixed size when `B` never has a page

- **Aliases:** —
- **Date (UTC):** 2026-12-24 01:07Z
- **Rules or area:** `mem.alloc.arena`
- **Source:** Nikhil, on a decision card in the project thread "Build arenas in std". He had asked for a good general arena if std has one (00:49Z)
- **Serves:** issues/allocators-feed-the-heap.md
- **Recorded in:** `design/rfcs/0090-allocators-feed-the-heap.md` ("Arenas")
- **Audit:** —
