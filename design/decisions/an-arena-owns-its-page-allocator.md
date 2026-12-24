# PROVISIONAL (agent): an arena owns the allocator its pages come from and gives it back at the end; `finish` ends one that was given no page and `finish_in` one that was, so that page is never lost; `reset` keeps the newest page and the caller's

- **Aliases:** —
- **Date (UTC):** 2026-12-24
- **Rules or area:** `mem.alloc.arena`
- **Source:** agent's call in the project thread "Build arenas in std", for the owner's review. Asking for `B` through `needs` would put an inner allocator into the `Allocator` trait and into every function that is generic over one. Nikhil asked about it (2026-12-24 01:08Z) and was told that the owned form would be built
- **Serves:** issues/allocators-feed-the-heap.md
- **Recorded in:** `design/rfcs/0090-allocators-feed-the-heap.md` ("Arenas")
- **Audit:** —
