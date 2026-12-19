# One `Box`/`Vec` stores no allocator; allocating calls and `Drop` take `needs(&mut A)`, allocators are `Fungible`, and `Global` is ambient

- **Aliases:** RFC 0090 D3
- **Date (UTC):** 2026-12-19 21:32Z
- **Rules or area:** `mem.containers`, `mem.alloc.trait`, `fn.contract.ambient`
- **Source:** project thread "Build the sequential machine model up to Heap"
- **Serves:** issues/allocators-feed-the-heap.md
- **Recorded in:** RFC 0090
- **Audit:** —
