# `Fungible`'s law is an ordinary `fn same(a: &Self, b: &Self)`: two values held at once have equal snapshots

- **Aliases:** —
- **Date (UTC):** 2026-12-23 06:08Z
- **Rules or area:** `perm.fungible`, `fn.contract.fungible`
- **Source:** project thread on the machine model, Heap, Box and Vec
- **Serves:** issues/allocators-feed-the-heap.md
- **Recorded in:** RFC 0090
- **Audit:** Replaces the law of RFC 0080, D22, `same(a: Snap<Self>, b: Snap<Self>)`, which covers every two snapshots, so an allocator with state cannot satisfy it. The rest of D22 stands.
