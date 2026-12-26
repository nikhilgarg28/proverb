# PROVISIONAL (agent): an allocator's identity is an `Issuer`: `Direct` for a C allocator, `Ledger` for one written in Proverb, `Nobody` for one that never has memory; bytes no longer name their source, only their receipt does

- **Aliases:** —
- **Date (UTC):** 2026-12-24
- **Rules or area:** `mem.alloc.id`, `mem.alloc.trait`, `heap.bytes`
- **Source:** agent's call in the project thread "Build arenas in std", for the owner's review. RFC 0090 names every allocator by an `AllocId` and marks a receipt `direct`
- **Serves:** issues/arenas-over-any-allocator.md
- **Recorded in:** `design/rfcs/0152-arenas-over-any-allocator.md`
- **Audit:** —
