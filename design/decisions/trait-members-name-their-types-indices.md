# A logical member of an implementation may name an index that the implementation's type or the trait's type arguments fix; one that only the trait's own indices fix is still an argument of the member

- **Aliases:** —
- **Date (UTC):** 2026-12-23
- **Rules or area:** `core.check.trait`, `gen.impl.coherence`, `mem.alloc.arena`
- **Source:** Nikhil chose "Allow it (small checker change)" on the decision card in the project thread "Build arenas in std", 2026-12-23 15:32 UTC. `Allocator::id()` of `Arena<k, page, room>` names `k`
- **Serves:** —
- **Recorded in:** `design/rfcs/0090-allocators-feed-the-heap.md` ("Members that name their type's indices", and the revision of `core.check.trait`)
- **Audit:** —
