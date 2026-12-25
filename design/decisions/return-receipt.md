# PROVISIONAL (agent): Keep a linear allocation receipt separate from the interval of bytes

- **Aliases:** —
- **Date (UTC):** 2026-12-21
- **Rules or area:** `heap.bytes`, `corp.adopt`, `mem.alloc.trait`, `heap.grants`
- **Source:** Adversarial review of [RFC 0090](../rfcs/0090-allocators-feed-the-heap.md) and the Lean adoption study in PR #359. Pending owner review.
- **Serves:** —
- **Recorded in:** PR #331 and [the allocator issue](../../issues/allocators-feed-the-heap.md)
- **Audit:** Preserves allocator selection and passing through needs. Applies to the proposed adoption route. RFC 0082's current trusted birth and retirement rule remains in force.
