# Use a single allocator-generic `String<A>` for owned text

- **Aliases:** —
- **Date (UTC):** 2026-12-29
- **Rules or area:** std::text, owned text in chapter 15
- **Source:** Owner in the std and borrow thread, “We shouldn't have String and StringIn<A> -- like Vec/Box, we should have a single container String<A>.”
- **Serves:** One ownership API across allocators.
- **Recorded in:** [Owned text and C](../../spec/15-text.md#owned-text-and-c) and [the standard library](../standard-library.md).
- **Audit:** Replaces the split between a system wrapper and a separate allocator type in the informative text of chapter 15. The UTF-8 invariant is unchanged.
