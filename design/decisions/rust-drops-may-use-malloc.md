# Rust can supply a fresh Malloc when it drops a value

- **Aliases:** —
- **Date (UTC):** 2027-01-02 03:21Z
- **Rules or area:** `rustout.drop`, `rustout.rights`, `rustout.allocator`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-02 03:21:09Z, “This makes sense, yes, we should assume Malloc is freely available in Rust - though this makes me wonder if we should think about the default allocator setting for Rust? Do we need to set it? What if someone else set it outside of our code and say started using Jemalloc?”
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** A fresh ambient allocator needs no right from the caller. The final program chooses the Rust allocator. The [ban on linear results](rust-results-must-be-discardable.md) and RFC 0234 still apply.
