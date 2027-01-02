# Safe Rust must never receive a `!Discard` value

- **Aliases:** —
- **Date (UTC):** 2027-01-01 22:28Z
- **Rules or area:** `rustout.forget`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 22:28:45Z, “I prefer the opposite for both. Thoughts?” in reply to allowing storage-only results and separate copies of libraries. The coordinator confirmed the first answer as settled
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md) (proposed), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** C-only access remains subject to RFC 0115. There is no exception for owned storage.
