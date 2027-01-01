# Require a language after `extern` when neither C nor Rust covers the other

- **Aliases:** —
- **Date (UTC):** 2027-01-01 21:24Z
- **Rules or area:** `rustout.language`, `trust.abi`, `fn.pointer.extern`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 21:24:09Z, “If that is not the case, we should probably disallow naked extern without a language next to it.”
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md) (draft), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** Neither interface covers the other. The draft applies this condition to functions, pointer types and C-layout types.
