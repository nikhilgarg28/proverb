# Only unrestricted `pub extern` entries become public Rust functions

- **Aliases:** —
- **Date (UTC):** 2027-01-01 21:22Z
- **Rules or area:** `rustout.public`, `trust.abi.export`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 21:22:48Z, “I'm okay with all of these. Yes.” in response to the recommendations on external entries, rights, sharing, tests and self-printing
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md) (draft), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** Ordinary public functions, including those taking proofs, stay inside the implementation.
- **Superseded by:** [Hidden calls between crates](rust-proof-calls-between-crates.md)
