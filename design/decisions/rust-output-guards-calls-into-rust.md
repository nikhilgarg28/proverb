# Only crates calling Rust crates or caller closures or traits check for unwind, refusing normal unwind builds while allowing plain `cargo test`

- **Aliases:** —
- **Date (UTC):** 2027-01-01 20:18Z
- **Rules or area:** `rustout.panic`, `rustout.tests`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 20:18:01Z, “Yes to all of it” in reply to the four recommendations, item 3
- **Serves:** —
- **Recorded in:** RFC 0248 (draft), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** The guard mechanism and panicking library mappings remain open. See the issue and [the process rule](an-abort-ends-the-process.md). Nikhil asked at 20:45Z for stronger tests and room for a later scoped policy. A hook is only a precaution.
