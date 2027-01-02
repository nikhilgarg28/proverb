# Calls between generated crates that need proofs use hidden `pub unsafe fn` entries

- **Aliases:** —
- **Date (UTC):** 2027-01-01 22:44Z
- **Rules or area:** `rustout.public`, `rustout.cross`, `rustout.unsafe`
- **Source:** Nikhil in the [Rust output project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHNYU55Kn6ZdWp3fLboJ1ZEv), 2027-01-01 22:44:00Z, “Yep that works” to a hidden unsafe function for a proof-taking call between crates
- **Serves:** —
- **Recorded in:** [RFC 0248](../rfcs/0248-readable-rust.md) (proposed), issue [readable-rust-output](../../issues/readable-rust-output.md)
- **Audit:** Refines [external entries](rust-public-entries-are-external.md). The checked caller records the proved fact. Hidden safe functions for unrestricted calls are the coordinator’s proposal. Nikhil has not accepted RFC 0248.
