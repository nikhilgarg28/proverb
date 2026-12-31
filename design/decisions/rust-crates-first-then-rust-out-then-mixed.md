# Work with Rust goes in three steps: call Rust crates from Proverb, print readable Rust from Proverb, then mix modules of both in one crate; a call into Rust needs a bundle of permissions

- **Aliases:** —
- **Date (UTC):** 2026-12-31 17:58Z, 18:03Z
- **Rules or area:** interop with Rust; permissions
- **Source:** Nikhil, thread "Brainstorm deeper Rust interop". 17:58Z: first make a Rust crate usable from a Proverb program, with Rust as a leaf, "and we make that work incredibly well, and see what sharp edges we run into". 18:03Z: "first, call into Rust crates. Step 2 is start generating readable idiomatic Rust code out of Proverb. And then the step 3 is we try to get into the mixed module thing", and "more permissions and having a bundle for Rust, I think that also makes sense". What a bundle is in general is still to be defined.
- **Serves:** use of existing Rust code
- **Recorded in:** `spikes/rust-crates`
- **Audit:** The draft RFC 0226 on mixed crates waits for step 3
