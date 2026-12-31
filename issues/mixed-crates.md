# Crates of Rust and Proverb modules

- **Kind:** decision
- **Status:** open
- **Blocks:** building mixed crates in the compiler
- **Rules:** `mixed.package`, `mixed.names`, `mixed.std`, `mixed.abort`, `mixed.needs`, `mixed.panic`

## Question

Should one crate be able to hold Rust and Proverb modules, by the rules of
[RFC 0226](../design/rfcs/0226-mixed-crates.md)? The choices inside it, each with
the option that the RFC's text follows:

## Options

1. **Package files.** *Recommended:* a mixed crate has only `Cargo.toml`, and an
   all-Proverb package keeps `Proverb.toml`. The alternatives are both files in one
   package, or `Cargo.toml` for every package.
2. **Tables for one crate only** (`lib.dependencies`, `bin.dependencies`,
   `test.dependencies`). *Recommended:* remove them from `Proverb.toml` too.
3. **`use` for Rust items.** *Recommended:* yes, in mixed crates. It changes the
   decision of 2026-12-23 that `use` is for Proverb modules only.
4. **The name `std`.** *Recommended:* it stays Proverb's, and Rust's is `rust_std`.
   The alternative is Rust's `std` under its own name, and another one for ours.
5. **What a call into Rust may do.** *Recommended:* each needs `&Abort`. The
   alternative is to let them stop the program without saying so.
6. **Proofs that Rust can't give.** *Recommended:* Rust can't call such a function
   unless its author asks for a test on entry, or for an `unsafe fn`.
7. **Panics.** *Recommended:* end the program only where a value that must be given
   back would be lost, or something is left half changed. The alternatives are to end it whenever a panic reaches
   Proverb code, or to keep such values out of every function that calls Rust.
8. **Generated files.** *Recommended:* `x.rs` is written beside `x.prvb` and not
   committed. Users of a mixed library then need Proverb, unless it publishes them. The alternatives are to commit it, or to write it under `target/`.

Adopting Rust's references in the language is a decision of its own. The rules here
work with today's `Ref`, and don't depend on it.

## Log

### 2026-12-31, project thread on Rust interop

Raised with the draft of the RFC, after the spike `spikes/rust-modules`
([PR 1159](https://github.com/nikhilgarg28/proverb/pull/1159)) built crates of both
languages with plain cargo. The owner has decided none of these.

### 2026-12-31, review of the draft by a fresh session

It found 20 problems. Six let Rust code break a proof or lose a value: a panic while a
place is open, derives that make new values, proofs passed as type arguments, logical
parameters mixed up by generic code, no word on how the rules are enforced, and
`RefMut` to a value that must be given back. The rules were rewritten around one that
says which types may meet Rust code, `mixed.cross`. No choice above was decided.

The same session then read the rewritten rules and found ten more problems, five of
them about soundness, such as a generic struct that carried anything across. They are
fixed in the text. Those last fixes have not been reviewed again.
