# 249. Proposed: Rust's `std` without a crate (RFC 0249)

**This chapter is proposed by [RFC 0249](../design/rfcs/0249-rust-std.md) and doesn't bind yet.** It adds to
[chapter 228](228-proposed-rust-crates.md).

r[rust.std]
The entry `std = true` in a table `rust` of a manifest (`rust.package`) turns on Rust's `std`, in the scope that a crate listed
there has. A table that lists a crate turns it on too, with or without the entry. `std` names no crate in such a table, and `true` is
its only value: Rust's version is that of `rust.toolchain`. Where Rust's `std` is on, `rust` has the module `std`, with what is public in
Rust's `std`. Elsewhere a path to `rust::std` is an error, which names the line to add and its table. Each package
says this for itself: what a dependency turns on is on in that dependency only. For the approval by the packages that depend on it, `std = true` counts as a listed crate.

## Existing rules that this chapter revises

These are the sentences as they would read. All of them are in RFC 0228's chapter.

| Rule | New text |
|---|---|
| `rust.package` | "may hold a table `rust` that lists Rust crates, and may turn on Rust's `std` (`rust.std`)" |
| `rust.names` | "In a package that lists Rust crates or turns on Rust's `std`, `rust` is a module." and "and `std` for Rust's `std`, which was named `rust_std`" |
| `rust.toolchain` | "A build that needs a Rust crate or Rust's `std`", and "A build needs Rust if a package in it lists a Rust crate or turns on Rust's `std`, in a scope that is built. Any other build needs no Rust" |
