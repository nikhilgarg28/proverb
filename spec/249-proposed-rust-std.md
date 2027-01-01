# 249. Proposed: Rust's `std` without a crate (RFC 0249)

**This chapter is from [RFC 0249](../design/rfcs/0249-rust-std.md), which Nikhil accepted on 2027-01-01. It isn't built yet.** It adds to
[chapter 228](228-proposed-rust-crates.md).

r[rust.std]
The entry `std = true` in a table `rust` of a manifest (`rust.package`) turns on Rust's `std`, in the scope that a crate listed
there has. A table that lists a crate turns it on too, with or without the entry. `std` names no crate in such a table, and `true` is
its only value: Rust's version is that of `rust.toolchain`. The entry may stand in several tables that apply together, and isn't inherited from a workspace. Where Rust's `std` is on, `rust` has the module `std`, with what is public in
Rust's `std`. Elsewhere a path to that module is an error, which names the line to add and a table that covers
this use. Each package says this for itself: what a dependency turns on is on in that dependency only. A name that the dependency re-exports can be used without the entry. For the approval by the packages that depend on it, `std = true` counts as a listed crate.
It adds nothing to `Proverb.lock`. For a target whose Rust has no `std`, the entry `std = true` is an error that names the target, and a table that only lists crates doesn't turn `std` on.

## Existing rules that this chapter revises

These are the sentences as they read now. The first three are in RFC 0228's chapter, the last in RFC 0234's.

| Rule | New text |
|---|---|
| `rust.package` | "may hold a table `rust` that lists Rust crates, and may turn on Rust's `std` (`rust.std`)", and "An entry for a crate is written as in Cargo's own `[dependencies]`" |
| `rust.names` | "In a package that lists Rust crates or turns on Rust's `std`, `rust` is a module." and "and `std` for Rust's `std`, which was named `rust_std`" |
| `rust.toolchain` | "A build that needs a Rust crate or Rust's `std` downloads", and "A build without Rust crates needs no Rust, unless Rust's `std` is turned on in a scope that is built" |
| `rust.generic.bytes` | `rust::std::option::Option<T>` and `rust::std::string::String` in place of the same paths in `rust_std` |
