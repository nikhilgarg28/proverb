# Can a package use Rust's `std` without listing a crate?

- **Kind:** decision
- **Status:** open
- **Blocks:** programs that need only Rust's `std`
- **Rules:** `rust.std`, `rust.names`, `rust.package`, `rust.toolchain`

## Question

Is [RFC 0249](../design/rfcs/0249-rust-std.md) accepted? With `std = true` in `[dependencies.rust]` a package can write
`use rust::std::collections::HashMap;`. Without it, and without a listed crate, that is an error.

Nikhil has decided that the manifest turns it on, that it is off by default, and that a listed crate turns it on too. Two points are open:

1. The line is `std = true`, in the table that lists Rust crates. *Recommended.* The other way is a key of the package, `rust-std = true`.
2. The module is `rust::std` in place of `rust::rust_std`. *Recommended.* It costs the key `std` for a crate, and changes five accepted examples.

## Log

- 2027-01-01: Nikhil asked how a program uses only Rust's `std`, and then decided: "I think it's better to make the option the authority - use without option fails".
- 2027-01-01: a review by a fresh session found ten gaps, and all are fixed. The main ones: a name that a dependency re-exports works without the line, a target without `std` is an error, a rule of RFC 0234 has the old name too, and when a build needs Rust stays as it was for crates.
