# Rust's `std` without a crate (RFC 0249, accepted, not built)

2027-01-01

`std = true` in `[dependencies.rust]` lets a package use Rust's own library as `rust::std`, which was `rust::rust_std`, without listing
a Rust crate. A package that lists a crate has it as before.
