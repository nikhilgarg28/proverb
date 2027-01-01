# Rust code sees the compiler's arguments under `proverb run`

- **Kind:** task
- **Status:** open
- **Rules:** `rust.bridge`

## Goal

`proverb run` runs a program inside the compiler's own process. A Rust crate that
asks for the arguments of the program with `std::env::args()` then gets those of
`proverb`. With clap, `Command::new("greet").get_matches()` ends the program with
"unexpected argument 'run' found". The built program works.

`proverb run -- a b` should give Rust the program's name, `a` and `b`. Possible
ways are to run a program that uses Rust crates as a process of its own, or to set
what Rust's `std` reads, which differs between macOS and Linux.

## Verification

A test in `crates/driver/tests/rust_bridge.rs` counts the arguments that a Rust
function sees, under `run` and in the built program.

## Log

- 2027-01-01: found with the first example in clap's documentation.
