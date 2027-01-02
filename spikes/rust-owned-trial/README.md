# Can one trait move a Vec or Box through a trusted body?

Run `python3 spikes/rust-owned-trial/run.py` in a 64-bit Linux checkout with
the compiler's Rust toolchain. It builds the driver and uses a temporary
copy of std. The trial is independent of any Rust bridge installation.

## The checker

`trial.prvb` gives one trait four implementations. The input is consumed
and the result is related to its snapshot. The two stand-ins, RustVec and
RustBox, hold a real Proverb owner. The program moves it twice and checks
the vector's capacity, length and element and the value in the box.

On Linux x86-64 the program returned 0. With only the four declarations,
all four were rejected with P0290. Direct declarations returning or
changing the vector or box each got the same error. A body can move an
existing claim through another module. This says nothing about creating
one for a block received from Rust.

## The capacity word

`header.prvb` gives a three-word header a proof about its capacity. With
the proof the header and both levels of Option took 24 bytes each.
Removing the proof kept the first two sizes but made the nested option
larger (exit 42). A non-null pointer already leaves one spare value.
`actual.prvb` found 24, 24 and 32 bytes for the current Proverb vector.
It also checked that pushing a zero-sized value kept the public capacity
at `usize::MAX`. No assumption about the order of Rust fields follows.

## Rust raw parts

`parts.rs` uses the Rust allocator on both sides. It kept the allocation
address and capacity through a vector round trip, kept the box address,
and observed three drops of over-aligned values. It also tried empty and
zero-sized vectors. This is a separate program. No allocation crossed
between languages and no allocator pair was certified.
