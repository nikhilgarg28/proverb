# More Rust functions cross

- **Kind:** decision
- **Status:** open
- **Blocks:** building these forms in the bridge
- **Rules:** `rust.types.wide`, `rust.types.arrays`, `rust.never`, `rust.instances.more`

## Question

RFC 0228 leaves out a Rust function if a type in it has no form in Proverb. Which forms should come next, by the rules of
[RFC 0232](../design/rfcs/0232-more-rust-functions.md)?

## Options

They don't depend on each other. The numbers are functions left out for that reason among 4,834 of 15 popular crates.

1. **128-bit integers** (79). *Recommended.*
2. **Arrays of a fixed length** (about 26). *Recommended.*
3. **The type `!`** (13). *Recommended.*
4. **More types for a type parameter** (up to 248): other simple types, `Vec<X>` for an iterator, and the Rust types that the program names. *Recommended.* Each
   form for such a type has the type in its name, as `pick_Counter`.
5. **None of them.** A program can write a wrapper in a Rust crate of its own.

## Log

### 2026-12-31 23:26Z, Nikhil agreed that these are written up

"This makes sense", in reply to "Shall I make all 15 changes as recommended in PR 1196, and write up those four additions as a proposal for you to accept?"
