# More Rust functions cross

- **Kind:** decision
- **Status:** closed
- **Closed by:** RFC 0232, accepted 2027-01-01
- **Blocks:** building these forms in the bridge
- **Rules:** `rust.types.wide`, `rust.types.arrays`, `rust.never`

## Question

RFC 0228 leaves out a Rust function if a type in it has no form in Proverb. Which forms should come next, by the rules of
[RFC 0232](../design/rfcs/0232-more-rust-functions.md)?

## Options

They don't depend on each other. The numbers are functions left out for that reason among 4,834 of 15 popular crates.

1. **128-bit integers** (79). *Recommended.*
2. **Arrays of a fixed length** (about 26). *Recommended.*
3. **The type `!`** (13). *Recommended.*
4. **More types for a type parameter** (101 of 248): other simple types, `Vec<X>` for an iterator, and the Rust types that the program names. *Recommended, last.* Each
   form for such a type has the type in its name, as `pick_Counter`.
5. **None of them.** A program can write a wrapper in a Rust crate of its own.

## Log

### 2026-12-31 23:26Z, Nikhil agreed that these are written up

"This makes sense", in reply to "Shall I make all 15 changes as recommended in PR 1196, and write up those four additions as a proposal for you to accept?"

### 2026-12-31, a review by a fresh session, and a rewrite

An agent that hadn't seen the draft reviewed it. The main changes: a form for a type that the program names needs all of `Rust`, whatever the function states. A
struct with an array or a 128-bit integer stays a handle, since functions that cross today would have been lost. The rule about type parameters is split
into five, with names, order and clashes defined. A new version of a crate no longer takes a form away by adding an implementation for a number.
The bounds of the 248 functions were looked at, and about 120 can be helped. The rewritten text hasn't had a review of its own.

### 2026-12-31, a second review and a count

Another fresh agent reviewed the rewritten text. It found that a byte could take a plain name from the type of `Into<X>`, that forms could clash, that the rule for `!` left out
functions that cross today, and that a stated permission could cover code of a third crate also through the type a method belongs to. So the list now only grows at its end, names with the type are
always there, and `rust.rights.stated` counts only for types that the author can know. A trial version of the bridge counted 101 functions that would cross of the 248.

### 2027-01-01 00:03Z, Nikhil accepts, with another idea for type parameters

[Nikhil said yes](../design/decisions/rfc-0232-accepted.md) to all four. For type parameters they proposed
[a generic function with a `RustType` bound](rust-type-parameters.md) in the same message. So RFC 0232 has the first three, and type parameters get an RFC of their own.
The draft of their rules by names such as `pick_Counter` is in [commit 8a49f2376c](https://github.com/nikhilgarg28/proverb/commit/8a49f2376c).

### 2027-01-01, `!` inside another type needs work in the compiler

`Result<u32, !>` can't be used in Proverb yet, also without Rust. The core refuses `!` as an argument of a type ("an argument of a type has the wrong level"). And a `match` on
`Option<!>` without an arm for `Some(_)` is an error, as is one with that arm. By `rust.never` the arm isn't needed. Until both are fixed, the bridge leaves
such functions out.
