# RFC 0232: More Rust functions cross

- **Status:** draft
- **Issue:** issues/more-rust-functions.md
- **Supersedes:** none

## Summary

RFC 0228 leaves a Rust function out if a type in it has no form in Proverb. This RFC adds forms for four groups: 128-bit integers, arrays of a fixed
length, the type `!`, and type parameters that only another Rust type can fill. Accepting it authorizes building these in the bridge. Nothing
of it is built, and none of its examples have run.

## Motivation

In a survey of 15 popular crates, 3,708 of 4,834 functions cross, which is 77%. `sha2` isn't counted, since it has thousands of aliases for numbers. These are
the reasons for the others that this RFC is about:

| Reason | Functions | Where |
|---|---:|---|
| A type parameter that none of the listed types can fill | 248 | `rayon` 79, `rand` 56, `clap` 54 |
| `i128` or `u128` | 79 | Tokio 72, `uuid` 7 |
| An array of a fixed length | about 26 | mostly `uuid` |
| `!` | 13 | `rand` 12, as in `Result<u32, !>`, and `clap` 1 |

The numbers are upper bounds: a function may have a second reason to be left out, and nobody has checked yet how many of the 248 have bounds that the types
proposed here meet. The largest group isn't part of this RFC, 336 functions that take a closure which
Rust keeps or sends to other threads, 325 of them in `rayon`.

## Design

```proverb-loose
use rust::rand::{ThreadRng, random_range_ThreadRng, rng};

let mut r = rng();
let id = Uuid::from_u128(5u128);
let bytes = id.into_bytes();      // [u8; 16]
let n = random_range_ThreadRng(&mut r, 1, 7);
```

**128-bit integers** cross as two halves in C, so the C types of the two sides needn't agree. A slice would need the same alignment in both
languages, so it stays out.

**Arrays** are copied, as a struct with public fields is. The length has to be a number in the signature.

**`!`** lets a program end a branch with such a call, as with `abort()`. `rand` uses it for an error that can't happen, in `try_next_u32`.

**Type parameters.** RFC 0228 tries nine types, which is enough for `impl AsRef<str>` but not for `R: Rng`. The types that a program has named with `use` are few and
are the ones that it can have a value of, so these are tried. A form for such a type always has the type in its name. If it had the plain name, a second `use` could
change which type `pick` takes.

The other seven simple types come after the nine, so no name that exists today changes.

## Rules

| Rule | Examples |
|---|---|
| `rust.types.wide` | `litmus-packages/more-rust/wide-integers.accept.json`, `litmus-packages/more-rust/slice-of-wide-integers.reject.json` |
| `rust.types.arrays` | `litmus-packages/more-rust/fixed-array.accept.json`, `litmus-packages/more-rust/array-of-handles.reject.json` |
| `rust.never` | `litmus-packages/more-rust/never-returns.accept.json`, `litmus-packages/more-rust/error-that-cannot-happen.accept.json` |
| `rust.instances.more` | `litmus-packages/more-rust/type-named-by-the-program.accept.json`, `litmus-packages/more-rust/type-not-named.reject.json` |

`rust.never` has only accepted examples, since it leaves nothing out.

The chapter ends with the three rules of RFC 0228 that would change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | More items of a Rust crate can be named. No existing name changes |
| Contracts, logic and proofs | A call that returns `!` ends its branch. Nothing else is known of a result |
| Ownership and permissions | None |
| Erasure and runtime behavior | An array is copied twice for each call that takes it |
| Modules, compilation and caching | More `use` lines give more forms, so a new `use` may build the bridge again, as it does today |
| C interoperability | None: only headers that the compiler makes are concerned |
| Diagnostics | `pick` alone gives an error that lists the forms there are |
| Trust model and Lean model | `!` is one more fact that is taken from a Rust signature. `assumed.rust-crates` covers it |

## Alternatives

- **Leave them out.** A program can write a wrapper in a Rust crate of its own, which works today for all four.
- **Write the type at the call**, as `pick::<Counter>(&mut c)`. It reads better than `pick_Counter`, but the bridge would have to know the types of a program before the
  program is checked. It could come later beside the names.
- **Try every type of the crate.** `rand` alone would get several forms for each function, most of them unused.

## Prior art

[cxx](https://cxx.rs/) has arrays of a fixed length and no 128-bit integers, and a generic function needs an instance written by hand.

## Unresolved questions

Whether to accept the four additions is [the issue](../../issues/more-rust-functions.md). I recommend all four. They don't depend on each other, so they can be built and
accepted one by one, in the order of the table above.
