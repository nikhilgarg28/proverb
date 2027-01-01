# RFC 0232: More Rust functions cross

- **Status:** accepted
- **Issue:** issues/more-rust-functions.md
- **Supersedes:** none

## Summary

RFC 0228 leaves a Rust function out if a type in it has no form in Proverb. This RFC adds forms for three groups: 128-bit integers, arrays of a fixed
length, and the type `!`.

## Motivation

In a survey of 15 popular crates, 3,708 of 4,834 functions cross, which is 77%. `sha2` isn't counted, since it has thousands of aliases for numbers. These are
the reasons for the others that this RFC is about:

| Reason | Functions | Where |
|---|---:|---|
| `i128` or `u128` | 79 | Tokio 72, `uuid` 7 |
| An array of a fixed length | about 26 | mostly `uuid` |
| `!` | 13 | `rand` 12, as in `Result<u32, !>`, and `clap` 1 |

The numbers are upper bounds, since a function may have a second reason to be left out. Two larger groups aren't part of this RFC: 336 functions that take a closure which
Rust keeps or sends to other threads, and 248 with a type parameter that no listed type can fill. [Those](../../issues/rust-type-parameters.md) get an RFC of their own.

## Design

```proverb-loose
use rust::uuid::Uuid;

let id = Uuid::from_u128(5u128);
let bytes = id.into_bytes();      // [u8; 16]
```

**128-bit integers** cross as two halves in C, so the C types of the two sides needn't agree. A slice would need the same alignment in both
languages, so it stays out.

**Arrays** are copied. The array behind a returned reference is copied too, which covers `Uuid::as_bytes`. In C an array is a struct with one field, and an empty
array crosses without data.

**A struct with such a field stays a handle.** If it were copied, as a struct of small numbers is, its methods that take `&mut self` would no longer cross, and each
call would copy the whole array.

**`!`** lets a program end a branch with such a call, as with `abort()`. `rand` uses it for an error that can't happen, in `try_next_u32`. Since Rust 1.100
`Infallible` is the same type.

## Rules

| Rule | Examples |
|---|---|
| `rust.types.wide` | `litmus-packages/more-rust/wide-integers.accept.json`, `litmus-packages/more-rust/slice-of-wide-integers.reject.json` |
| `rust.types.arrays` | `litmus-packages/more-rust/fixed-array.accept.json`, `litmus-packages/more-rust/array-in-a-struct.accept.json`, `litmus-packages/more-rust/array-of-handles.reject.json` |
| `rust.never` | `litmus-packages/more-rust/never-returns.accept.json`, `litmus-packages/more-rust/error-that-cannot-happen.accept.json`, `litmus-packages/more-rust/parameter-without-values.reject.json` |

The chapter ends with the new text of the rules that change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | More items of a Rust crate can be named. No existing name changes, and no function that crosses today is lost |
| Contracts, logic and proofs | A call that returns `!` ends its branch. Nothing else is known of a result |
| Ownership and permissions | None |
| Erasure and runtime behavior | An array is copied twice for each call that takes it |
| Modules, compilation and caching | None |
| C interoperability | None: only headers that the compiler makes are concerned |
| Diagnostics | Fewer functions are reported as left out |
| Trust model and Lean model | `!` is one more fact that is taken from a Rust signature. `assumed.rust-crates` covers it. `trusted.rust-bridge` gains that such a function isn't returned from. Both rows have that text now |

## Alternatives

- **Leave them out.** A program can write a wrapper in a Rust crate of its own, which works today for all three.
- **Copy structs with such a field**, as structs of small numbers are. Functions that cross today would be lost.

## Prior art

[cxx](https://cxx.rs/) has arrays of a fixed length and no 128-bit integers.

## Unresolved questions

None.
