# RFC 0232: More Rust functions cross

- **Status:** draft
- **Issue:** issues/more-rust-functions.md
- **Supersedes:** none

## Summary

RFC 0228 leaves a Rust function out if a type in it has no form in Proverb. This RFC adds forms for four groups: 128-bit integers, arrays of a fixed
length, the type `!`, and type parameters that only another Rust type can fill. Accepting it authorizes building these in the bridge. Only
`rust.instances.into` is built. The examples of the other rules can't pass yet, and a rejected one may pass today only because the function doesn't cross at all.

## Motivation

In a survey of 15 popular crates, 3,708 of 4,834 functions cross, which is 77%. `sha2` isn't counted, since it has thousands of aliases for numbers. These are
the reasons for the others that this RFC is about:

| Reason | Functions | Where |
|---|---:|---|
| A type parameter that none of the listed types can fill | 248 | `rayon` 79, `rand` 56, `clap` 54 |
| `i128` or `u128` | 79 | Tokio 72, `uuid` 7 |
| An array of a fixed length | about 26 | mostly `uuid` |
| `!` | 13 | `rand` 12, as in `Result<u32, !>`, and `clap` 1 |

The numbers are upper bounds, since a function may have a second reason to be left out. Going by the bounds of the type parameters, this RFC can help about 120 of
the 248: 74 take something that a handle can be, such as `R: Rng` or `B: BufMut`, and 46 take an iterator, 38 of them in `clap`. It doesn't help `rayon`, whose
own types all have parameters. The largest group isn't part of this RFC, 336 functions that take a closure which Rust keeps or sends to other threads, 325 of them in
`rayon`. The other 424 functions have reasons that nobody has grouped yet.

## Design

```proverb-loose
use rust::rand::{ThreadRng, rng};
use rust::rand::seq::index::sample_ThreadRng;

let id = Uuid::from_u128(5u128);
let bytes = id.into_bytes();                      // [u8; 16]
let mut r = rng();
let three = sample_ThreadRng(&mut r, 10, 3);      // three of the numbers below 10
```

`ThreadRng` belongs to its thread, so by `rust.threads.stay` it has the thread in its type, and a function that uses it borrows `&Current`.

**128-bit integers** cross as two halves in C, so the C types of the two sides needn't agree. A slice would need the same alignment in both
languages, so it stays out.

**Arrays** are copied. The array behind a returned reference is copied too, which covers `Uuid::as_bytes`. In C an array is a struct with one field, and an empty
array crosses without data.

**A struct with such a field stays a handle.** If it were copied, as a struct of small numbers is, its methods that take `&mut self` would no longer cross, and each
call would copy the whole array.

**`!`** lets a program end a branch with such a call, as with `abort()`. `rand` uses it for an error that can't happen, in `try_next_u32`.

**Type parameters.** RFC 0228 tries nine types, which is enough for `impl AsRef<str>` but not for `R: Rng`. The types that a program names with `use` are few, and
naming one is a clear sign that the program wants it, so these are tried. A form for such a type always has the type in its name. If it had the plain name, a second `use` could
change which type `pick` takes. It is tried even if a number fits too. Otherwise a new version of a crate that adds `impl Source for u32` would take
`pick_Counter` away.

**The permissions of such a form** are all of `Rust`. The author of `pick` can't know what `Counter` does, so what the author states can't cover it.

**The other simple types** come after the nine, so no plain name that exists today gets another type.

## Rules

| Rule | Examples |
|---|---|
| `rust.types.wide` | `litmus-packages/more-rust/wide-integers.accept.json`, `litmus-packages/more-rust/slice-of-wide-integers.reject.json` |
| `rust.types.arrays` | `litmus-packages/more-rust/fixed-array.accept.json`, `litmus-packages/more-rust/array-in-a-struct.accept.json`, `litmus-packages/more-rust/array-of-handles.reject.json` |
| `rust.never` | `litmus-packages/more-rust/never-returns.accept.json`, `litmus-packages/more-rust/error-that-cannot-happen.accept.json`, `litmus-packages/more-rust/parameter-without-values.reject.json` |
| `rust.instances.simple` | `litmus-packages/more-rust/byte-for-a-type.accept.json` |
| `rust.instances.into` | `litmus-packages/more-rust/type-converted-into.accept.json` |
| `rust.instances.named` | `litmus-packages/more-rust/type-that-the-program-names.accept.json`, `litmus-packages/more-rust/type-that-nobody-names.reject.json`, `litmus-packages/more-rust/named-type-needs-all-rights.reject.json` |
| `rust.instances.items` | `litmus-packages/more-rust/list-for-an-iterator.accept.json`, `litmus-packages/more-rust/list-has-no-plain-name.reject.json` |
| `rust.instances.clash` | `litmus-packages/more-rust/item-keeps-its-name.accept.json` |

`rust.instances.simple`, `rust.instances.into` and `rust.instances.clash` have only accepted examples. The first two add forms, and the last decides between two.

The bridge already does what `rust.instances.into` says, which the text of RFC 0228 doesn't. The chapter ends with the rules that would change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | More items of a Rust crate can be named. No existing name changes, and no function that crosses today is lost |
| Contracts, logic and proofs | A call that returns `!` ends its branch. Nothing else is known of a result |
| Ownership and permissions | A form for a type that the package names needs `&Rust`, whatever the function states |
| Erasure and runtime behavior | An array is copied twice for each call that takes it |
| Modules, compilation and caching | More `use` lines give more forms, so a new `use` may build the bridge again, as it does today. Removing the `use` of a type in one file can take a name away in another |
| C interoperability | None: only headers that the compiler makes are concerned |
| Diagnostics | An unknown form such as `pick_Counter` gives an error that names the missing `use` |
| Trust model and Lean model | `!` is one more fact that is taken from a Rust signature. `assumed.rust-crates` covers it. `trusted.rust-bridge` gains that such a function isn't returned from |

## Alternatives

- **Leave them out.** A program can write a wrapper in a Rust crate of its own, which works today for all four.
- **Write the type at the call**, as `pick::<Counter>(&mut c)`. It reads better than `pick_Counter`, but the bridge would have to know the types of a program before the
  program is checked. It could come later beside the names.
- **Try every type of the crate.** `rand` alone would get several forms for each function, most of them unused.

## Prior art

[cxx](https://cxx.rs/) has arrays of a fixed length and no 128-bit integers, and a generic function needs an instance written by hand.

## Unresolved questions

Whether to accept the four additions is [the issue](../../issues/more-rust-functions.md). I recommend all four. The first three can be built one by one. Type parameters should come last,
and before they are built, a trial should count how many of the 120 functions really cross.

Types with lifetimes, such as an iterator that borrows, are left out for a type parameter. So are types that implement a trait only by reference, such as `Read` for `&File`.
