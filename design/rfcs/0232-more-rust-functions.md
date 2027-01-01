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

For the type parameters, a trial version of the bridge counted how many would cross under these rules: 101 of the 248. 63 take a type that the program names, 31
a `Vec` and 7 a `char`. For 22 of the 63, in Tokio, the program also has to list the crate `bytes`. The trial didn't build or run the functions. The other numbers are upper bounds, since a function
may have a second reason to be left out. `rayon` gains nothing. The largest group isn't part of this RFC, 336 functions that take a closure which Rust keeps or sends to other threads, 325 of them in
`rayon`. The other 424 functions have reasons that nobody has grouped yet.

## Design

```proverb-loose
use rust::rand::{ThreadRng, rng};
use rust::rand::seq::index::sample_ThreadRng;
use rust::uuid::Uuid;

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

**`!`** lets a program end a branch with such a call, as with `abort()`. `rand` uses it for an error that can't happen, in `try_next_u32`. Since Rust 1.100
`Infallible` is the same type.

**Type parameters** have three sources of types now:

| Source | Example | Name |
|---|---|---|
| The list: RFC 0228's nine, then `X` of `Into<X>`, then the other simple types | `number(Name::new(7))`, `number_u8(7u8)` | the first has the function's name, and each has one with its type |
| A `Vec` for an iterator | `command.args_Vec_Arg(args)` | always with the type |
| A handle that the program names with `use` | `sample_ThreadRng(&mut r, 10, 3)` | always with the type |

The list only grows at its end, so no name that exists today gets another type. A new version of a crate can still change the type of a plain name, by allowing a type that is earlier in the
list. That is so in RFC 0228 already. The name with the type is safe from it.

**Permissions.** A crate's author can state what a function needs, and the program trusts it. But the author of `pick` can't know what a type of another crate does
when `pick` calls it. So a stated list counts only if all types that stand for type parameters are from the author's crate or from `std`. This closes a gap in
RFC 0228 too, where a method of `Pool<Timer>` can have the same problem.

## Rules

| Rule | Examples |
|---|---|
| `rust.types.wide` | `litmus-packages/more-rust/wide-integers.accept.json`, `litmus-packages/more-rust/slice-of-wide-integers.reject.json` |
| `rust.types.arrays` | `litmus-packages/more-rust/fixed-array.accept.json`, `litmus-packages/more-rust/array-in-a-struct.accept.json`, `litmus-packages/more-rust/array-of-handles.reject.json` |
| `rust.never` | `litmus-packages/more-rust/never-returns.accept.json`, `litmus-packages/more-rust/error-that-cannot-happen.accept.json`, `litmus-packages/more-rust/parameter-without-values.reject.json` |
| `rust.instances.into` | `litmus-packages/more-rust/type-converted-into.accept.json` |
| `rust.instances.simple` | `litmus-packages/more-rust/byte-for-a-type.accept.json`, `litmus-packages/more-rust/byte-comes-after-into.accept.json` |
| `rust.instances.full` | `litmus-packages/more-rust/plain-name-and-full-name.accept.json` |
| `rust.instances.items` | `litmus-packages/more-rust/list-for-an-iterator.accept.json`, `litmus-packages/more-rust/list-has-no-plain-name.reject.json` |
| `rust.instances.named` | `litmus-packages/more-rust/type-that-the-program-names.accept.json`, `litmus-packages/more-rust/type-that-nobody-names.reject.json` |
| `rust.instances.clash` | `litmus-packages/more-rust/item-keeps-its-name.accept.json`, `litmus-packages/more-rust/two-types-with-one-name.reject.json` |
| `rust.instances.two` | `litmus-packages/more-rust/list-of-a-chosen-item.accept.json`, `litmus-packages/more-rust/two-open-parameters.reject.json` |
| `rust.rights.stated` | `litmus-packages/more-rust/stated-for-a-type-of-the-crate.accept.json`, `litmus-packages/more-rust/stated-for-a-type-of-another-crate.reject.json` |

`rust.instances.into`, `rust.instances.simple` and `rust.instances.full` have only accepted examples, since they only add forms.

The bridge already does what `rust.instances.into` says, which the text of RFC 0228 doesn't. Accepting this RFC approves that after the fact. The chapter ends with the new text of the rules that would change.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | More items of a Rust crate can be named. No existing name changes, and no function that crosses today is lost |
| Contracts, logic and proofs | A call that returns `!` ends its branch. Nothing else is known of a result |
| Ownership and permissions | A stated list of permissions doesn't count if a type parameter stands for a type of a third crate |
| Erasure and runtime behavior | An array is copied twice for each call that takes it |
| Modules, compilation and caching | More `use` lines give more forms, so a new `use` may build the bridge again, as it does today. Removing the `use` of a type in one file can take a name away in another |
| C interoperability | None: only headers that the compiler makes are concerned |
| Diagnostics | An unknown form such as `pick_Counter` gives an error that names the missing `use` |
| Trust model and Lean model | `!` is one more fact that is taken from a Rust signature. `assumed.rust-crates` covers it. `trusted.rust-bridge` gains that such a function isn't returned from. Both rows get that text when this is built |

## Alternatives

- **Leave them out.** A program can write a wrapper in a Rust crate of its own, which works today for all four.
- **Write the type at the call**, as `pick::<Counter>(&mut c)`. It reads better than `pick_Counter`, but the bridge would have to know the types of a program before the
  program is checked. It could come later beside the names.
- **Try every type of the crate.** `rand` alone would get several forms for each function, most of them unused.

## Prior art

[cxx](https://cxx.rs/) has arrays of a fixed length and no 128-bit integers, and a generic function needs an instance written by hand.

## Unresolved questions

Whether to accept the four additions is [the issue](../../issues/more-rust-functions.md). I recommend all four. The first three can be built one by one. Type parameters should come last.

Types with lifetimes, such as an iterator that borrows, are left out for a type parameter. So are types that implement a trait only by reference, such as `Read` for `&File`.

`base64` has six functions with an engine and a second parameter for the text, as `encode_engine(text, &engine)`. They stay out, since two parameters are undecided. A later rule could
take the first type of the list for the second.
