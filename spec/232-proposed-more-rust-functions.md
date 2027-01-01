# 232. Proposed: more Rust functions cross (RFC 0232)

**This chapter is from [RFC 0232](../design/rfcs/0232-more-rust-functions.md), which Nikhil
accepted on 2027-01-01. It is being built: `!` inside another type isn't.** It adds to [chapter 228](228-proposed-rust-crates.md).

r[rust.types.wide]
`i128` and `u128` cross as the types of the same name, as a parameter, as a result, and in a tuple, an `Option`, a `Result` or an array there. A slice of them doesn't
cross, nor does a callback that takes or returns one. A struct or an enum with such a field is a handle, as it is without this rule.

r[rust.types.arrays]
An array `[T; N]` is `[T; N]` in Proverb and is copied at each call, in the places that `rust.types.wide` names. `T` is an integer, a float, a `bool`, a `char`, a type
that is copied (`rust.types.copied`) or again such an array. `N` is what rustc evaluates the length to for the program's target. An array behind a reference follows
`rust.references.copied`. A callback that takes or returns an array doesn't cross. A struct or an enum with a field that is an array is a handle, as it is without this rule.

r[rust.never]
The type `!` is `!` in Proverb, as the result of a function or inside it, as in `Result<u32, !>`. That there is no such value is what Rust's type says, and is
trusted as `assumed.rust-crates` is. The same goes for an enum without variants. A function is left out if a parameter is `!`, or a tuple, an `Option`, a `Result` or an array with a `!` in it.
A `!` among the arguments of a handle's type doesn't matter. A callback or a method of a trait may return `!`, and is then checked as any Proverb function that does.

## Existing rules that this chapter revises

These are the sentences as they read now. All of them are in RFC 0228's chapter.

| Rule | New text |
|---|---|
| `rust.types.copied` | "if each field is an integer of at most 64 bits, a float, a `bool` or again such a type". "Integers, floats, `bool`, `char`, `!`, tuples, arrays, `Option` and `Result` cross as the types of the same name" |
| `rust.types.slices` | "if `T` is an integer of at most 64 bits, `f32`, `f64`, `bool` or `char`" |
| `rust.references.copied` | "A reference to a type that is copied (`rust.types.copied`), to an integer of any size or to an array (`rust.types.arrays`), in a parameter, is one to a copy made for the call." "A number, a `bool`, a `char` or an array of these behind a reference that Rust returns is copied" |
| `rust.unsupported` | "a constant parameter of the function itself" in place of "constant parameters". Without "`i128` and `u128`" |


