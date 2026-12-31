# 232. Proposed: more Rust functions cross (RFC 0232)

**This chapter is proposed by [RFC 0232](../design/rfcs/0232-more-rust-functions.md). Nikhil has
not accepted it, and nothing of it is built.** It adds to [chapter 228](228-proposed-rust-crates.md).

r[rust.types.wide]
`i128` and `u128` cross as the types of the same name, wherever an integer that isn't in a slice does. A slice of
them doesn't cross.

r[rust.types.arrays]
An array `[T; N]` whose length is a number in Rust's signature is `[T; N]` in Proverb and is copied at each call, if `T` is an integer, a float,
a `bool`, a `char`, a type that is copied (`rust.types.copied`) or again such an array. It may be a field of a type that is copied. A reference to one follows
`rust.references.copied`. A function whose own constant parameter is the length is left out.

r[rust.never]
The type `!` is `!` in Proverb, as the result of a function or inside it, as in `Result<u32, !>`. That there is no such value is what Rust's type says, and is
trusted as `assumed.rust-crates` is.

r[rust.instances.more]
After the types of `rust.instances`, a type parameter of a function may also be `char`, `i8`, `u8`, `i16`, `u16`, `i128` or `u128`, in this order.

If the bounds allow none of these types nor those of `rust.instances`, two others are tried:

1. Where the bounds ask for an `Iterator` or `IntoIterator` whose items have the type `X`, `Vec<X>` or, for an `Iterator`, `std::vec::IntoIter<X>`.
   This is the Rust type, a handle.
2. Each handle type without type parameters that a `use` of the package names, by value, if the bounds allow it.

The function has one form for each, and every such form has the type's name added, as `random_ThreadRng`, also if there is only one. So a `use` that is added later
changes no name. Two parameters may be undecided by `rust.instances` if one of them is decided here.

## Existing rules that this chapter would revise

| Rule | Revision |
|---|---|
| `rust.unsupported` (RFC 0228) | without `i128` and `u128`, and "a function with two undecided type parameters" gains "after `rust.instances.more`" |
| `rust.types.copied` (RFC 0228) | a field may also be an array of `rust.types.arrays` |
| `rust.instances` (RFC 0228) | its list of types goes on in `rust.instances.more` |
