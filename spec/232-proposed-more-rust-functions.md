# 232. Proposed: more Rust functions cross (RFC 0232)

**This chapter is proposed by [RFC 0232](../design/rfcs/0232-more-rust-functions.md). Nikhil has
not accepted it, and only what `rust.instances.into` says is built.** It adds to [chapter 228](228-proposed-rust-crates.md).

r[rust.types.wide]
`i128` and `u128` cross as the types of the same name, in a parameter, a result, and in a tuple, an `Option` or a `Result` there. A slice of them doesn't cross. A struct or
an enum with such a field is a handle, as it is without this rule.

r[rust.types.arrays]
An array `[T; N]` is `[T; N]` in Proverb and is copied at each call, in the places that `rust.types.wide` names. `T` is an integer, a float, a `bool`, a `char`, a type
that is copied (`rust.types.copied`) or again such an array. `N` is what rustc evaluates the length to for the program's target. If the length depends on a constant
parameter that the types of the call don't decide, the function is left out. A reference to an array in a parameter follows `rust.references.copied`. An array
behind a shared reference that Rust returns is copied, so its lifetime doesn't count. A struct or an enum with a field that is an array is a handle, as it is without this rule.

r[rust.never]
The type `!` is `!` in Proverb, as the result of a function or inside it, as in `Result<u32, !>`. That there is no such value is what Rust's type says, and is
trusted as `assumed.rust-crates` is. A function with a parameter whose type contains `!` is left out. A callback or a method of a trait may return `!`, and is then checked
as any Proverb function that does.

r[rust.instances.simple]
The list of types in `rust.instances` goes on with `char`, `i8`, `u8`, `i16`, `u16`, `isize`, `f32`, `i128` and `u128`, in this order, for a type parameter of a function. As
there, the first type of the whole list that the bounds allow has the function's name.

r[rust.instances.into]
Where the bounds ask for `Into<X>`, and `X` is a type without parameters, `X` itself is tried after the list.

r[rust.instances.named]
A type parameter of a function that has a bound besides `Sized` may also be a type that the package names with a `use` of Rust items, if it is a handle without type parameters
and lifetimes, or a `pub type` for one, and the bounds allow it by value. It doesn't matter which file has the `use`, nor whether a type of the list fits too. The form has the name of the type
in Rust added, as `pick_Counter`, not that of an alias in the `use`.

Such a form runs code of a type that the function's author doesn't know. So it needs `&Rust`, whatever `#[proverb::needs(..)]` on the function lists, and `&mut Suspend` too
if that is listed.

r[rust.instances.items]
Where a function's only undecided type parameter, but for one that stands for its items, has the bound `IntoIterator` or `Iterator`, one form takes `Vec<X>`, or `std::vec::IntoIter<X>` for `Iterator`. `X` is the type of the items,
or, if that is a type parameter, the first type without a lifetime that `rust.instances`, `rust.instances.simple` or `rust.instances.into` gives for it. The form has `Vec` added to its name,
as `args_Vec`. The `Vec` is Rust's, a handle.

r[rust.instances.clash]
A Rust item keeps its name. A form whose name an item or an earlier form has is left out, with that as the reason.

## Existing rules that this chapter would revise

| Rule | Revision |
|---|---|
| `rust.types.copied` (RFC 0228) | the integers that a copied type may hold are those of at most 64 bits, and the types that cross under the same name gain arrays and `!` |
| `rust.types.slices` (RFC 0228) | "an integer that crosses" becomes "an integer of at most 64 bits" |
| `rust.references.copied` (RFC 0228) | it holds for arrays too, in parameters and in results |
| `rust.instances` (RFC 0228) | its list goes on in `rust.instances.simple`, and a type whose arguments give no name, as `Vec<[u8; 16]>`, needs a `pub type` |
| `rust.rights.stated` (RFC 0228) | gains the exception of `rust.instances.named` |
| `rust.unsupported` (RFC 0228) | without `i128` and `u128`. "Constant parameters" means those that the call doesn't decide. "A function with two undecided type parameters" gains the exception of `rust.instances.items` |
| `trusted.rust-bridge` (`design/TRUST.md`) | gains "that a function whose result is `!` is not returned from" |
