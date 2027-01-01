# 232. Proposed: more Rust functions cross (RFC 0232)

**This chapter is proposed by [RFC 0232](../design/rfcs/0232-more-rust-functions.md). Nikhil has
not accepted it, and only what `rust.instances.into` says is built.** It adds to [chapter 228](228-proposed-rust-crates.md).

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

r[rust.instances.into]
Where the bounds of a type parameter ask for `Into<X>`, and `X` is a type without parameters, `X` is one more type of the list of `rust.instances`, after `String`.

r[rust.instances.simple]
After that, the list goes on with `char`, `i8`, `u8`, `i16`, `u16`, `isize`, `f32`, `i128` and `u128`, in this order.

r[rust.instances.full]
The form for a type of the list also has the name with the type added, as `get_u32`, if it has the function's own name. A program that uses this name keeps its type when a new
version of the crate allows more types.

r[rust.instances.items]
Where a type parameter has the bound `IntoIterator` or `Iterator`, and the bounds say which type its items have, it may be Rust's `Vec<X>`, or `std::vec::IntoIter<X>` if the bound
is `Iterator`, if the bounds allow that. `X` is the type of the items. If that is a type parameter itself, there is one form for each type of its list. An `X` with a lifetime gives no form.
The form always has the `Vec` and its `X` added to its name, as `args_Vec_Arg`.

r[rust.instances.named]
A type parameter that has a bound besides `Sized` may also be a type that the package names with a `use` of Rust items, if it is a handle whose type in Rust has no parameters and no lifetimes, and the
bounds allow it by value. It doesn't matter which file has the `use`, nor whether a type of the list fits too. A type of the list gets no second form by this rule. The form always has the
type's name in Rust added to its own, as `pick_Counter`, also if the `use` gives the type an alias.

r[rust.instances.clash]
A Rust item that crosses keeps its name, and a form by another rule comes before one by `rust.instances.named`. If two types that the package names would give one name, neither
form exists, and a use of the name is an error that says so.

r[rust.instances.two]
A function with two undecided type parameters is left out, unless one of them is for the items of the other (`rust.instances.items`).

## Existing rules that this chapter would revise

These are the sentences as they would read. All of them are in RFC 0228's chapter.

| Rule | New text |
|---|---|
| `rust.types.copied` | "if each field is an integer of at most 64 bits, a float, a `bool` or again such a type". "Integers, floats, `bool`, `char`, `!`, tuples, arrays, `Option` and `Result` cross as the types of the same name" |
| `rust.types.slices` | "if `T` is an integer of at most 64 bits, `f32`, `f64`, `bool` or `char`" |
| `rust.references.copied` | "A reference to a type that is copied (`rust.types.copied`), to an integer of any size or to an array (`rust.types.arrays`), in a parameter, is one to a copy made for the call." "A number, a `bool`, a `char` or an array of these behind a reference that Rust returns is copied" |
| `rust.rights.stated` | added: "The list doesn't count if a type that stands for a type parameter, of the function or of the type it belongs to, has a part from a crate other than the function's own and Rust's `std`. The function then needs `&Rust`, and `&mut Suspend` too if the list has it." |
| `rust.unsupported` | "a constant parameter of the function itself" in place of "constant parameters". Without "`i128` and `u128`" and without "a function with two undecided type parameters", which `rust.instances.two` covers |

In `design/TRUST.md`, `trusted.rust-bridge` gains "that a function whose result is `!` is not returned from", and `assumed.rust-crates` gains "a type without values has none".
