# 234. Proposed: generic Rust functions and types (RFC 0234)

**This chapter is from [RFC 0234](../design/rfcs/0234-generic-rust-functions.md), which isn't accepted yet.** It adds to [chapter 228](228-proposed-rust-crates.md), and its last section changes some rules there. It assumes references as in Rust
([RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192) and [RFC 0229](https://github.com/nikhilgarg28/proverb/pull/1201)) and cells ([chapter 217](217-proposed-cells.md)), all accepted.

A *program type* is a type that isn't from a Rust crate: a struct, enum or closure of the program, and also `String`, `Option<T>` or a tuple of Proverb. Numbers, `bool`, `char`, `str` and `&T` are the same types in both languages.

## Generic functions and types

r[rust.generic]
A Rust function or method with type parameters is generic in Proverb, with the same parameters in the same order. Each has the bound `Type + ?Discard` and the bounds that Rust states, also those on other types, as
`StandardUniform: Distribution<T>`. A parameter with `?Sized` in Rust can also be `str` or a slice, behind a reference. An `impl Trait` in a parameter is a type parameter after the named ones. The names that `rust.instances` makes, as `get_usize`, go away.

r[rust.generic.type]
A generic Rust type is generic in Proverb, with the same name and parameters. A method is there for the arguments for which Rust has it. Where no value determines an argument, as in `HashMap::new()`, the program writes
its type. A parameter with a default in Rust is left out, and has that default. Rust's ranges, as `Range<u32>`, have a function `new`, since they have none in Rust.

r[rust.generic.types]
`rust::prelude` is a module that the compiler makes. It has `Type`, `Rust` and the traits of Rust's own prelude. Only the compiler implements `Type`. It is implemented for Rust's types and for the types that are the same in both languages, if their arguments have it. It
is implemented for a program type if

- neither it nor an argument of it, at any depth, has a logical argument, and it is no `Any` type;
- its values may be lost: it isn't linear, and its `Drop`, if it has one, needs at most `&Rust`, needs nothing with `&mut` and gives nothing;
- it has no lifetime, or [rust.generic.implement.lifetimes] holds for it.

r[rust.generic.instances]
The program's Rust code has one instance for each choice of type arguments that the program uses, in packages it depends on too, in every build mode. `proverb check` of a program has rustc check them.
If rustc refuses one, that is an error at a call that uses it, and it names the function and the types. A type that a program gets by taking an `Any` apart is no argument.

## Values

r[rust.generic.bytes]
A type argument has the same size, alignment and bytes in both languages. So `T`, `&T`, `&mut T`, `&[T]` and `&mut [T]` cross as they are, in parameters and results and with their lifetimes, and a value may be moved, swapped or dropped on either side. In Rust, a program type is
a type of its own, which has `Send` and `Sync` if the program type has `Send`, and `Copy` if it is `Copy`. Its bytes lie in an `UnsafeCell` if it holds a cell ([cell.holds](217-proposed-cells.md)).

An `Option`, `Result` or tuple in a signature crosses by conversion, as `rust.types` says, and what lies in it crosses by this rule. Behind a reference, in a slice or as a type argument, it is Rust's type: `rust_std::option::Option<T>`. So is a `String`: a function that returns a
`HashMap<String, u32>` in Rust returns a `HashMap<rust_std::string::String, u32>`, and a program's own `HashMap<String, u32>` is another type, whose keys are Proverb's strings. Both kinds of string have functions to convert them.

r[rust.generic.values]
A value of a Rust type lies in the program's place itself, and no longer behind a pointer. It lies there as the content of a cell that the bridge keeps private. No right to that cell, and no claim, ever exists, and only Rust's functions use the content. So the value's snapshot says which value it is, and nothing is known of its content. Its bytes can't be read or made by the program. Two such values may be swapped and moved as any.
A type that is pinned in Rust is moved only before it is pinned, since safe Rust code has only a `Pin` to it afterwards.

r[rust.generic.sizes]
The compiler and rustc work out the sizes together. Each starts with no size for the other's types, and they exchange what they found until nothing changes. A type that holds itself without a pointer is an error. The bridge has a check of each size and alignment that both used, which rustc evaluates.

## Traits

r[rust.generic.bounds]
Each Rust trait in a bound is a trait in Proverb, without contracts and laws, and is never the same as one of Proverb's `std`. Its methods need `&Rust`. For Rust's types and those that are the same in both languages it is implemented exactly if rustc says that Rust implements it. For a generic
type this has the bounds of Rust's own implementation. Where Rust has an implementation for every type with some other trait, as `Into` from `From`, Proverb has one for each concrete type, and generic code states the bound that it uses. A bound by a trait with a member
that has no form in Proverb is stated without that member.

r[rust.generic.implement]
A program may implement a Rust trait for its own types, if the trait isn't `unsafe` to implement, isn't `Copy` or `Drop`, and each member without a default has a form in Proverb. rustc checks the same implementation for the type's Rust form, so one that overlaps one of Rust's is an error.
A method needs at most `&Rust`, which Rust lends whenever it calls one. Such a method counts as Rust code: it may run wherever Rust code may, on any thread if the type has `Send`, and after the call that gave Rust the value.
Proverb's `std` implements the traits of Rust's prelude, `Hash`, `Ord`, `Debug`, `Display` and `Borrow<str>` for its own types where Rust has them for the like.

r[rust.generic.implement.lifetimes]
An implementation that names a lifetime, in the type or in an argument of the trait, can be used by Rust only if each of its methods has a parameter, by value or by reference, whose type names all of them. While Rust has such a value, rustc ensures that the lifetime hasn't
ended. So the method has what [refs.alive](https://github.com/nikhilgarg28/proverb/pull/1192) asks for. A type with a lifetime and an implementation without this has no `Type`.

r[rust.generic.picked]
Where Rust chooses a type parameter of a method that the program implements, as `H` in `hash<H: Hasher>`, the program's method is compiled once. It gets a value of one type, made by the compiler, that stands for every choice. It holds a pointer to the
value and to a table of the methods that the program uses. Rust fills the table for each `H`. Types that belong to `H`, as `S::Ok`, are such types too. The program can't tell which type it was. If a member of the bound has no form in Proverb, it isn't there.

## Lifetimes, keeping and threads

r[rust.generic.lifetimes]
`rust.references.checked` holds for each generic function with its type parameters, and not only for its instances. If rustc accepts the function when nothing is known of `T` but its bounds and what the types of the signature say, `T` may have
lifetimes. If it asks for more, as `T: 'static` or `T: 'a`, also by a supertrait such as `Any`, `T` has the bound `Closed`, and rustc is told `T: 'static`. If it still refuses, the function is left out.

r[rust.generic.kept]
Rust may keep a closure or a value that implements a trait, and may use it on other threads. So `Fn`, `FnMut` and `FnOnce` parameters are type parameters as others are, and the argument is a `move` closure ([fn.closure.move](04-functions.md)) that needs at most `&Rust`. A closure without `move` can be given too, if the result doesn't mention its type and Rust asks for neither `Send`, `Sync` nor `'static`. It then is a borrow for the call, as `rust.callbacks` says. A Rust bound `Send` or `Sync` is the bound `Send`. What Rust may keep without a
lifetime has the bound `Closed`, by [rust.generic.lifetimes]. A `Box<dyn Trait>` parameter takes any value with the trait and those bounds.

r[rust.generic.needs]
`Type` has an associated type `Needs: Fungible + ?Discard`, which is what using and dropping a value of the type needs besides `&Rust` and its lifetimes: `Current<t>` for a Rust type that stays on its thread
(`rust.threads.stay`), and `()` otherwise. For a type with arguments it is that of all of them. A generic Rust function needs `&T::Needs` for each parameter `T`, and a method also for those of its type. A generic function that returns a future or states `Suspend` has the bound `Send` on each parameter. It is left out if rustc can't show that the future is
then `Send`. A generic Rust type that isn't `Send` even where its arguments are, as `Rc<T>`, has the parameter `t` of `rust.threads.stay` after its own. An instance that lacks `Send` for another reason isn't allowed.

r[rust.generic.stated]
A function or method with a type parameter, its own or its type's, needs `&Rust`, whatever it states with `#[proverb::needs(..)]`, and `&mut Suspend` if it states `Suspend`. For other functions a list also covers
the code that is reached through a `dyn` value or a pointer to a function, a program's too. If a type parameter of some function can supply that code, the list has `Rust`.

## Existing rules that this chapter revises

`foreign.borrow`, as RFC 0217 changes it, has one exception: a function that the bridge declares may use the content of a cell that holds a Rust value without a right in its declaration. The others are in RFC 0228's chapter.

| Rule | Change |
|---|---|
| `rust.types` and the rules on handles | A Rust value lies in place, as `rust.generic.values` says. Where the chapter says "handle", read "value of a Rust type" |
| `rust.types.slices` | A slice of any type crosses, by `rust.generic.bytes` |
| `rust.instances` | Goes |
| `rust.names`, `rust.rights` | `prelude` is no crate, and `Rust` is in it |
| `rust.references` | A lifetime of Rust is a lifetime of Proverb, and a reference is one |
| `rust.references.copied` | Goes. A reference to a copied type crosses as it is |
| `rust.references.mut` | Goes. A returned `&mut T` is a `&mut T` |
| `rust.references.checked` | The function that is checked has the order between lifetimes that `&'a X<'b>` says by `refs.alive` |
| `rust.drop` | A Rust type has a `Drop` that uses its lifetimes, unless rustc says that the destructor can't read them |
| `rust.rights.stated` | As `rust.generic.stated` says |
| `rust.async` | A generic function is left out if its future isn't `Send` |
| `rust.callbacks` | `Send`, `Sync`, `'static`, `FnOnce` and `Box<dyn Trait>` are allowed, by `rust.generic.kept` |
| `rust.threads.stay` | The place of `t` in a generic type |
| `rust.unsupported` | A function may have several type parameters that nothing decides, and a callback may take and return a value of a Rust type |
