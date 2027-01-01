# 234. Proposed: generic Rust functions and types (RFC 0234)

**This chapter is from [RFC 0234](../design/rfcs/0234-generic-rust-functions.md), which isn't accepted yet.** It adds to [chapter 228](228-proposed-rust-crates.md). It assumes references as in Rust ([RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192)
and [RFC 0229](https://github.com/nikhilgarg28/proverb/pull/1201)), which Nikhil accepted on 2027-01-01.

r[rust.generic]
A Rust function or method with type parameters is generic in Proverb, with the same parameters in the same order. Each has the bound `Type + ?Discard` and the bounds that Rust
states, also those on other types, as `StandardUniform: Distribution<T>`. A parameter with `?Sized` in Rust can also be `str`, behind `&`. Two kinds of parameters aren't generic. One bounded by `Fn`, `FnMut` or `FnOnce` follows
`rust.callbacks`. One that is bounded by `AsRef`, `Into`, `ToString` or `ToOwned` and that `&str` can fill keeps the forms of `rust.instances`. The other names that `rust.instances` makes, as `get_usize`, go away.
An `impl Trait` in a parameter is a type parameter after the named ones.

r[rust.generic.types]
`rust::prelude` is a module that the compiler makes. It has `Type`, `Handle`, `Element`, `Ref`, `RefMut`, `Rust` and the traits of Rust's own prelude. Only the compiler implements the first three. These types have it. A *value* is a number, a `bool`, a `char`, a `String`, a type that is copied (`rust.types.copied`), or an `Option`, `Result`, tuple or array of values. A
handle has `Type` if it has no lifetime parameter and its type arguments have `Type`. No other type has it: none that the program declares, and no `Option`, `Result` or tuple with a handle inside. An argument is never `&X` or `&mut X`.

r[rust.generic.type]
A generic Rust type is a generic handle type of the same name, with the same parameters. A method is there for the arguments for which Rust has it. Where no
value determines an argument, as in `HashMap::new()`, the program writes its type. A parameter with a default in Rust is left out, and has that default. An instance in a signature whose arguments lack `Type`, as
`Vec<Match<'h>>`, stays a handle of its own, as `rust.instances` says, with the methods that don't need `Type`. A generic handle that isn't `Send` even where its arguments are, as `Rc<T>`, has the parameter `t` of
`rust.threads.stay` after its own, and `Current<t>` in its `Needs`. An instance that lacks `Send` for another reason isn't allowed.
Rust's ranges, as `Range<u32>`, have a function `new`, since they have none in Rust.

r[rust.generic.borrows]
Where `T` is a value, a `&T` that Rust takes is one to a copy made for the call, and a `&mut T` is one to a copy that is moved back after it. If the lifetime of either occurs elsewhere in the signature, so that
Rust could keep it, `T` has the bound `rust::prelude::Handle`, which the handles with `Type` have. What Rust returns as `&'a T` is `<T as Type>::Lent<'a>`:
`&'a T` itself for an integer of at most 64 bits, `f32`, `f64`, `bool` or `char`, `&'a str` for a `String`, `rust::prelude::Ref<'a, T>` for a handle, and a copy for any other value. What it returns as `&'a mut T` is
`<T as Type>::LentMut<'a>`: `&'a mut T` itself for the same numbers, `bool` and `char`, and `rust::prelude::RefMut<'a, T>` otherwise. A callback that Rust gives a `&mut T` gets a `LentMut` too.

r[rust.generic.borrows.handles]
`rust::prelude::Ref<'a, T>` is `Copy` and implements `Deref`, so `r.len()` and `&*r` work. `rust::prelude::RefMut<'a, T>` never gives a place or a `&mut T`, since the program could then put another handle there and keep the one that Rust
owns. For a handle it has the methods that `rust.references.mut` says. Its `get(&self)` lends what is there for the borrow of `self` only, and is a copy for a value other than a `String`. Its `set(&mut self, v: T)` drops the old value. Each
of these needs `&Rust` and `&T::Needs`.

r[rust.generic.borrows.slices]
A slice of `T` in a parameter or a result crosses as `rust.types.slices` says, and `T` then has the bound `rust::prelude::Element`, which
integers of at most 64 bits, `f32`, `f64`, `bool` and `char` have.

r[rust.generic.lifetimes]
`rust.references.checked` holds for each generic function, with its type parameters, and not only for the instances. So rustc knows nothing of `T` there but its bounds, and that it is `'static`, which
`rust.generic.types` ensures.

r[rust.generic.bounds]
Each Rust trait in a bound is a trait in Proverb, without contracts and laws, and is never the same as one of Proverb's `std`. It is implemented for a type exactly if rustc says that Rust implements it. For a generic
type this has the bounds of Rust's own implementation. Where Rust has an implementation for every type with some other trait, as `Into` from `From`, Proverb has one for each concrete type, and generic code states the bound that it uses. A bound by a trait with a member
that has no form in Proverb is stated without that member. Except as `rust.callbacks` says, only the compiler implements these traits.

r[rust.generic.needs]
`Type` has an associated type `Needs: Fungible + ?Discard`, which is what using and dropping a value of the type needs besides `&Rust` and its lifetimes: `Current<t>` for a handle that stays on its thread
(`rust.threads.stay`), and `()` otherwise. For a type with arguments it is that of all of them. A generic Rust function needs `&T::Needs` for each parameter `T`, and a method also for those of its type. A bound `Send` of Rust is
one of Proverb. A generic function that returns a future or states `Suspend` has the bound `Send` on each parameter, which the bridge's check tells rustc as `Send + Sync`. It is left out if rustc can't show that the future is
then `Send`.

r[rust.generic.instances]
The program's Rust code has one instance for each choice of type arguments that the program uses, in packages it depends on too, in every build mode. `proverb check` of a program has rustc check them.
If rustc refuses one, that is an error at a call that uses it, and it names the function and the types. A type that a program gets by taking an `Any` apart is no argument.

r[rust.generic.stated]
A function or method with a type parameter, its own or its type's, needs `&Rust`, whatever it states with `#[proverb::needs(..)]`, and `&mut Suspend` if it states `Suspend`. For other functions a list also covers
the code that is reached through a `dyn` value or a pointer to a function. If a type parameter of some function can supply that code, the list has `Rust`.

## Existing rules that this chapter revises

All of them are in RFC 0228's chapter.

| Rule | Change |
|---|---|
| `rust.instances` | Holds only for instances whose arguments lack `Type`, and for the parameters that aren't generic |
| `rust.names`, `rust.rights` | `prelude` is no crate, and `Rust` is in it |
| `rust.references.copied` | A `&mut T` to a value crosses for a type parameter |
| `rust.references.mut` | A returned `&mut T` is a `LentMut` for a type parameter |
| `rust.rights.stated` | As `rust.generic.stated` says |
| `rust.async` | A generic function is left out if its future isn't `Send` |
| `rust.threads.stay` | The place of `t` in a generic handle |
| `rust.unsupported` | A function may have several type parameters that nothing decides |
