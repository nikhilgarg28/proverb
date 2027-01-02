# 234. Proposed: generic Rust functions and types (RFC 0234)

**This chapter is from [RFC 0234](../design/rfcs/0234-generic-rust-functions.md), which Nikhil
accepted on 2027-01-01. It isn't built yet.** It adds to [chapter 228](228-proposed-rust-crates.md), and its last section changes some rules there. It assumes references as in Rust
([RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192) and [RFC 0229](https://github.com/nikhilgarg28/proverb/pull/1201)) and cells ([chapter 217](217-proposed-cells.md)), all accepted.

A *program type* is a type that isn't from a Rust crate: a struct, enum or closure of the program, and also `String`, `Option<T>` or a tuple of Proverb. Numbers, `bool`, `char`, `str` and `&T` are the same types in both languages.

## Generic functions and types

r[rust.generic]
A Rust function or method with type parameters is generic in Proverb, with the same parameters in the same order. Each has the bound `Type` and the bounds that Rust states, also those on other types, as
`StandardUniform: Distribution<T>`. A parameter with `?Sized` in Rust can also be `str` or a slice, behind a reference. An `impl Trait` in a parameter is a type parameter after the named ones. The names that `rust.instances` makes, as `get_usize`, go away.

r[rust.generic.type]
A generic Rust type is generic in Proverb, with the same name and parameters. A method is there for the arguments for which Rust has it. Where no value determines an argument, as in `HashMap::new()`, the program writes
its type. A parameter with a default in Rust is left out, and has that default. Rust's ranges, as `Range<u32>`, have a function `new`, since they have none in Rust.

r[rust.generic.types]
`rust::prelude` is a module that the compiler makes. It has `Type`, `Rust` and the traits of Rust's own prelude. Only the compiler implements `Type`. A type parameter or an associated type with the bound `Type` is `?Discard`, and is `?Send` unless its bounds include both `Send` and `Sync` of Rust, also by a supertrait. Neither mark is written. `Drop` is a supertrait of it, which needs `&Rust` and `&Self::Needs` and gives nothing, so generic code can let go of a value. It is implemented for Rust's types and for the types that are the same in both languages, if their arguments have it. It
is implemented for a program type if

- no logical value other than a lifetime, or the thread of `rust.threads.stay`, is in the type's arguments at any depth, in the types that a closure captures or in what stands behind a `Some`, and the body of a closure mentions no open name ([gen.any.closed](23-trait-values.md)) but
  lifetimes and those of its captures. The fields of a declared type aren't looked into, since their logical values are the same for each use of the type;
- it is no `Any` type, and no proof or permission;
- its values may be lost: it isn't linear, and its `Drop`, if it has one, needs at most `&Rust`, needs nothing with `&mut` and gives nothing.

A copied enum (`rust.types.copied`) has `Type` if none of its variants has fields, and a copied struct if each of its fields has. The others cross by value, and behind a reference as `rust.references.copied` says.

r[rust.generic.instances]
The program's Rust code has one instance for each choice of type arguments that the program uses, in packages it depends on too, in every build mode. `proverb check` of a program has rustc check them, as `cargo check` does. What rustc finds only when it generates
code, as a `const` assertion on the size of `T`, is an error of a build. If rustc refuses an instance, that is an error at a call that uses it, and it names the function and the types. A type that a program gets by taking an `Any` apart is no argument.

## Values

r[rust.generic.bytes]
A type argument has the same size, alignment and bytes in both languages. So `T`, `&T`, `&mut T`, `&[T]` and `&mut [T]` cross as they are, in parameters and results and with their lifetimes, and a value may be moved, swapped or dropped on either side. In Rust, a program type is
a type of its own, which has `Send` and `Sync` if the program type has `Send`, and `Copy` if it is `Copy`. Its bytes may be uninitialized for Rust, which moves each of them as it is, and they lie in an `UnsafeCell` if it holds a cell ([cell.holds](217-proposed-cells.md)).

An `Option`, `Result` or tuple in a signature crosses by conversion, as `rust.types` says, and what lies in it crosses by this rule. Behind a reference, in a slice or as a type argument, it is Rust's type: `rust::std::option::Option<T>`, and `rust::prelude::Tuple2<A, B>` and so on for tuples. What is converted is what the signature writes, with each `Option`, `Result` and tuple that lies directly in another.
A type argument or an associated type isn't looked into. Each of Rust's types has functions to convert it. So is a `String` Rust's own there: a function that returns a
`HashMap<String, u32>` in Rust returns a `HashMap<rust::std::string::String, u32>`, and a program's own `HashMap<String, u32>` is another type, whose keys are Proverb's strings. Both kinds of string have functions to convert them.

r[rust.generic.values]
A value of a Rust type lies in the program's place itself, and no longer behind a pointer. It lies there as the content of a cell that the bridge keeps private. No right to that cell, and no claim, ever exists, and only Rust's functions use the content. So the value's snapshot says which value it is, and nothing is known of its content. Its bytes can't be read or made by the program. Two such values may be swapped and moved as any.
A type that is pinned in Rust is moved only before it is pinned, since safe Rust code has only a `Pin` to it afterwards.

r[rust.generic.sizes]
The compiler and rustc work out the sizes together. Each starts with no size for the other's types, and they exchange what they found until nothing changes. A type that holds itself without a pointer is an error. A copied struct has the field offsets that rustc gives it, and a copied enum without fields
has rustc's size and numbers. The bridge has a check of each size, alignment, offset and number that both used, which rustc evaluates.

## Traits

r[rust.generic.bounds]
Each Rust trait in a bound is a trait in Proverb, without contracts and laws, and is never the same as one of Proverb's `std`. Its methods need `&Rust`. For Rust's types and those that are the same in both languages it is implemented exactly if rustc says that Rust implements it. For a generic
type this has the bounds of Rust's own implementation. Where Rust has an implementation for every type with some other trait, as `Into` from `From`, Proverb has one for each concrete type, and generic code states the bound that it uses. A bound by a trait with a member
that has no form in Proverb is stated without that member.


Rust's `Send` allows a value to be moved to another thread, and its `Sync` to be shared. Proverb's `Send` allows both. So where an argument has to meet `Send` or `Sync`, Proverb asks for `Send`. Where code of the program may build on it, as on a supertrait or the bound of an associated type, it has `Send` only if Rust
states both, and is `?Send` otherwise. Associated types and the `Self` of a trait follow the same rule, and are `?Discard`.

r[rust.generic.implement]
A program may implement a Rust trait for its own types, if the trait isn't `unsafe` to implement, isn't `Copy` or `Drop`, and each member without a default has a form in Proverb. rustc checks the same implementation for the type's Rust form, so one that overlaps one of Rust's is an error.
A method needs at most `&Rust`, which Rust lends whenever it calls one, and the `Needs` of its own type parameters, which are `()` when Rust calls it. Such a method counts as Rust code: it may run wherever Rust code may, on any thread if the type has `Send`, and after the call that gave Rust the value.
Proverb's `std` implements the traits of Rust's prelude, `Hash`, `Ord`, `Debug`, `Display` and `Borrow<str>` for its own types where Rust has them for the like.

r[rust.generic.implement.lifetimes]
The bridge has an implementation for a type with lifetimes only if each of its methods has a parameter that is exactly `Self`, `&Self` or `&mut Self`, and each lifetime in the arguments of the trait also occurs in `Self`. While Rust has such a value, rustc ensures that its lifetimes haven't
ended. So the method has what [refs.alive](https://github.com/nikhilgarg28/proverb/pull/1192) asks for. This is asked of each instance, and counts the lifetimes that come in by a type argument, as in `Pair<&'a u32>`. An `Option<Self>` or `&[Self]` doesn't count, since there may be no value in it.
Otherwise Rust doesn't have that implementation, and a Rust function with the bound refuses the type. The type keeps `Type`, and its other implementations.

r[rust.generic.picked]
Where Rust chooses a type parameter `S` of a method that the program implements, as `H` in `hash<H: Hasher>`, the program's method is compiled once, for one *stand-in* type made by the compiler. Types that belong to `S`, as `S::Ok`, are stand-ins too. With each call Rust also passes a table, which has an
entry for each function of Rust that the method calls, itself or through functions of the program, with a stand-in as a type argument, whether a member of a trait or not, and for each choice of its other arguments. An entry is that function for the types that Rust really chose, so Rust has no stand-in as a type. `S::new()` is such an entry and needs no value.

- Such a function has a form here if each stand-in occurs in it only as a whole parameter `S`, `&S` or `&mut S`, or by value in the result, also in an `Option`, `Result` or tuple that is converted, and if the lifetime of the reference occurs nowhere else. If a function that is called has none, that is an error at the call in the method that passed the stand-in on. If the method that the program
  would implement has none, the program can't implement the trait, unless the method has a default.
- An `S` that Rust gives by value is owned by the stand-in. An `&S` is lent to one that doesn't drop it. For an `&mut S`, the value moves into a stand-in for the call, and after the call the place has the value that this stand-in then holds. So either side may write or swap it.
- A stand-in has a hidden lifetime that ends with the call. So neither it nor a type that mentions it is `Closed`, also if the trait bounds `S` by `'static`. It has `Send` only if the trait bounds it by both `Send` and `Sync`. Its `Needs` is `()`. A type that mentions a stand-in and isn't one has no `Type`.
- The program can't tell which type it was.

## Lifetimes, keeping and threads

r[rust.generic.lifetimes]
`rust.references.checked` holds for each generic function with its type parameters, and not only for its instances. If rustc accepts the function when nothing is known of `T` but its bounds and what the types of the signature say, `T` may have
lifetimes. If it asks for more, `T: 'a` is a bound of the same form in Proverb, which borrows `Outlasts` for the `Live` of `T`, and `T: 'static`, also by a supertrait such as `Any`, is the bound `Closed`. rustc is told the same. If it still refuses, the function is left out.

r[rust.generic.kept]
Rust may keep a closure or a value that implements a trait, and may use it on other threads. So `Fn`, `FnMut` and `FnOnce` parameters are type parameters as others are. The argument is a closure, as a value of its own type, that needs at most `&Rust`. If it borrows, its type has the lifetime
([refs.closure](https://github.com/nikhilgarg28/proverb/pull/1192)), and [rust.generic.lifetimes] says what it may be given to. Nothing is lent for the call only. A Rust bound `Send` or `Sync` is the bound `Send`. A `Box<dyn Trait + 'a>` parameter takes any value with the trait and those bounds.

r[rust.generic.needs]
`Type` has an associated type `Needs: Fungible + ?Discard`, which is what using and dropping a value of the type needs besides `&Rust` and its lifetimes: `Current<t>` for a Rust type that stays on its thread
(`rust.threads.stay`), and `()` otherwise. For a type with arguments it is that of all of them. For a program type it also has `Current<t>` for each thread `t` that its arguments name, and for a closure what its captures need. A generic Rust function needs `&T::Needs` for each parameter `T`, and a method also for those of its type. A generic function that returns a future or states `Suspend` has the bound `Send` on each parameter. It is left out if rustc can't show that the future is
then `Send`. A generic Rust type that isn't `Send` even where its arguments are, as `Rc<T>`, has the parameter `t` of `rust.threads.stay` after its own. Here `Send` is Proverb's, which a Rust type has by `rust.threads`. An instance that lacks it though each argument has it, and whose type has no such `t`, isn't allowed.

r[rust.generic.stated]
A function or method with a type parameter, its own or its type's, needs `&Rust`, whatever it states with `#[proverb::needs(..)]`, and `&mut Suspend` if it states `Suspend`. For other functions a list also covers
the code that is reached through a `dyn` value or a pointer to a function, a program's too. If a type parameter of some function can supply that code, the list has `Rust`.

## Existing rules that this chapter revises

`foreign.borrow`, as RFC 0217 changes it, has one exception: a function that the bridge declares may use the content of a cell that holds a Rust value without a right in its declaration. And `cell.bytes` has another: such a function may take `&mut T` also where `T` holds cells of the program. The same holds for `&mut [T]`. It moves whole values, and uses the content only by calling the program's functions. The others are in RFC 0228's chapter.

| Rule | Change |
|---|---|
| `rust.types` and the rules on handles | A Rust value lies in place, as `rust.generic.values` says. Where the chapter says "handle", read "value of a Rust type" |
| `rust.types.copied` | The type has rustc's layout, by `rust.generic.sizes` |
| `rust.types.slices` | A slice of any type with `Type` crosses, by `rust.generic.bytes` |
| `rust.instances` | Goes |
| `rust.names`, `rust.rights` | `prelude` is no crate, and `Rust` is in it |
| `rust.references` | A lifetime of Rust is a lifetime of Proverb, and a reference is one |
| `rust.references.copied` | Holds only for a copied type without `Type`. A reference to another crosses as it is |
| `rust.references.mut` | Goes. A returned `&mut T` is a `&mut T` |
| `rust.references.checked` | The function that is checked has the order between lifetimes that `&'a X<'b>` says by `refs.alive` |
| `rust.drop` | A Rust type has a `Drop` that uses its lifetimes, unless rustc says that the destructor can't read them |
| `rust.rights.stated` | As `rust.generic.stated` says |
| `rust.async` | A generic function is left out if its future isn't `Send` |
| `rust.callbacks` | `Send`, `Sync`, `'static`, `FnOnce` and `Box<dyn Trait>` are allowed, by `rust.generic.kept` |
| `rust.threads.stay` | The place of `t` in a generic type |
| `rust.unsupported` | A function may have several type parameters that nothing decides, and a callback may take and return a value of a Rust type |
