# RFC 0234: Generic Rust functions and types are generic in Proverb

- **Status:** draft
- **Issue:** issues/rust-type-parameters.md
- **Supersedes:** none

## Summary

A Rust function with a type parameter becomes a generic function in Proverb, with the bound `Type` from `rust::prelude`. Rust's traits can be named there too, and a Proverb type can implement them. The same holds for Rust's generic types, so a program writes
`HashMap<String, u32>` and not `HashMap_String_u32`. The compiler finds which types the program uses, and the bridge gets one Rust function for each.

## Motivation

In a survey of 15 popular crates, 248 of 4,866 functions are left out because of a type parameter that no type in the list of `rust.instances` can fill.
Examples are every function of `rand` that takes a generator, and `write_help` of `clap`, which writes into any writer.

`rust.instances` also makes names. `HashMap_String_u32` is a name that no Rust programmer knows, and a program has to know which of `get` and `get_usize` it wants. An
earlier draft, in RFC 0232, had more such names: `pick_Counter`. Two reviews found that they clash, and that one can change its type with a new version of a crate.

Nikhil had the idea of this RFC, and on 2027-01-01 decided that generic types are part of it and asked that Proverb types can implement Rust's traits.

## Design

```proverb-loose
use rust::prelude::{Rust, Type};
use rust::rand::{Rng, StdRng};
use rust::rust_std::HashMap;

// Generic code of the program can use it as well.
fn roll<R: Type + Rng>(r: &mut R) -> u32 needs(&Rust, &R::Needs) { rust::dice::pick(&mut r) }

let mut ages: HashMap<String, u32> = HashMap::new();
ages.insert(name, 41);

// A Proverb type as the key of a Rust map.
struct Name { id: u32, nick: String }
impl rust::prelude::PartialEq for Name { fn eq(&self, other: &Self) -> bool needs(&Rust) { self.id == other.id } }
```

**`rust::prelude`** is a module that the compiler makes. It has `Type`, `Rust`, and the traits of Rust's own prelude. Everything else in `rust` is a crate, so `prelude` is the only name
that a crate can't have. A crate of that name gets another key in `Proverb.toml`. Proverb has no glob imports, so a program names what it takes.

**`Type`** is implemented only by the compiler. A type has it if a value of it can be given to Rust: each handle, each copied type, the numbers, `bool`, `char`, `String`, `Option`,
`Result`, tuples and arrays of these, and each type of the program that is `Closed`.

**Rust's traits are not Proverb's.** `rust::prelude::PartialEq` and Proverb's `PartialEq` are two traits. Proverb's promises `r <==> self == other`, which generic code can use in a proof. Rust's promises
nothing: `NaN` isn't equal to itself. So a Rust trait has no contract in Proverb, and each of its methods needs `&Rust`. Neither trait gives the other.

**A type of the program in Rust.** Rust gets one type that stands for it, which holds a pointer to the value. Its methods call the Proverb ones, and dropping it drops the value. So Rust may keep such a value, as a map does.

**Bounds.** A Rust trait in a bound is a trait in Proverb, as for callbacks. The compiler implements it for a Rust type where rustc says that Rust does, and the program implements it for its own types. So Proverb checks the
bounds, in the program's own generic code too, and reports an error in the program's terms.

**Types that borrow** work as well. `Type` has an associated permission type `Needs`. It is `Alive<k>` for `Iter<k>` and `()` for a type without borrows. A generic
function asks for `&R::Needs`.

**The second step.** Today the bridge is built before Proverb checks the program. With this RFC its declarations are still made before. Its Rust code is compiled after, when the
compiler knows each type that a generic function is called with. `proverb check` no longer compiles the bridge, so it gets faster.

### What was tried

- A small change to the compiler gave each instance of a generic import its own C function. A program called one Rust function with two types, directly and through a generic
  function of its own. It ran with Cranelift, LLVM and C. The list of instances is already in the lowered program (`Program::imported_instances`).
- A type of the program was the element of a Rust `HashSet`, which kept three values, compared them, and dropped them. This also ran with the three backends.
- Proverb code of the shape that the bridge would print runs: `Type` with `Needs`, a borrowed type as an argument, `get<Q>(&self, q: &Q) where K: Borrow<Q>` with
  `Q` as `str`, and a value that crosses by the trait's own conversion. Without `&Alive<k>` in the caller, the call is an error.
- These kinds of bounds were written in Proverb by hand, and each works: a trait with parameters, as `SampleRange<T>`; an associated type that is given, as `Item = X` or `Item = (X, Y)`, or bounded, as `I::Item: Into<Id>`;
  a generic method, a method without `self`, and a trait that builds on another. With `Item = (X, Y)` the call has to write `X` and `Y`, since Proverb doesn't infer them.
  Two things can't be written: a trait with a constant that each type gives, and `&X` as a type argument, since a borrow is no type in Proverb.
- Nothing of the second step is built.
- A changed bridge tried the functions that are left out for a type parameter, now with types of the crates, `Vec` and `char`, in 15 popular crates.
  110 of 236 have at least one type that works. Another 47 have two open parameters, which the trial didn't try. `random_range` of `rand` is one of them. Its argument is a `Range<u32>`, so it needs
  generic types too. The other 79 don't cross with this RFC alone. Many take a closure, or a sum or collection that only `rayon` defines.

## Proposed rules

These go into a chapter of their own when the RFC is accepted.

`rust.generic`: A Rust function or method with type parameters is generic in Proverb, with the same parameters in the same order. Each has the bound `Type` and the bounds that Rust
states. A parameter with `?Sized` in Rust can also be `str`. A function keeps the form that takes `&str` where `rust.instances` gives it that one under the function's own name, so `Regex::new("a+")`
stays as it is. The other names of `rust.instances`, as `get_usize`, go away.

`rust.generic.type`: A generic Rust type is a generic handle type of the same name, with the same parameters. A method is there for the arguments for which Rust has it. Where no
value determines an argument, as in `HashMap::new()`, the program writes its type.

`rust.generic.bounds`: Each Rust trait in such a bound is a trait in Proverb. It is implemented for a type exactly if rustc says that Rust implements it, whatever the lifetimes are.
For a type of the program, the program writes the implementation. `'static` as a bound allows only types without
a key. A bound by a trait with a member that has no form in Proverb is stated all the same, without that member. A program
can't implement such a trait. An argument is never `&X` or `&mut X`.

`rust.generic.traits`: A Rust trait is a trait in Proverb without contracts and laws, and is never the same as one of Proverb's `std`. A program can implement it for a type of its own if it isn't
`unsafe`, and if each of its members has a form in Proverb. An associated type with parameters of its own has none, nor has a constant. An implementation that Rust gives to every type with some other trait, as
`ToString` to every `Display`, can't be written again.

`rust.generic.needs`: `Type` has an associated type `Needs: Fungible + ?Discard`, which is what using and dropping a value of the type needs besides `&Rust`. A
generic Rust function needs `&T::Needs` for each parameter `T`.

`rust.generic.instances`: The program's Rust code has one instance for each choice of type arguments that the program uses, in packages it depends on too. If rustc refuses one, that is an
error at a call that uses it, and it names the function and the types.

`rust.generic.stated`: What a function states with `#[proverb::needs(..)]` counts for an instance only if each type argument is from the function's own crate or from Rust's `std`.
A type of the program isn't. Otherwise the call needs `&Rust`. The author of a function can't know what code of another crate does.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `rust::prelude` is new, and `rust::Rust` moves there. Programs that use `HashMap_String_u32` or `get_usize` change. No release has these names |
| Contracts, logic and proofs | None. A trait that the bridge declares has no laws |
| Ownership and permissions | `Needs` keeps a borrow alive in generic code |
| Erasure and runtime behavior | One Rust function for each choice of types, as in Rust |
| Modules, compilation and caching | The bridge's Rust code depends on the lowered program. If the list of instances is the same as before, nothing is compiled again |
| C interoperability | None |
| Diagnostics | Bounds are reported by Proverb. What only rustc can see is reported at the call |
| Trust model and Lean model | That a Rust type implements a trait is one more fact from rustc. `assumed.rust-crates` covers it |

## Alternatives

- **A name for each type**, as `pick_Counter`. A trial counted that 101 of the 248 functions would cross. The names are the problem described above.
- **Generic functions only**, and types as today. Less work, but a function that returns `Wrapper<T>` stays out. Programs would change their names of types later.
- **A wrapper in a Rust crate of the program.** This works today and needs no RFC.

## Prior art

[cxx](https://cxx.rs/) has no generic functions. A program lists the instances of a few types by hand.

## Unresolved questions

1. May Rust keep a value of the program after the call, or send it to another thread? `rust.callbacks` forbids it today, and 336 functions are left out for it, most of them in `rayon`.
   The trial shows that the mechanism would allow it. Open is who lends `&Rust` to a method that runs after the call has ended. *Recommended:* allow what a handle owns, as a map does, since each later call
   needs `&Rust`, and decide threads separately.
2. Should `rust::Rust` move to `rust::prelude::Rust`? *Recommended:* yes, so that `prelude` is the only reserved name.
