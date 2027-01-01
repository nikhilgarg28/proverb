# RFC 0234: Generic Rust functions and types are generic in Proverb

- **Status:** draft
- **Issue:** issues/rust-type-parameters.md
- **Supersedes:** none

## Summary

A Rust function with a type parameter becomes a generic function in Proverb, with the bound `RustType`. The same holds for Rust's generic types, so a program writes
`HashMap<String, u32>` and not `HashMap_String_u32`. The compiler finds which types the program uses, and the bridge gets one Rust function for each.

## Motivation

In a survey of 15 popular crates, 248 of 4,866 functions are left out because of a type parameter that no type in the list of `rust.instances` can fill.
Examples are every function of `rand` that takes a generator, and `write_help` of `clap`, which writes into any writer.

`rust.instances` also makes names. `HashMap_String_u32` is a name that no Rust programmer knows, and a program has to know which of `get` and `get_usize` it wants. An
earlier draft, in RFC 0232, had more such names: `pick_Counter`. Two reviews found that they clash, and that one can change its type with a new version of a crate.

Nikhil had the idea of this RFC.

## Design

```proverb-loose
use rust::Rust;
use rust::rand::{Rng, StdRng};
use rust::rust_std::HashMap;

// Generic code of the program can use it as well.
fn roll<R: RustType + Rng>(r: &mut R) -> u32 needs(&Rust, &R::Needs) { rust::dice::pick(&mut r) }

let mut ages: HashMap<String, u32> = HashMap::new();
ages.insert(name, 41);
```

**`RustType`** is a trait of the module `rust` that only the compiler implements. A type has it if it has a counterpart in Rust: each handle, each copied type,
the numbers, `bool`, `char`, `String`, and `Option`, `Result`, tuples and arrays of these. A type that a program declares doesn't have it.

**Bounds.** A Rust trait in a bound is a trait in Proverb, as for callbacks. The compiler implements it for a Rust type where rustc says that Rust does. So Proverb checks the
bounds, in the program's own generic code too, and reports an error in the program's terms.

**Types that borrow** work as well. `RustType` has an associated permission type `Needs`. It is `Alive<k>` for `Iter<k>` and `()` for a type without borrows. A generic
function asks for `&R::Needs`.

**The second step.** Today the bridge is built before Proverb checks the program. With this RFC its declarations are still made before. Its Rust code is compiled after, when the
compiler knows each type that a generic function is called with. `proverb check` no longer compiles the bridge, so it gets faster.

### What was tried

- A small change to the compiler gave each instance of a generic import its own C function. A program called one Rust function with two types, directly and through a generic
  function of its own. It ran with Cranelift, LLVM and C. The list of instances is already in the lowered program (`Program::imported_instances`).
- Proverb code of the shape that the bridge would print runs: `RustType` with `Needs`, a borrowed type as an argument, `get<Q>(&self, q: &Q) where K: Borrow<Q>` with
  `Q` as `str`, and a value that crosses by the trait's own conversion. Without `&Alive<k>` in the caller, the call is an error.
- Nothing of the second step is built.
- A changed bridge tried the functions that are left out for a type parameter, now with types of the crates, `Vec` and `char`, in 15 popular crates.
  110 of 236 have at least one type that works. Another 47 have two open parameters, which the trial didn't try. `random_range` of `rand` is one of them. Its argument is a `Range<u32>`, so it needs
  generic types too. The other 79 don't cross with this RFC alone. Many take a closure, or a sum or collection that only `rayon` defines.

## Proposed rules

These go into a chapter of their own when the RFC is accepted.

`rust.generic`: A Rust function or method with type parameters is generic in Proverb, with the same parameters in the same order. Each has the bound `RustType` and the bounds that Rust
states. A parameter with `?Sized` in Rust can also be `str`. A function keeps the form that takes `&str` where `rust.instances` gives it that one under the function's own name, so `Regex::new("a+")`
stays as it is. The other names of `rust.instances`, as `get_usize`, go away.

`rust.generic.type`: A generic Rust type is a generic handle type of the same name, with the same parameters. A method is there for the arguments for which Rust has it. Where no
value determines an argument, as in `HashMap::new()`, the program writes its type.

`rust.generic.bounds`: Each Rust trait in such a bound is a trait in Proverb. It is implemented for a type exactly if rustc says that Rust implements it, whatever the lifetimes are.
Only the compiler writes such an implementation, except for a trait that `rust.callbacks` allows a program to implement. `'static` as a bound allows only types without
a key. A function is left out if Proverb can't state one of its bounds.

`rust.generic.needs`: `RustType` has an associated type `Needs: Fungible + ?Discard`, which is what using and dropping a value of the type needs besides `&Rust`. A
generic Rust function needs `&T::Needs` for each parameter `T`.

`rust.generic.instances`: The program's Rust code has one instance for each choice of type arguments that the program uses, in packages it depends on too. If rustc refuses one, that is an
error at a call that uses it, and it names the function and the types.

`rust.generic.stated`: What a function states with `#[proverb::needs(..)]` counts for an instance only if each type argument is from the function's own crate or from Rust's `std`.
Otherwise the call needs `&Rust`. The author of a function can't know what code of another crate does.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `RustType` is new. Programs that use `HashMap_String_u32` or `get_usize` change. No release has these names |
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

1. Should generic types be part of this, or only functions? *Recommended:* both, since the names of types would otherwise change later.
2. May a type that the program declares be an argument, if it implements the Rust trait? *Recommended:* not at first. Such a value crosses as `&dyn Trait` already. A wrapper that the bridge declares
   could be added without changing a program.
3. Which bounds can Proverb state? Some name an associated type, as `IntoIterator<Item = impl Into<Id>>`, and need a closer look before the RFC is proposed.
