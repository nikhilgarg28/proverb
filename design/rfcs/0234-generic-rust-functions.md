# RFC 0234: Generic Rust functions and types are generic in Proverb

- **Status:** draft
- **Issue:** issues/rust-type-parameters.md
- **Supersedes:** none

## Summary

A Rust function with a type parameter becomes a generic function in Proverb, with the bound `Type` from `rust::prelude`. Rust's traits can be named in Proverb too. The same holds for Rust's generic types, so a program writes
`HashMap<String, u32>` and not `HashMap_String_u32`. The compiler finds which types the program uses, and the bridge gets one Rust function for each.

The arguments are Rust types that don't borrow. Types of the program, and types that borrow, are left to a second RFC.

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
fn roll<R: Type + ?Discard + Rng>(r: &mut R) -> u32 needs(&Rust, &R::Needs) { rust::dice::pick(&mut r) }

let mut ages: HashMap<String, u32> = HashMap::new();    // the third parameter has a default in Rust
ages.insert(name, 41);
```

**`rust::prelude`** is a module that the compiler makes. It has `Type`, `Rust`, and the traits of Rust's own prelude. `prelude` and `rust_std` are then the two names in `rust` that a crate can't have. A
crate with such a name gets another key in `Proverb.toml`. Proverb has no glob imports, so a program names what it takes.

**`Type`** is implemented only by the compiler, for the types of which a value can be given to generic Rust code. `rust.generic.types` lists them.

**Rust's traits are not Proverb's.** `rust::prelude::PartialEq` and Proverb's `PartialEq` are two traits. Proverb's promises `r <==> self == other`, which generic code can use in a proof. Rust's promises
nothing: `NaN` isn't equal to itself. So a Rust trait has no contract in Proverb, and each of its methods needs `&Rust`. Neither trait gives the other.

**Bounds.** A Rust trait in a bound is a trait in Proverb, as for callbacks. The compiler implements it for a Rust type where rustc says that Rust does. So Proverb checks the
bounds, in the program's own generic code too, and reports an error in the program's terms.

**Values and handles.** A type argument is either a value that is copied at the boundary, as `u32` or `Option<String>`, or a handle. An `Option<Regex>` is neither, since in Rust the regex lies inside it, and in
Proverb a pointer does.

**References to `T` that Rust returns** have a form that depends on `T`, as without this RFC: `get` of a map gives an `Option<u32>` for numbers and an `Option<Ref<k, V>>` for a handle. `Type` has an associated type for it,
`Lent<k>`. A `&mut T` is a `rust::prelude::RefMut<k, T>`, which has `set` for a new value, so a program can count with `entry`:

```proverb-loose
let mut n = counts.entry(word).or_insert(0u32);
n.set(n.get() + 1);
```

**The second step.** Today the bridge is built before Proverb checks the program. With this RFC its declarations are still made before. Its Rust code is compiled after, when the
compiler knows each type that a generic function is called with. `proverb check` has rustc check these functions, and doesn't compile them.

### What was tried

- A small change to the compiler gave each instance of a generic import its own C function. A program called one Rust function with two types, directly and through a generic
  function of its own. It ran with Cranelift, LLVM and C. The list of instances is already in the lowered program (`Program::imported_instances`).
- For the second RFC: a type of the program was the element of a Rust `HashSet`, which kept three values, compared them, and dropped them. This also ran with the three backends.
- Proverb code of the shape that the bridge would print runs: `Type` with `Needs`, a borrowed type as an argument, `get<Q>(&self, q: &Q) where K: Borrow<Q>` with
  `Q` as `str`, and a value that crosses by the trait's own conversion. Without `&Alive<k>` in the caller, the call is an error.
- These kinds of bounds were written in Proverb by hand, and each works: a trait with parameters, as `SampleRange<T>`; an associated type that is given, as `Item = X` or `Item = (X, Y)`, or bounded, as `I::Item: Into<Id>`;
  a generic method, a method without `self`, and a trait that builds on another. With `Item = (X, Y)` the call has to write `X` and `Y`, since Proverb doesn't infer them.
  Two things can't be written: a trait with a constant that each type gives, and `&X` as a type argument, since a borrow is no type in Proverb.
- An associated type with a key, as `Lent<k>`, is in the specification (`gen.assoc`), but the compiler doesn't support one in a signature yet.
- Nothing of the second step is built, nor is moving a value in and out for `&mut T` tried.
- A changed bridge tried the functions that are left out for a type parameter, now with types of the crates, `Vec` and `char`, in 15 popular crates.
  110 of 236 have at least one type that works. Another 47 have two open parameters, which the trial didn't try. `random_range` of `rand` is one of them. Its argument is a `Range<u32>`, so it needs
  generic types too. The other 79 don't cross with this RFC alone. Many take a closure, or a sum or collection that only `rayon` defines.

## Proposed rules

These go into a chapter of their own when the RFC is accepted.

`rust.generic`: A Rust function or method with type parameters is generic in Proverb, with the same parameters in the same order. Each has the bound `Type + ?Discard` and the bounds that Rust
states, also those on other types, as `StandardUniform: Distribution<T>`. A parameter with `?Sized` in Rust can also be `str`, behind `&`. Two kinds of parameters aren't generic. One bounded by `Fn`, `FnMut` or `FnOnce` follows
`rust.callbacks`. One that is bounded by `AsRef`, `Into`, `ToString` or `ToOwned` and that `&str` can fill keeps the forms of `rust.instances`. The other names that `rust.instances` makes, as `get_usize`, go away.
An `impl Trait` in a parameter is a type parameter after the named ones.

`rust.generic.types`: Only the compiler implements `rust::prelude::Type`. These types have it. A *value* is a number, a `bool`, a `char`, a `String`, a type that is copied (`rust.types.copied`), or an `Option`, `Result`, tuple or array of values. A
handle has `Type` if it has no lifetime parameter and its type arguments have `Type`. No other type has it: none that the program declares, and no `Option`, `Result` or tuple with a handle inside. An argument is never `&X` or `&mut X`.

`rust.generic.type`: A generic Rust type is a generic handle type of the same name, with the same parameters. A method is there for the arguments for which Rust has it. Where no
value determines an argument, as in `HashMap::new()`, the program writes its type. A parameter with a default in Rust is left out, and has that default. An instance in a signature whose arguments lack `Type`, as
`Vec<Match<'h>>`, stays a handle of its own, as `rust.instances` says, with the methods that don't need `Type`. A generic handle that isn't `Send` even where its arguments are, as `Rc<T>`, has the parameter `t` of
`rust.threads.stay` after its own, and `Current<t>` in its `Needs`. An instance that lacks `Send` for another reason isn't allowed.
 Rust's ranges, as `Range<u32>`, have a function `new`, since they have none in Rust.

`rust.generic.borrows`: Where `T` is a value, a `&T` that Rust takes is one to a copy made for the call, and a `&mut T` is one to a copy that is moved back after it. If the lifetime of either occurs elsewhere in the signature, so that
Rust could keep it, `T` has the bound `rust::prelude::Handle`, which the handles with `Type` have. A `&'a T` that Rust returns is `<T as Type>::Lent<a>`: a copy for a number, `bool`, `char` or copied type, text for a `String`, the same for each part of an `Option`, `Result`, tuple or array, and `Ref<a, T>` for a handle.
A `&'a mut T` that Rust returns is `rust::prelude::RefMut<a, T>`, a type of its own, which never gives a place or a `&mut T`. Its `get(&self)` lends what is there for the borrow of `self` only, and gives a
copy of a value with a `String` inside. Its `set(&mut self, v: T)` drops the old value. Both need `&Alive<a>`, `&Rust` and `&T::Needs`. A callback that Rust gives a `&mut T` gets a `RefMut` too. A slice of `T` crosses as `rust.types.slices` says, and `T` then has the bound `rust::prelude::Element`, which
integers of at most 64 bits, `f32`, `f64`, `bool` and `char` have.

`rust.generic.lifetimes`: `rust.references.checked` holds for each generic function, with its type parameters, and not only for the instances. So rustc knows nothing of `T` there but its bounds, and that it is `'static`, which
`rust.generic.types` ensures.

`rust.generic.bounds`: Each Rust trait in a bound is a trait in Proverb, without contracts and laws, and is never the same as one of Proverb's `std`. It is implemented for a type exactly if rustc says that Rust implements it. For a generic
type this has the bounds of Rust's own implementation. Where Rust has an implementation for every type with some other trait, as `Into` from `From`, Proverb has one for each concrete type, and generic code states the bound that it uses. A bound by a trait with a member
that has no form in Proverb is stated without that member. Except as `rust.callbacks` says, only the compiler implements these traits.

`rust.generic.needs`: `Type` has an associated type `Needs: Fungible + ?Discard`, which is what using and dropping a value of the type needs besides `&Rust`: `Current<t>` for a handle that stays on its thread
(`rust.threads.stay`), and `()` otherwise. For a type with arguments it is that of all of them. A generic Rust function needs `&T::Needs` for each parameter `T`, and a method also for those of its type. A bound `Send` of Rust is
one of Proverb. A generic function that returns a future or states `Suspend` has the bound `Send` on each parameter, which the bridge's check tells rustc as `Send + Sync`. It is left out if rustc can't show that the future is
then `Send`.

`rust.generic.instances`: The program's Rust code has one instance for each choice of type arguments that the program uses, in packages it depends on too, in every build mode. `proverb check` of a program has rustc check them.
If rustc refuses one, that is an error at a call that uses it, and it names the function and the types. A type that a program gets by taking an `Any` apart is no argument.

`rust.generic.stated`: A function or method with a type parameter, its own or its type's, needs `&Rust`, whatever it states with `#[proverb::needs(..)]`, and `&mut Suspend` if it states `Suspend`. For other functions a list also covers
the code that is reached through a `dyn` value or a pointer to a function. If a type parameter of some function can supply that code, the list has `Rust`.

These rules of RFC 0228 change accordingly:

| Rule | Change |
|---|---|
| `rust.instances` | Holds only for instances whose arguments lack `Type`, and for the parameters that aren't generic |
| `rust.names`, `rust.rights` | `prelude` is no crate, and `Rust` is in it |
| `rust.references.copied` | A `&mut T` to a value crosses for a type parameter |
| `rust.references.mut` | A returned `&mut T` is a `RefMut` for a type parameter |
| `rust.rights.stated` | As `rust.generic.stated` says |
| `rust.async` | A generic function is left out if its future isn't `Send` |
| `rust.threads.stay` | The place of `t` in a generic handle |
| `rust.unsupported` | A function may have several type parameters that nothing decides |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `rust::prelude` is new, and `rust::Rust` moves there. Programs that use `HashMap_String_u32` or `get_usize` change. No release has these names. A `&str` is no longer an argument by value, as in `largest("a", "b")` for `T: Ord`. A program passes a `String` |
| Contracts, logic and proofs | None. A trait that the bridge declares has no laws |
| Ownership and permissions | `Needs` keeps a handle on its thread in generic code |
| Erasure and runtime behavior | One Rust function for each choice of types, as in Rust |
| Modules, compilation and caching | The bridge's Rust code depends on the lowered program. If the list of instances is the same as before, nothing is compiled again |
| C interoperability | None |
| Diagnostics | Bounds are reported by Proverb. What only rustc can see is reported at the call |
| Trust model and Lean model | That a Rust type implements a trait is one more fact from rustc. `assumed.rust-crates` covers it. |

## Alternatives

- **A name for each type**, as `pick_Counter`. A trial counted that 101 of the 248 functions would cross. The names are the problem described above.
- **Generic functions only**, and types as today. Less work, but a function that returns `Wrapper<T>` stays out. Programs would change their names of types later.
- **A wrapper in a Rust crate of the program.** This works today and needs no RFC.

## Prior art

[cxx](https://cxx.rs/) has no generic functions. A program lists the instances of a few types by hand.

## Unresolved questions

1. Types of the program as arguments, as in `HashMap<Name, u32>`, and types that borrow, as `Iter<k>`, get a second RFC. Two reviews of this draft had them in it. They found that a generic Rust function can keep such a value where no type
   shows it, in a `Box<dyn Any>` or behind a pointer to a function. Then a borrow could end too early, code of the program could run when nobody lends `&Rust`, and a proof about one type could be taken for another.
   Each has an answer, but they touch more rules than the rest together. *Recommended:* this RFC first.
2. Should `rust::Rust` move to `rust::prelude::Rust`? *Recommended:* yes, so that what the compiler makes is in one place.
