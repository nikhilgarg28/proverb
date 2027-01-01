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
use rust::rust_std::collections::HashMap;

// Generic code of the program can use it as well.
fn roll<R: Type + ?Discard + Rng>(r: &mut R) -> u32 needs(&Rust, &R::Needs) { rust::dice::pick(r) }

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

**References to `T` that Rust returns** have a form that depends on `T`, as without this RFC: `get` of a map gives an `Option<&'a u32>` for numbers, an `Option<&'a str>` for text and an `Option<Ref<'a, V>>` for a handle. `Type` has an associated type for it,
`Lent<'a>`. A number has the same layout in both languages, so a program can count as in Rust. A handle in Proverb is a pointer to the Rust value, and a `&'a V` of Rust leads to the value itself. So a small type stands between the two, which
`Deref` follows:

```proverb-loose
*counts.entry(word).or_insert(0u32) += 1;
let n = names.get(&3u32)?.len();      // through a `Ref<'a, Name>`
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
- These trials used today's references, before RFC 0227. Nothing of `Lent`, `Ref` and `RefMut` was tried with the new ones.
- An associated type with a lifetime, as `Lent<'a>`, is in the specification (`gen.assoc`), but the compiler doesn't support one in a signature yet.
- Nothing of the second step is built, nor is moving a value in and out for `&mut T` tried.
- A changed bridge tried the functions that are left out for a type parameter, now with types of the crates, `Vec` and `char`, in 15 popular crates.
  110 of 236 have at least one type that works. Another 47 have two open parameters, which the trial didn't try. `random_range` of `rand` is one of them. Its argument is a `Range<u32>`, so it needs
  generic types too. The other 79 don't cross with this RFC alone. Many take a closure, or a sum or collection that only `rayon` defines.

## Rules

| Rule | Examples |
|---|---|
| `rust.generic` | `litmus-packages/generic-rust/own-generic-function.accept.json`, `litmus-packages/generic-rust/bound-not-met.reject.json` |
| `rust.generic.types` | `litmus-packages/generic-rust/rust-type-as-argument.accept.json`, `litmus-packages/generic-rust/type-of-the-program.reject.json` |
| `rust.generic.type` | `litmus-packages/generic-rust/map-of-numbers.accept.json`, `litmus-packages/generic-rust/argument-not-known.reject.json` |
| `rust.generic.borrows` | `litmus-packages/generic-rust/set-through-entry.accept.json`, `litmus-packages/generic-rust/kept-by-rust.reject.json` |
| `rust.generic.borrows.handles` | `litmus-packages/generic-rust/set-a-handle.accept.json`, `litmus-packages/generic-rust/set-while-lent.reject.json` |
| `rust.generic.borrows.slices` | `litmus-packages/generic-rust/slice-of-numbers.accept.json`, `litmus-packages/generic-rust/slice-of-handles.reject.json` |
| `rust.generic.lifetimes` | `litmus-packages/generic-rust/lent-from-argument.accept.json`, `litmus-packages/generic-rust/kept-argument.reject.json` |
| `rust.generic.bounds` | `litmus-packages/generic-rust/two-equalities.accept.json`, `litmus-packages/generic-rust/no-promise-of-equality.reject.json` |
| `rust.generic.needs` | `litmus-packages/generic-rust/two-types.accept.json`, `litmus-packages/generic-rust/waits-with-a-type-of-one-thread.reject.json` |
| `rust.generic.instances` | `litmus-packages/generic-rust/nested-instances.accept.json`, `litmus-packages/generic-rust/refused-by-rustc.reject.json` |
| `rust.generic.stated` | `litmus-packages/generic-rust/without-type-parameter.accept.json`, `litmus-packages/generic-rust/stated-with-type-parameter.reject.json` |

[Chapter 234](../../spec/234-proposed-generic-rust.md) has the rules, and ends with the changes to those of RFC 0228. The examples are written with references as in RFC 0227.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `rust::prelude` is new, and `rust::Rust` moves there. Programs that use `HashMap_String_u32` or `get_usize` change. No release has these names. A `&str` is no longer an argument by value, as in `largest("a", "b")` for `T: Ord`. A program passes a `String` |
| Contracts, logic and proofs | None. A trait that the bridge declares has no laws |
| Ownership and permissions | `Needs` keeps a handle on its thread in generic code |
| Erasure and runtime behavior | One Rust function for each choice of types, as in Rust |
| References | The rules assume RFC 0227 and RFC 0229. Until these are built, only functions that return no reference to a `T` can be built as written here |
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
