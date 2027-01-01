# RFC 0234: Generic Rust functions and types are generic in Proverb

- **Status:** proposed
- **Issue:** issues/rust-type-parameters.md
- **Supersedes:** none

## Summary

A Rust function or type with type parameters is generic in Proverb, with the bound `Type` from `rust::prelude`. A program's own types can be the arguments, closures among them, and can implement Rust's traits. So a program writes
`HashMap<Name, u32>`, gives `rayon` a closure, and implements serde's `Serialize`.

What makes this possible is one decision: a type argument has the same bytes in both languages. Today a Rust value in Proverb is a pointer to a box. With this RFC it lies in place.

## Motivation

In a survey of 15 popular crates, the bridge as built lets a program call 3,917 of 4,866 functions, or 80.5%. Of a list of 824 that are left out, 360 take a closure that Rust may keep or run on other threads, 250 have a type parameter, and 33 return
something that borrows the text they were given. If all of these crossed, it would be about 94%. That is an estimate from the reasons, and not a run.

The rest of the bridge also gets simpler. `rust.instances` makes names, as `HashMap_String_u32` and `get_usize`, that no Rust programmer knows. An earlier draft of this RFC without program types needed five helper types between a handle and a reference to one.
With the same bytes, a `&T` of Rust is a `&T` of Proverb, and none is needed.

Nikhil asked on 2027-01-01 to solve generic functions and Rust traits for program types before anything is built, and agreed that RFC 0228 may change for it.

## Design

```proverb-loose
use rust::prelude::{Rust, Type};
use rust::rayon::join;
use rust::rust_std::collections::HashMap;
use rust::serde::{Serialize, Serializer};

struct Name { id: u32, text: String }       // with Rust's `Hash` and `Eq`, implemented below

let mut ages: HashMap<Name, u32> = HashMap::new();
*ages.entry(name).or_insert(0u32) += 1;     // a `&mut u32` into Rust's table

impl Serialize for Name {
    fn serialize<S: Type + ?Discard + ?Send + Serializer>(&self, s: S) -> Result<S::Ok, S::Error> needs(&Rust, &S::Needs) { s.serialize_u32(self.id) }
}
```

**The same bytes.** For each program type that is an argument, the bridge has a Rust type with its size and alignment and nothing else known of it. Rust moves, swaps and drops such a value as any. Its trait implementations and its `Drop` call the program's. The other way round, a
Rust value lies in Proverb's place with Rust's size.

**Proofs know nothing of a Rust value.** Rust may change a value behind `&`, as `Cell` does. So the value lies in a cell ([RFC 0217](0217-cells.md)), to which nobody has a right. Nikhil agreed on 2026-12-10, in the review of the
first interop RFC, that nothing is known of a Rust value. A Rust value can't implement Proverb's `PartialEq` therefore, and `==` on two of them is Rust's `eq`.

**Who chooses the type decides how it crosses.** Where the program does, as in `HashMap<Name, u32>`, rustc compiles the Rust code for that type, as it would for a Rust program. Where Rust does, as `S` in `serialize<S>`, the program's method is compiled once, and
Rust hands it a table of `S`'s methods. This is how `dyn` works, but also for traits that Rust doesn't allow as `dyn`. If the method hands `S` on to other Rust code, that call is in the table as well, made for the real `S`.

**The compilers.** Proverb first finds the instances. Then both compilers work out sizes in rounds, since types of either can contain types of the other. Then rustc compiles the instances. `proverb check` has rustc check them and compiles nothing. A few errors, as a `const` assertion, show only in a build. The example `refused-in-a-build` is one, so its test has to build it.

**Rust's traits are not Proverb's.** Proverb's `PartialEq` promises `r <==> self == other`. Rust's promises nothing: `NaN` isn't equal to itself. Neither gives the other. `std` implements the common Rust traits for Proverb's `String` and the like.

**Threads.** Rust's `Send` says less than Proverb's, which includes Rust's `Sync`. So a value has to have Proverb's where Rust asks for either, and the program may count on it only where Rust states both.

**Strings.** Proverb's `String` and Rust's are different types. In a parameter or result they are converted, as today. Inside a generic type they aren't, so a `HashMap<String, u32>` of the program has Proverb's strings, and one that a crate returns has `rust_std::string::String`.

### What stays out

- **A type that mentions a logical value**, as `Below<10>`, or a closure that captures one. Rust's `Any` sees one type for `Below<10>` and `Below<5>`, and could give back one for the other, with a false proof. *Alternative:* a Rust type for each choice of closed arguments. It can be added later.
- **Linear values**, since Rust may lose any value.
- **Traits that are `unsafe` to implement.**
- **A trait implementation for a type that borrows, if a method takes no value of it.** Rust can keep `T::default` as a function pointer after the borrow has ended. rustc accepts that.

### What was tried

[The spikes](../../spikes/rust-generics/README.md) did by hand what the bridge would print.

| Question | Result |
|---|---|
| Proverb values in `HashSet`, `HashMap`, `Box<dyn Any>`, a sorted slice | Works, each value dropped once |
| A Rust `HashMap` in a field of a Proverb struct | Works |
| Closures and values on `rayon`'s threads, and a closure kept for later | Works, 20 runs in a row |
| `Serialize` for a Proverb type, with the real `serde_json` and three serializers | Works in release builds. Development builds hit an error of the compiler |
| A Rust value in a cell | The false proof is refused. It was accepted again when a program kept the cell's right, which is why no right may exist. C stood in for Rust |
| One `dyn` type for all program types | Sorting took 6 times as long, a map 3 times |
| Sizes in rounds | 4 rounds, 0.7 s. A script stood in for Proverb's compiler |
| Lifetimes | rustc refused each of 3 wrong uses. Only the Rust side was tried |
| `&mut S` for a type that Rust picks | A program wrote to it and swapped two, in Rust only. Each value was dropped once |
| A method that hands `S` on to other Rust code, as serde's types do for what they contain | Works, also for errors made without a value, in Rust only |


The `serde` spike used only methods that take `S` by value, and boxed it. Nothing of this is in the compiler. `Deserialize` and async traits weren't tried. An associated type's bound with an equality, as in `SerializeStruct<Ok = Self::Ok>`, is accepted but not used by the compiler today, and serde needs it.

## Rules

| Rule | Examples |
|---|---|
| `rust.generic` | `litmus-packages/generic-rust/bound-not-met.reject.json`, `litmus-packages/generic-rust/own-generic-function.accept.json` |
| `rust.generic.type` | `litmus-packages/generic-rust/argument-not-known.reject.json`, `litmus-packages/generic-rust/map-of-numbers.accept.json` |
| `rust.generic.types` | `litmus-packages/generic-rust/closure-with-a-logical-value.reject.json`, `litmus-packages/generic-rust/linear-argument.reject.json`, `litmus-packages/generic-rust/logical-argument.reject.json`, `litmus-packages/generic-rust/program-type-as-argument.accept.json`, `litmus-packages/generic-rust/rust-type-as-argument.accept.json`, `litmus-packages/generic-rust/text-and-box-as-arguments.accept.json` |
| `rust.generic.instances` | `litmus-packages/generic-rust/nested-instances.accept.json`, `litmus-packages/generic-rust/refused-in-a-build.reject.json` |
| `rust.generic.bytes` | `litmus-packages/generic-rust/set-through-entry.accept.json`, `litmus-packages/generic-rust/swap-in-rust.accept.json`, `litmus-packages/generic-rust/two-strings.reject.json` |
| `rust.generic.values` | `litmus-packages/generic-rust/equal-content.reject.json`, `litmus-packages/generic-rust/replace-a-rust-value.accept.json`, `litmus-packages/generic-rust/two-values-differ.accept.json` |
| `rust.generic.sizes` | `litmus-packages/generic-rust/each-inside-the-other.accept.json`, `litmus-packages/generic-rust/holds-itself.reject.json` |
| `rust.generic.bounds` | `litmus-packages/generic-rust/no-promise-of-equality.reject.json`, `litmus-packages/generic-rust/share-what-is-only-sent.reject.json`, `litmus-packages/generic-rust/share-what-is-sent-and-shared.accept.json`, `litmus-packages/generic-rust/two-equalities.accept.json` |
| `rust.generic.implement` | `litmus-packages/generic-rust/implement-a-rust-trait.accept.json`, `litmus-packages/generic-rust/implementation-that-waits.reject.json` |
| `rust.generic.implement.lifetimes` | `litmus-packages/generic-rust/implementation-with-a-lifetime.accept.json`, `litmus-packages/generic-rust/lifetime-without-a-value.reject.json`, `litmus-packages/generic-rust/maybe-a-value.reject.json` |
| `rust.generic.picked` | `litmus-packages/generic-rust/keep-a-picked-type.reject.json`, `litmus-packages/generic-rust/picked-type-by-name.reject.json`, `litmus-packages/generic-rust/picked-type-handed-on.accept.json`, `litmus-packages/generic-rust/picked-type-in-a-lent-result.reject.json`, `litmus-packages/generic-rust/picked-type-in-a-rust-type.reject.json`, `litmus-packages/generic-rust/picked-type-through-own-code.accept.json`, `litmus-packages/generic-rust/type-that-rust-picks.accept.json`, `litmus-packages/generic-rust/write-to-a-picked-type.accept.json` |
| `rust.generic.lifetimes` | `litmus-packages/generic-rust/change-while-a-closure-is-kept.reject.json`, `litmus-packages/generic-rust/kept-borrow.reject.json`, `litmus-packages/generic-rust/lent-from-argument.accept.json` |
| `rust.generic.kept` | `litmus-packages/generic-rust/borrowing-closure-on-a-thread.reject.json`, `litmus-packages/generic-rust/closure-on-a-thread.accept.json`, `litmus-packages/generic-rust/closure-that-borrows.accept.json` |
| `rust.generic.needs` | `litmus-packages/generic-rust/two-types.accept.json`, `litmus-packages/generic-rust/waits-with-a-type-of-one-thread.reject.json` |
| `rust.generic.stated` | `litmus-packages/generic-rust/stated-with-type-parameter.reject.json`, `litmus-packages/generic-rust/without-type-parameter.accept.json` |

[Chapter 234](../../spec/234-proposed-generic-rust.md) has the rules, and ends with the changes to those of RFC 0228. The examples are written with references as in RFC 0227.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `rust::prelude` is new, and `rust::Rust` moves there. Programs that use `HashMap_String_u32` or `get_usize` change. No release has these names |
| Contracts, logic and proofs | None for Rust's traits, which have no laws. The snapshot of a Rust value is its cell's id |
| Ownership and permissions | A method that Rust calls gets `&Rust` from Rust, at a time that the program doesn't choose |
| Erasure and runtime behavior | A Rust value no longer needs a box. One Rust function for each choice of types, as in Rust |
| References | Needs RFC 0227 and RFC 0229 built |
| Closures | A closure that borrows needs `refs.closure` of RFC 0227 |
| Cells | Needs RFC 0217 built (PR 1180) |
| Modules, compilation and caching | The bridge's Rust code depends on the program's instances. If these are the same as before, nothing is compiled again |
| C interoperability | None |
| Diagnostics | Bounds are reported by Proverb. What only rustc can see is reported at the call |
| Trust model and Lean model | `assumed.rust-crates` also covers that a Rust type implements a trait, that Rust moves a value's bytes and doesn't copy or read them, and that only Rust's functions use the content of a Rust value |

## Alternatives

- **Rust types only as arguments.** The earlier draft. It needs no change of RFC 0228, but five helper types, and leaves out the closures and most traits.
- **`dyn` for everything.** Slower, as above. `T::default()` has no value to call it on, and Rust's `Any` can't tell two program types apart, so a program could get a `Name` as an `Account`.
- **A name for each type**, as `pick_Counter`. Two reviews found that such names clash, and that one can change its type with a new version of a crate.
- **Plain bytes instead of a cell.** Allows a false proof, as the spike shows.

## Prior art

[cxx](https://cxx.rs/) has no generic functions. A program lists the instances of a few types by hand. [erased-serde](https://docs.rs/erased-serde) makes tables of serde's methods, as `rust.generic.picked` does for any trait.

## Unresolved questions

1. Should `rust::Rust` move to `rust::prelude::Rust`? *Recommended:* yes, so that what the compiler makes is in one place.
2. Should the bound `Type` alone mean `Type + ?Discard + ?Send`, with `Send` where Rust states both `Send` and `Sync`? Every generic function that passes its parameter to Rust would write both marks otherwise. *Recommended:* yes. The rules write them out until this is decided.
3. Should a type with a closed logical argument get its own Rust type? *Recommended:* later, when a program needs it.
