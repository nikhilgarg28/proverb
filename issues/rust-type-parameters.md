# Rust functions with type parameters

- **Kind:** decision
- **Status:** open
- **Blocks:** calling 248 functions of 15 popular crates
- **Rules:** `rust.instances`, `rust.rights.stated`

## Question

`rust.instances` of RFC 0228 gives a generic Rust function one form for each of nine types, as `get_usize`. How does a program call one with another type, as
`rand`'s `sample` with a generator?

## Options

1. **A generic function in Proverb** with a bound `RustType`, as `fn pick<S: RustType + Source>(s: &mut S) -> u32`. The compiler finds the types that a program uses,
   and the bridge is made for these. Nikhil's idea. *Recommended*, if the compiler can build the bridge that late.
2. **A form for each type that the program names**, as `pick_Counter`. The first draft of RFC 0232 had this. Two reviews found clashes of names, and names that
   change their type with a new version of a crate. A trial counted 101 of the 248 functions.

## Also open

What a function states with `#[proverb::needs(..)]` can't cover code of a type from a crate that its author doesn't know. A review of RFC 0232 found this. It is so in
RFC 0228 already for a method of `Pool<Timer>`, where `Timer` is from another crate. *Recommended:* the list counts only if each such type is from the function's own crate or `std`.

## Log

### 2027-01-01 00:03Z, Nikhil's idea

"Also for type params, one idea is to expose it as generic fn in proverb but would trait RustType or something and compiler can figure out what types should be rust types"

### 2027-01-01, a trial in the compiler

Option 1 can be built. The lowered program already lists each instance of a generic import, and a program ran with one C function for each, on all three backends.
Details and a draft are in [RFC 0234](../design/rfcs/0234-generic-rust-functions.md). It also proposes generic types, which Nikhil was asked about.

### 2027-01-01 00:26Z, Nikhil on generic types and traits

Generic types are part of RFC 0234 ("Yep I agree"). Nikhil also proposed that Rust's traits are available in Proverb, that Proverb types can implement them, and that `RustType` gets a name
under `rust`, perhaps in a prelude. The draft has this as `rust::prelude::Type`. Rust's traits aren't the same as Proverb's, since Proverb's have contracts.

### 2027-01-01 00:45Z, Nikhil on the order

The draft had left Proverb types as arguments to a second RFC. Nikhil wants both solved before anything is built
([decision](../design/decisions/proverb-types-in-rust-first.md)). So RFC 0234 is a draft again.
