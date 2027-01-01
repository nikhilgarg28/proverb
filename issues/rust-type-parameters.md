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

### 2027-01-01, a design for both: the same bytes on both sides

The reviews of RFC 0234 found eight ways to break safety. Most come from one cause. A Rust value is a pointer in Proverb (a handle), and a Proverb value was going to be a pointer in Rust. So `&T`, `&mut T` and `&[T]` mean
something else on each side, and each needed a rule, a copy or a type of its own (`Lent`, `Ref`, `RefMut`, `Handle`, `Element`).

**Proposal.** A value has the same bytes on both sides.

- A Proverb type in Rust is a type with its size and alignment, whose bytes are the program's. Its Rust traits call the program's methods, and its `Drop` the program's.
- A Rust type in Proverb is a type with its size and alignment, whose bytes are Rust's. It lies in a local, a field or an array as any value does. It is no longer a pointer to a box.
- So `&T`, `&mut T`, `&[T]` and a returned `&'a mut T` cross as they are, for every `T`. The five helper types go.

| Problem from the reviews | Answer |
|---|---|
| `mem::swap` or `take` of a `&mut Name` owned the value twice | The bytes really move. Tried |
| A program could swap two handles behind a `&mut` | It swaps the Rust values, as Rust does. Tried |
| `&(Counter, u32)` has no Rust value to lead to | A tuple, `Option` or `String` of Proverb is a Proverb type like any other, with its own bytes |
| Rust picks `H` in `hash<H: Hasher>` after Proverb is compiled | `H` can be one type that forwards to a `&mut dyn Hasher`. Tried. For serde's `S`, rustc can list its picks, also for a trait of that shape. Tried in Rust only. The two compilers would then take turns until no pick is new |
| `Any` could give a `Fin<10>` back as a `Fin<5>`, with a false proof | A type with a logical argument, at any depth, can't be an argument |
| Rust may forget or drop any value | The type can be discarded, and its `Drop` needs at most `&Rust` |
| Kept code of the program runs when nobody lends permissions | A method that Rust calls needs at most `&Rust`, and counts as Rust code: it runs wherever Rust code may. No data race follows, since `Globals` only lets code ask for a `static mut`, which is checked when it runs |
| `#[proverb::needs(Heap)]` on a function that runs such kept code | The author's promise covers that code too. If it doesn't hold, the program does something that its permissions don't show. No memory is broken |
| Lifetimes hidden in a result, as `Box<dyn Display + 'a>` | A Proverb type with a lifetime can't be an argument at first. RFC 0227 has the rule that would make it safe (`Outlasts`). Not examined |

**What it costs.**

- It changes RFC 0228, where a Rust value is a handle, and the bridge that is built.
- Each compiler has to know the sizes of the other's types. They can be found in rounds, since a type never contains itself without a pointer. Not tried: the trials wrote the sizes by hand.
- `HashMap<String, u32>` in a program has Proverb's `String` as its key. A crate's function that returns a `HashMap<String, u32>` has Rust's. They are two types, and the second is written `HashMap<rust_std::string::String, u32>`.
- `std` has to implement Rust's traits for its own types.

**Trials**, each with Cranelift, LLVM, C and a release build, and each fails if one expected value is changed:

- A struct with a `Drop` in a Rust `HashSet`, `HashMap` and `Box<dyn Any>`, swapped, sorted in a slice, kept in a global and taken back, and returned as `&'a mut`. Each value is dropped exactly once.
- A Rust `HashMap` in a field of a Proverb struct, swapped by Proverb's `std::mem::swap`, moved with the struct, changed through a returned `&'a mut u32`, and dropped once.

Not tried: types with lifetimes, threads, sizes found by the compilers, and generic code of the program around it.

### 2027-01-01 00:57Z, Nikhil on the same bytes, and more trials

"This is good - please do any spikes or investigations to see how far we can push. I'm happy to change any parts of the rfc so far if that allows us to cover larger subset of crossings while staying sounds".

[The trials](../spikes/rust-generics/README.md) change the design above in four ways:

- **A Rust value in Proverb lies in a cell** (RFC 0217). As plain bytes it allowed a false proof, since Rust may change a value behind `&`. Nikhil agreed on 2026-12-10 that proofs know nothing of a Rust value, in the review of the first
  interop RFC (PR 105).
- **The compilers needn't take turns for a type that Rust picks.** Rust hands over a table of its methods.
- **A closure or value may be kept or used on other threads**, if it has `Send`, and is `Closed` where Rust asks for `'static`. So `rust.callbacks` can allow what it refuses today, which is 360 functions in the 15 crates.
- **A program type with a lifetime** may be possible for traits whose methods all take a value. For others, as `Default`, Rust may keep the function after the borrow has ended.

### 2027-01-01 01:01Z, Nikhil: "Another option is to generate bridge via dyn?"

*Recommended:* `dyn` where Rust picks the type, and for `dyn Trait` itself. An instance with the type's own bytes where the program picks it. One `dyn` type for all program types is slower, has no form for functions without a value
such as `T::default`, and makes `Any` unsound.

### Estimate

A count of the reasons in a list of 824 functions that were left out: 360 take a closure, 250 have a type parameter, 33 return what borrows the text they were given, and 181 have other reasons. If all of the first three groups cross, that is about 94%
of the functions of the 15 crates, up from 80.5%. It counts reasons, and no such function was run. The first interop RFC had 95.7% for 93 crates, by a model that sorted signatures.

### 2027-01-01, the cell was tried

[The trial](../spikes/rust-generics/README.md) ran on the cells of PR 1180. A Rust value in a cell no longer allows the false proof, if nobody has a right to that cell. A program that kept the right still proved something false.
So the bridge makes the cell, keeps it private, and lets its right go. What is trusted is that only Rust code then uses the content.

### 2027-01-01 01:40Z, RFC 0234 is accepted

Nikhil accepted it, with `rust::prelude::Rust` and with `T: Type` standing for the two marks as well. It is to be built on top of the cells and the new references, with short-lived scaffolds where those aren't there yet.
