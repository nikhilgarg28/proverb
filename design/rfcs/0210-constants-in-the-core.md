# RFC 0210: constants and const parameters from what the core has

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) says that the core gets a new kind of declaration for constants. This RFC takes that
back. The compiler builds a constant from logic fns, functions and implementations, which the core has already. Nikhil chose this
for constants in traits on a decision card on 2026-12-30.

The same goes for a const parameter that is not a `usize`, such as `const ON: bool`. The compiler gives each value a hidden type
that no program can name, and passes that type.

No program is accepted, refused or run differently from what RFC 0138 says. Two rules about the core
are replaced, and one is added. Accepting this RFC authorizes the builds in pull requests 918 and 1068, and the build of const parameters of other types.

## Motivation

Two programs that RFC 0138 accepts:

```proverb-loose
trait Cipher { const BLOCK: usize; }
fn two<C: Cipher>() -> (r: usize) gives(@(r === C::BLOCK * 2)) needs(@(C::BLOCK <= 4096)) { C::BLOCK * 2 }

struct Flag<const ON: bool, const C: char> { count: u32 }
fn letter<const C: char>() -> (r: char) gives(@(r === C)) { C }
```

A new kind of declaration in the core would have to be described in the Lean model, checked by the kernel, put in order with the logic
fns, given an entry in every implementation, and carried through erasure. For `Flag` the core would also need arguments that are
neither types nor numbers. Today a const argument there is a `usize` and nothing else, since an array length is one.

All of that is code that a proof relies on. The core can already say the same things.

## Design

**A constant without parameters.** It is its value, which the compiler computed. The core checks the value where it is used, as it
checks a literal. The constant also has a function that takes nothing, returns the value and promises that. A use calls it where the
module can't build the value itself, because a struct in it has private fields.

**A constant with parameters**, in a generic implementation, is a logic fn and a function:

```proverb-loose
impl<const N: usize> Ring<N> { pub const HALF: usize = N / 2; }

// in the core, with names that no program can write
open logic fn half_model<const N: usize>() -> Snap<usize> { N / 2 }
fn half<const N: usize>() -> (r: usize) gives(@(snap!(r) === half_model<N>())) { N / 2 }
```

Logical code names the first, and code that runs calls the second. The logic fn is `open`, so a proof sees the value.

**A constant of a trait** is the same pair as two members of the trait. An implementation gives both. One that takes the default gets
a function that calls the default's. In generic code the logic fn is a member of an unknown implementation, so nothing is known of
its value, as `const.trait` says.

**A const parameter of another type than `usize`** is a type parameter in the core, with a bound that says what value the type stands
for:

```proverb-loose
// what the compiler declares once, with names that no program can write
trait Stands<T> {
    open logic fn model() -> Snap<T>;
    fn get() -> (r: T) gives(@(snap!(r) === Self::model()));
}

// `Flag<true, 'x'>`: one empty struct for each value
struct IsTrue {}
impl Stands<bool> for IsTrue { .. }        // the model is `true`, and `get` returns it

struct Flag<ON: Stands<bool>, C: Stands<char>> { count: u32 }
fn letter<C: Stands<char>>() -> (r: char) gives(@(snap!(r) === C::model())) { C::get() }
```

Two arguments with the same value have the same hidden type, in all packages: its name is made from the parameter's type and the value.
Two different values have different types. So `Flag<true, 'x'>` and `Flag<false, 'x'>` are two types to the core, as they are to the
type checker.

The type checker decides which value an argument has before the core sees it. If it were wrong about that, it would name the wrong
struct, and the core would still hold every proof to the value that this struct stands for. A name that stood for two values would be
two declarations with one name, which the core refuses.

**`usize` stays as it is.** An array length has to be a number in the core, so that `[u8; 4]` and `[u8; N]` with `4` for `N` are one
type. A trait's own function can't have a const parameter of type `usize` in the core, and this RFC leaves that so.

**Cost.** A hidden type has no size, and its functions return a constant. `gen.compile.const` stays: a function is compiled
once for each value. So `x >> BITS` is a shift by a number there. Proof search sees `C::model()` as one unknown value of its type.
With a known value it is that value, after one step that the kernel takes by itself.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md), in the section on the core.

| Rule | Examples |
|---|---|
| `core.syntax.const.item` | `litmus-packages/constants/core-order.accept.json` |
| `core.check.const.item` | `litmus-packages/constants/core-order.accept.json`, `litmus-packages/constants/core-value-type.reject.json` |
| `core.syntax.const.param` | `litmus-packages/constants/core-parameter-value.accept.json`, `litmus-packages/constants/core-parameter-other-value.reject.json`, `litmus-packages/constants/core-parameter-unknown.reject.json` |

`core.syntax.const.item` has no rejection example: it says what a constant becomes in the core, and a program can't write that down, so
none can get it wrong. `core.check.const.item` has the rejection.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. Two uses of a type agree if their const arguments have the same value, as RFC 0138 says |
| Contracts, logic and proofs | A constant with parameters is a logic fn, so it takes part in the order that the kernel already asks of logic fns. That is what refuses a constant defined by itself where a proof is involved |
| Ownership and permissions | None. A hidden struct is empty and can be copied and dropped |
| Erasure and runtime behavior | Hidden types and logic fns leave nothing in the program. A function for a constant is compiled only where it is called |
| Modules, compilation and caching | The hidden type of a value is declared in each package that uses the value, under one name with one content |
| C interoperability | None |
| Diagnostics | A message shows `C` or the value, never the hidden type or its functions |
| Trust model and Lean model | No new trust, and the Lean kernel doesn't change. RFC 0138 would have added declarations to it |

## Alternatives

- **The declaration of RFC 0138.** A proof could name a constant without repeating its value. It is one more construct in the
  kernel for something that logic fns do.
- **Const arguments of every type in the core.** The type of a parameter and the value of an argument would be parts of core types,
  and type equality would compare values. It touches every place where the kernel handles a `usize` argument today.
- **Encode a `bool`, a `char` or an integer as a `usize`.** Small, but it doesn't reach text or structs, and `i128` doesn't fit.

## Prior art

Rust programmers write the same by hand, as an empty type with an associated constant, where const parameters of other types aren't
available. The crate `typenum` does it for numbers. Rust's compiler itself has const arguments as values in its types.

## Unresolved questions

None that blocks the build. One consequence to know: a constant's value stands in each proof that uses it, where RFC 0138 wanted a table of a
thousand numbers to be named. If that turns out to be slow, a use can call the constant's function, which changes no program.

Constants without parameters, in implementations and in traits are built in pull requests 918 and 1068. For const parameters, trials
written by hand run in a struct, in a trait's parameter and in generic functions, with a proof that uses the value. The compiler doesn't
generate them yet. The three new examples have not run.
