# RFC 0210: constants from what the core has

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) says that the core gets a new kind of declaration for constants. This RFC takes that
back. The compiler builds a constant from logic fns, functions and implementations, which the core has already. Nikhil chose this
for constants in traits on a decision card on 2026-12-30.

Two rules about the core are replaced, and `core.check.trait.acyclic` gets one sentence. One rare kind of program that RFC 0138 accepts
becomes an error, see [below](#one-program-that-is-now-refused). Accepting this RFC authorizes the builds in pull requests 918 and 1068.

## Motivation

```proverb-loose
trait Cipher { const BLOCK: usize; }
fn two<C: Cipher>() -> (r: usize) gives(@(r === C::BLOCK * 2)) needs(@(C::BLOCK <= 4096)) { C::BLOCK * 2 }
```

For this, a new kind of declaration would have to be described in the Lean model, checked by the kernel, put in one order with the
logic fns, given an entry in every implementation, and carried through erasure. All of that is code that a proof relies on. The core can
already say the same thing with a function and a logic fn.

## Design

**A constant without parameters** is a function that takes nothing, returns the value and promises that. The core checks it where the
constant is declared, used or not. A use is the value itself, which the compiler computed and the core checks as it checks a literal. Where
the module can't build the value, because a struct in it has private fields, a use calls the function.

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

**A logical constant, or one that is a proof**, is only a logic fn.

**Constants that name each other.** In a model, a constant of a known implementation is replaced by its value, again and again, until the
model names only parameters and the constants of type parameters. `const.eval.order` makes sure that this ends. So `FRAME` below
becomes `N / 2`, and does not depend on the implementation it stands in:

```proverb-loose
impl<C: Cipher> Pad<C> { const SIZE: usize = C::BLOCK; }
impl<const N: usize> Cipher for Ring<N> {
    const BLOCK: usize = N / 2;
    const FRAME: usize = Pad<Ring<N>>::SIZE;
}
```

### One program that is now refused

A trait with a logical member *carries laws*, and then no implementation may be built from itself (`core.check.trait.acyclic`). The
model of a run-time constant is a logical member. Counting it always would refuse this, which RFC 0138 accepts:

```proverb-loose
trait Int { const BITS: u32; type Unsigned: Int; }
impl Int for u32 { const BITS: u32 = 32; type Unsigned = u32; }        // still accepted
```

Never counting it would be unsound, since a model could lead back to itself through `Unsigned`:

```proverb-loose
impl<C: Int> Int for Wide<C> { const BITS: u32 = C::Unsigned::BITS + 1; type Unsigned = C; }
impl Int for X { const BITS: u32 = 0; type Unsigned = Wide<X>; }       // Wide<X>::BITS would be Wide<X>::BITS + 1
```

So it counts for a trait if some implementation's constant names a constant through an associated type of a type parameter, as
`C::Unsigned::BITS` does. The difference to RFC 0138: a program that has such an implementation *and*, for the same trait, an implementation built from itself
is refused, also where the values would be fine, such as `Wide` above together with `u32`.

### What this leaves open

- **A const parameter of another type than `usize`**, and a type that holds a constant of a type parameter, `[u8; C::BLOCK]` or
  `Flag<C::WIDE>`. Both need a value inside a core type, and get an RFC of their own. A draft of this one carried each value as a hidden empty type.
  That can't express `Flag<C::WIDE>` where `WIDE` is computed from a parameter, so it was dropped.
- **A `Static<T>` handle to a constant of a type parameter**, `S::STEPS` as a `Static<[u32; 2]>`. A function that returns the value
  has no address to give. It is designed with text constants.

Until then the compiler refuses these as not supported.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.item` | `litmus-packages/constants/core-order.accept.json` |
| `core.check.const.item` | `litmus-packages/constants/own-wrapper.accept.json`, `litmus-packages/constants/core-value-type.reject.json`, `litmus-packages/constants/cycle-through-logic.reject.json` |
| `core.check.trait.acyclic` | `litmus-packages/constants/implementations-in-a-circle.accept.json`, `litmus-packages/constants/circle-through-associated-constant.reject.json` |

`core.syntax.const.item` has no rejection example: it says what a constant becomes in the core, and a program can't write that down, so
none can get it wrong.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | A model takes part in the order that the kernel asks of logic fns |
| Ownership and permissions | None |
| Erasure and runtime behavior | Logic fns leave nothing in the program. A function for a constant is compiled only where it is called. In a development build `T::SIZE` in generic code is a call |
| Modules, compilation and caching | A constant's functions are compiled with the package that declares it |
| C interoperability | None |
| Diagnostics | A message shows the constant's name or its value, never the names of the logic fn and the function |
| Trust model and Lean model | No new trust and no new declaration in the Lean model. The check for implementations built from themselves has to count models as described, in Lean first |

## Alternatives

- **The declaration of RFC 0138.** A proof could name a constant without repeating its value. It is one more construct in the
  kernel for something that logic fns do, and it needs the same care with implementations built from themselves.
- **Count every constant's model as a law.** Simpler, but it refuses `trait Int` above, which is ordinary code.

## Prior art

Lean and Coq have no constants apart from definitions without parameters, and a type class member that is a value is a field of the
instance. This RFC does the same for the logical half.

## Unresolved questions

None that blocks the build. One consequence to know: a constant's value stands in each proof that uses it, where RFC 0138 wanted a table of a
thousand numbers to be named. If that turns out to be slow, a use can call the constant's function, which changes no program.

What is built and what isn't: pull requests 918 and 1068 have the pairs, defaults and generic implementations. Not built yet are the replacement of
constants inside generic implementations (`FRAME` above is refused today) and the new sentence of `core.check.trait.acyclic`. The unsound
program above can't be written today, since the compiler doesn't support `C::Unsigned::BITS` yet. That support has to come after the check.
