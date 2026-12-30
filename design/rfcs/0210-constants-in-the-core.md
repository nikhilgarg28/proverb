# RFC 0210: constants from what the core has

- **Status:** accepted
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) says that the core gets a new kind of declaration for constants. This RFC takes that
back. The compiler builds a constant from logic fns, functions and implementations, which the core has already. Nikhil chose this
for constants in traits on a decision card on 2026-12-30.

Two rules about the core are replaced, and one rule is added: an initializer in generic code may not name a constant of
an associated type of a type parameter, see [below](#what-an-initializer-may-no-longer-name). RFC 0138 allowed that, and one of its accepted examples becomes a rejected one. `core.check.trait.acyclic` also counts
run-time constants where a trait is required as a supertrait. Accepting this RFC authorizes the builds in pull requests 918 and 1068.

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

**A logical constant, or one that is a proof**, is only a logic fn. A run-time constant whose value holds a proof, such as a `NonZero`,
has the function, and logical code calls it too.

**Constants that name each other.** Where an initializer names a constant of a known implementation, the model has the body of that constant's
model in its place, with the arguments put in. `const.eval.order` makes sure that this ends. So `FRAME` below
becomes `N / 2`, and does not depend on the implementation it stands in:

```proverb-loose
impl<C: Cipher> Pad<C> { const SIZE: usize = C::BLOCK; }
impl<const N: usize> Cipher for Ring<N> {
    const BLOCK: usize = N / 2;
    const FRAME: usize = Pad<Ring<N>>::SIZE;
}
```

A proof in an initializer, `C::BLOCK * 2 by C::fits()`, still names what it names, and the last part of `const.eval.order` says when that is an
error. The compiler makes the models after the privacy check, so a model may build a struct with private fields.

### What an initializer may no longer name

An implementation may refer to itself through an associated type, and ordinary code does:

```proverb-loose
trait Int { const BITS: u32; const FLAG: bool; type Unsigned: Int; }
impl Int for u32 { const BITS: u32 = 32; const FLAG: bool = true; type Unsigned = u32; }
```

That is sound as long as no constant follows the circle. This one would:

```proverb-loose
impl<C: Int> Int for Wide<C> { const FLAG: bool = !C::Unsigned::FLAG; type Unsigned = C; .. }
impl Int for X { const FLAG: bool = false; type Unsigned = Wide<X>; .. }          // Wide<X>::FLAG would be !Wide<X>::FLAG
```

So an initializer in generic code may not name `C::Unsigned::FLAG`, nor any constant by a path with such a type in it, such as
`Pad<C::Unsigned>::SIZE`. The new rule is `const.impl.projected`. The error is at that name, in the package that writes it.

That leaves one more way around a circle, through a supertrait:

```proverb-loose
trait Q<T, A>: R<T, T, S<A>> {}
impl<T, A> P<T, S<A>> for W where W: Q<T, A> { const K: bool = !<W as R<T, T, S<A>>>::J; }
impl<B, A> R<Loop, B, S<A>> for W where W: Q<B, A> { const J: bool = <W as P<B, S<A>>>::K; }
impl Q<Loop, U> for W {}          // needs `W: R<Loop, Loop, S<U>>`, which needs `W: Q<Loop, U>`
```

`core.check.trait.acyclic` refuses the last line already if `R` has a law. Now it does so too if `R` has a run-time constant. It only counts a constant
where a trait is required as a supertrait or in a `where` clause, so `type Unsigned = u32` stays fine.

A small [Lean model](../../spikes/constant-values/README.md) proves that with these two rules every constant can be worked out (`all_work`), and that the
program above has no values (`loop_fails`). It assumes that evidence is a finite tree, as chapter 99 asks.

`C::FLAG`, a function body or a contract that names `C::Unsigned::FLAG`, and `<u32 as Int>::Unsigned::FLAG` all stay allowed. The compiler doesn't support
`C::Unsigned::FLAG` in an initializer today. It does build some initializers that the rule refuses, where a trait's argument is an associated type:
`<T as Helper<T::Item>>::H`. None is in std or in the examples.

### What this leaves open

- **A const parameter of another type than `usize`**, and a type that holds a constant of a type parameter, `[u8; C::BLOCK]` or
  `Flag<C::WIDE>`. Both need a value inside a core type, and get an RFC of their own. A draft of this one carried each value as a hidden empty type.
  That can't express `Flag<C::WIDE>` where `WIDE` is computed from a parameter, so it was dropped.
- **A `Static<T>` handle to a constant of a type parameter**, `S::STEPS` as a `Static<[u32; 2]>`. A function that returns the value
  has no address to give. It is designed with text constants.

- **`size_of<F::Out>()` in an initializer** builds today and is sound while a length in the core is a number. With `[u8; C::LEN]` it could lead back to
  the constant itself, so the RFC for that has to say what happens to it.

Until then the compiler refuses the first two as not supported.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.item` | `litmus-packages/constants/core-order.accept.json` |
| `core.check.const.item` | `litmus-packages/constants/own-wrapper.accept.json`, `litmus-packages/constants/core-value-type.reject.json`, `litmus-packages/constants/cycle-through-logic.reject.json` |
| `const.eval.order` | `litmus-packages/constants/own-wrapper.accept.json`, `litmus-packages/constants/cycle-through-logic.reject.json` |
| `core.check.trait.acyclic` | `litmus-packages/constants/projected-constant-elsewhere.accept.json`, `litmus-packages/constants/circle-through-supertrait.reject.json` |
| `const.impl.projected` | `litmus-packages/constants/projected-constant-elsewhere.accept.json`, `litmus-packages/constants/projected-constant.reject.json`, `litmus-packages/constants/projected-constant-default.reject.json`, `litmus-packages/constants/projected-constant-inlined.reject.json` |

`projected-constant.reject` was the accepted example `bound-names-no-constant` of RFC 0138. Its examples `cycle-far-away`, `cycle-through-equal-type`,
`cycle-through-hidden-call` and `cycle-through-member-tables`, and `cycle-through-type`, stay rejected. The new rule refuses them first, so the build changes the
error that they expect.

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
| Trust model and Lean model | No new trust and no new declaration in the Lean model. The core refuses a model that breaks `const.impl.projected`, in Lean first, so it doesn't rely on the type checker for that |

## Alternatives

- **The declaration of RFC 0138.** A proof could name a constant without repeating its value. It is one more construct in the
  kernel for something that logic fns do. RFC 0138 didn't say how the core refuses `Wide<X>` above.
- **Count every constant's model as a law**, so that no implementation of `Int` may be built from itself. It refuses `Unsigned = u32` for `u32`,
  which is ordinary code.
- **Count models as laws only in traits whose constants are named through an associated type somewhere.** It keeps the programs of RFC 0138, except where
  both patterns meet. But two packages that are fine alone could fail together, and one new implementation could make old ones wrong.

## Prior art

Lean and Coq have no constants apart from definitions without parameters, and a type class member that is a value is a field of the
instance. This RFC does the same for the logical half.

## Unresolved questions

None that blocks the build. One consequence to know: a constant's value stands in each proof that uses it, where RFC 0138 wanted a table of a
thousand numbers to be named. If that turns out to be slow, a use can call the constant's function, which changes no program.

Pull requests 918 and 1068 have the pairs, defaults and generic implementations. Not built yet are the replacement of
constants inside generic implementations (`FRAME` above is refused today), the two rules about circles. The program with `Q` can't be
written today either, since the compiler doesn't support a `where` bound on a type that is not a parameter.
