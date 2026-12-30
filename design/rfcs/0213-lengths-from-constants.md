# RFC 0213: a constant of a type parameter as a length

- **Status:** proposed
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) accepts `[u8; C::BLOCK]`, `Flag<C::WIDE>` and `Ring<Self::HALF>` in generic code. This RFC says how the core holds them, and how
it rules out a constant that is defined by itself through the size of a type. It accepts what RFC 0138 accepts, except for one circle through a trait value that RFC 0138 missed (see below). Accepting it authorizes step 6 of RFC 0138's build.

## Motivation

A cipher, a hash or a ring buffer that is generic over its block size needs a type that depends on a constant:

```proverb-loose
trait Cipher { const BLOCK: usize; }
fn pad<C: Cipher>(b: [u8; C::BLOCK]) -> [u8; C::BLOCK] { b }
```

Then a size can depend on a constant, and `size_of<T>()` lets a constant depend on a size. Together they can make a circle that no single declaration shows:

```proverb-loose
trait Int { const LEN: usize; type Unsigned: Int; }
struct Buf<D: Int> { b: [u8; D::Unsigned::LEN] }
impl<C> Int for Pad<C> { const LEN: usize = if size_of<C>() == 0 { 1 } else { 0 }; type Unsigned = Pad<C>; }
impl Int for K { const LEN: usize = 1; type Unsigned = Pad<Buf<K>>; }
```

`Pad<Buf<K>>::LEN` asks for the size of `Buf<K>`, which is `K::Unsigned::LEN`, and that is `Pad<Buf<K>>::LEN` again. It would be 1 if it is 0, and 0 if it is 1.
A proof could use the two equations and prove anything. The type checker refuses the program by `const.eval.order`, but the core must not depend on that.

## Design

The const argument of [RFC 0211](0211-const-values-in-the-core.md) gets a third case:

```proverb-loose
enum ConstArg {
    Value(Data),
    Param(Name),
    Constant(Path, Vec<Arg>),      // C::BLOCK, or Self::HALF of a generic impl: which constant, at which arguments
}
```

**When two are the same.** A constant is the same as the same constant at the same arguments. Even where `Pad` says `SIZE = C::BLOCK`, `Pad<C>::SIZE` and `C::BLOCK` are two lengths, as
`types.arg.const.same` asks. In a proof the constant is its logic fn of [RFC 0210](0210-constants-in-the-core.md), so `b.len() === C::BLOCK` holds for a `b: [u8; C::BLOCK]`.

**When it becomes a value.** As soon as its arguments are known. The compiler hands the core a table of values, and the kernel checks each against the constant's
definition by computation, after the check for circles. Sizes in it are worked out by the kernel, not taken from the compiler. So `pad<Aes>(b)` takes a `[u8; 16]`, and the compiler's arithmetic is not trusted.

**No circles.** Nikhil chose on 2026-12-30 that the core follows these itself. It starts from every declaration with its parameters unknown, goes to everything it names at the arguments given there, and
refuses the program if a constant, a static or a type *needs* itself at the same arguments. A pointer to a type names it but doesn't need it, so lists and trees stay fine. All of this is as `const.eval.order`
says. Proofs count too, also those the compiler found.

The core already walks the instances of a program that way for `gen.recursion`, and keeps the result between edits. That walk follows only code that runs. It now also follows
constants, sizes, lengths and logical code, but only if the program or one of its libraries has a constant as a const argument. std has none, and the first one there would switch the walk on for every program, so that needs a measurement. Every other program is checked as today: without such an argument no size depends on a constant of a
type parameter, and RFC 0210's rules are enough.

**One more circle.** Making a trait value hides a type, and code that opens it can ask for the size of a type that the hidden one leads to, such as `size_of<<C::Un as Tr2>::Z>()`.
RFC 0138 follows only the constants of such a type. If the circle lies in an associated type, the program would be accepted with a size that doesn't exist. The same goes for a type given to a generic method of a trait value. So the associated types are followed too, in
the type checker as well.

**Why this should be enough.** `needed_have_values` in the [Lean model](../../spikes/constant-values/README.md) proves the main step: if everything that a program names can be worked out, there are
values for which all definitions hold at once, so nothing false follows from them. A size, a logic fn and a proof are each one more constant there. Two things are not proved yet:

- types whose arguments are such constants, since the model leaves const arguments out;
- logic fns that call themselves, which the model would refuse. A group of them has to count as one definition there.

The build proves both in Lean first. If that fails, the RFC comes back before any of it is used.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.value` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-wrong.reject.json` |
| `core.check.const.order` | `litmus-packages/constants/size-chain.accept.json`, `litmus-packages/constants/size-behind-pointer-of-parameter.accept.json`, `litmus-packages/constants/size-circle-unused.accept.json`, `litmus-packages/constants/size-circle.reject.json`, `litmus-packages/constants/size-circle-in-proof.reject.json` |
| `const.eval.order` | `litmus-packages/constants/state-of-itself.accept.json`, `litmus-packages/constants/size-circle-hidden.reject.json`, `litmus-packages/constants/size-circle-hidden-call.reject.json` |

The build adds programs in `litmus-chapter13/` for each rule, since the type checker refuses most wrong programs before the core sees them.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One more circle is an error, through a trait value. |
| Contracts, logic and proofs | A fact `C::BLOCK === 16` still makes no two types the same. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. A compiled function sees only values. |
| Modules, compilation and caching | A library is checked with its parameters unknown, and a program that uses it follows the library's declarations at its own arguments. So a stored library keeps, for each declaration, what it names and needs. What was followed is kept between edits. The cost falls on programs with such types, and the build measures it. |
| C interoperability | None. |
| Diagnostics | An error shows the path of the circle, as `const.eval.order` does. |
| Trust model and Lean model | The walk over what a program names is trusted, as part of `trusted.core-checker`. The Lean model comes first: the walk, and a proof that what it accepts meets the condition of `needed_have_values`, with the two missing cases. |

RFC 0212 (smaller enums), still a draft, may make the size of an enum depend on proofs about its payload. Those proofs are then among what a size leads to.

## Alternatives

- **Trust the type checker's check.** Less work, but a bug there could let a false proof through. Nikhil decided against it.
- **Judge each declaration alone.** Three such rules were tried and reviewed. Each missed a circle, through an associated type of an associated type, a supertrait, or a constant made from `len()`. Closing them all would refuse
  ordinary code such as `struct Session<S: Suite> { key: [u8; S::Cipher::KEY] }`.
- **Hide in generic code what a constant made from a size is.** A generic implementation could then not prove a law about its own constant.
- **Leave it out.** Then generic code over a block size takes the length as a const parameter of its own.

## Prior art

Rust's stable const generics refuse `[u8; C::BLOCK]` for a type parameter `C`. Its unstable `min_generic_const_args` treats such a constant like an associated type, and reports a circle when it works a value
out. Rust has no proofs, so a circle there is a compile error and never a false fact.

## Unresolved questions

None beyond whether to accept it.
