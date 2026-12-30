# RFC 0213: a constant of a type parameter as a length

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) accepts `[u8; C::BLOCK]`, `Flag<C::WIDE>` and `Ring<Self::HALF>` in generic code. This RFC says how the core holds them, and how
it rules out a constant that is defined by itself through the size of a type. It changes nothing about which programs are accepted. Accepting it authorizes step 6 of RFC 0138's build.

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

**When it becomes a value.** As soon as its arguments are known. The compiler hands the core the value, and the kernel checks it against the constant's
definition by computation. So `pad<Aes>(b)` takes a `[u8; 16]`, and the compiler's arithmetic is not trusted.

**No circles.** Nikhil chose on 2026-12-30 that the core follows these itself. It starts from every declaration with its parameters unknown, goes to everything it names at the arguments given there, and
refuses the program if a constant, a static or a type comes back to itself at the same arguments. Proofs count too, also those the compiler found.

The core already walks the instances of a program that way for `gen.recursion`, and keeps the result between edits. That walk follows only code that runs. It now also follows
constants, sizes, lengths and logical code, but only in a program that has a constant as a const argument. Every other program is checked as today: without such an argument no size depends on a constant of a
type parameter, and RFC 0210's rules are enough.

**Why this is enough.** `needed_have_values` in the [Lean model](../../spikes/constant-values/README.md) proves it: if everything that a program names can be worked out, there are
values for which all definitions hold at once. So nothing false follows from them. In that model a size, a logic fn and a proof are each one more constant.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.arg` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-fixed.reject.json` |
| `core.check.const.value` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-wrong.reject.json` |
| `core.check.const.order` | `litmus-packages/constants/size-chain.accept.json`, `litmus-packages/constants/size-circle.reject.json`, `litmus-packages/constants/size-circle-in-proof.reject.json` |

The build adds programs in `litmus-chapter13/` for each rule, since the type checker refuses most wrong programs before the core sees them.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in what a program may write. |
| Contracts, logic and proofs | A fact `C::BLOCK === 16` still makes no two types the same. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. A compiled function sees only values. |
| Modules, compilation and caching | A library is checked with its parameters unknown, and a program that uses it follows the library's declarations at its own arguments. What was followed is kept between edits. The cost falls on programs with such types, and the build measures it. |
| C interoperability | None. |
| Diagnostics | An error shows the path of the circle, as `const.eval.order` does. |
| Trust model and Lean model | The walk over what a program names is trusted, as part of `trusted.core-checker`. The Lean model comes first: the walk, and a proof that what it accepts meets the condition of `needed_have_values`. |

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
