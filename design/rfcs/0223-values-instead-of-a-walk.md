# RFC 0223: a table of values rules out circular sizes

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0213](0213-lengths-from-constants.md) lets a constant of a type parameter be an array length, `[u8; C::BLOCK]`, and has the core search the whole
program for a constant that needs itself. This RFC takes that search out of the core. The core already checks every value that a constant has as a const argument, and that check alone keeps false facts out.

Programs are accepted and refused as before: the type checker still reports every circle by `const.eval.order`. This changes one decision of Nikhil's, from 2026-12-30: "The core follows them itself". Accepting
the RFC authorizes building RFC 0213 this way. The core model has been tried on the programs below. Nothing is built in the compiler.

## Motivation

The search is the largest piece of trusted code in RFC 0213. It has to follow types, proofs, logic fns, associated types, trait values and libraries, and a place that it forgets is a hole. Three simpler versions had one.
It also costs compile time as soon as one library uses such a length.

## Design

The compiler gives the core a table with the value of each constant that is a const argument at known types:

```proverb-loose
trait Int { const LEN: usize; type Unsigned: Int; }
struct Buf<D: Int> { b: [u8; D::Unsigned::LEN] }
impl<C> Int for Pad<C> { const LEN: usize = if size_of<C>() == 0 { 1 } else { 0 }; type Unsigned = Pad<C>; }
impl Int for J { const LEN: usize = 1; type Unsigned = Pad<u32>; }        // table: Pad<u32>::LEN = 0
impl Int for K { const LEN: usize = 1; type Unsigned = Pad<Buf<K>>; }     // table: Pad<Buf<K>>::LEN = ?
```

For an entry, the kernel works out the constant's own definition and compares. Where that needs another such constant, or this one again, it reads the table. For `Pad<Buf<K>>::LEN` the entry `n` makes the size of `Buf<K>` equal to `n`, so the
definition gives 1 if `n` is 0, and 0 if not. No `n` passes. Without an entry, the length has no term, and the core refuses every proof, size and instance that asks for it.

**Why nothing false follows.** In every term that the kernel sees, such a constant at known types is a number. It is never a name with an equation. The kernel has checked that this number is what the definition gives, with all other
constants at their numbers too. So the numbers satisfy all definitions at once, which is what RFC 0213 wanted the search to ensure. No axiom is added, so a wrong table can only make a check fail.

**A circle that agrees with itself.** `LEN = size_of<Buf<K>>()`, with a `Buf<K>` of `LEN` bytes, fits every number. The core accepts any entry. That is harmless, since one number is used everywhere, in proofs and at run time. The type checker still
refuses the program, because which number it gets would be the compiler's whim.

**Generic code.** At types that aren't known there is no entry, and the core uses the definition: `Pad<C>::LEN` is `if size_of<C>() == 0 { 1 } else { 0 }`. If the definition leads back to the same constant at the same arguments, or through more than 64 constants, it
has no term. A proof that asks for it is refused.

**Trait values.** Code that opens a trait value knows the sizes and constants of the hidden type only as unknown numbers, and the laws of its bounds. Whoever makes the value gives proofs of those laws at the real type, where the table is
used. If a size there doesn't exist, those proofs have no term.

**What stays in the type checker.** `const.eval.order` is unchanged, with RFC 0213's addition about trait values. A mistake in it can no longer matter for soundness. It could only cause a worse message, or let a circle that agrees with itself through.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md). `core.check.const.order` is removed.

| Rule | Examples |
|---|---|
| `core.check.const.value` | `litmus-packages/constants/trait-constant-argument.accept.json`, `litmus-packages/constants/trait-constant-argument-wrong.reject.json`, `litmus-packages/constants/size-chain.accept.json`, `litmus-packages/constants/size-circle.reject.json` |
| `const.eval.order` | `litmus-packages/constants/state-of-itself.accept.json`, `litmus-packages/constants/size-circle-hidden.reject.json`, `litmus-packages/constants/size-circle-hidden-call.reject.json` |

The build adds core programs in `litmus-chapter13/`, since the type checker refuses the circles before the core sees them.

## What was tried

In the Lean model of the core, with `LEN<T>` as the length and a definition that asks for the size of `T`:

| Program | Table | Result |
|---|---|---|
| `Buf<u8>` | the right value | accepted |
| `Buf<u8>` | a wrong value, or two entries | refused |
| `K` above, simplified | 0, 1 or 2 | refused each time |
| `K` with a circle that agrees with itself | 5 | accepted |
| a generic struct in such a circle | none | accepted, and its size has no term |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | A proof about a length that has no value is refused. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. A length without a value can't be compiled. |
| Modules, compilation and caching | The core no longer walks through proofs and types, and a library doesn't have to record what it names. Each entry costs one check. |
| C interoperability | None. |
| Diagnostics | None: the type checker reports circles, with their path. |
| Trust model and Lean model | Less trusted code: the table's check replaces the walk. The Lean model comes first. |

## Alternatives

- **Keep the search (RFC 0213).** It refuses the same wrong programs a second time, and more code has to be right.
- **Refuse circles that agree with themselves in the core too.** That needs the search again, for no gain in soundness.

## Prior art

As in RFC 0213. Lean and Rocq avoid the question, since a definition there can't mention itself.

## Unresolved questions

None.
