# RFC 0211: values as const arguments in the core

- **Status:** draft
- **Issue:** issues/constants.md
- **Supersedes:** none

## Summary

[RFC 0138](0138-constants.md) lets a const parameter have any type whose values can be written down and compared part by part. The core has only const parameters of
type `usize`. This RFC lets it hold the others:

```proverb-loose
struct Flag<const ON: bool, const C: char> {}
struct Named<const NAME: Static<str>> {}
struct Length<const U: Unit> { n: u32 }
```

It changes nothing about which programs are accepted. Accepting it authorizes the build of step 4 of RFC 0138.
The constant of a type parameter as an argument, `[u8; C::BLOCK]` or `Flag<C::WIDE>`, is not part of it.

## Motivation

[RFC 0210](0210-constants-in-the-core.md) left const parameters of other types open, since they need a value inside a core type.
The other way is a hidden empty type for each value, `Flag<true>` as `Flag<True>`. A hand-written trial of that works, but each value then
needs a type, a trait and an implementation in the core, and it can't be extended to `Flag<C::WIDE>` later.

## Design

A const parameter in the core has a type, and a const argument is a value of that type or a const parameter in scope. An array length is a const
argument of type `usize`, as today.

```proverb-loose
enum ConstArg {
    Value(Data),     // 16, true, 'x', "north", (1, 2), Unit::Meter
    Param(Name),     // N
}
```

The compiler works a constant expression out before it hands the type to the core, as it does for lengths. So `Flag<{ 1 < 2 }, 'x'>` arrives as `Flag<true, 'x'>`.

**In a proof** a value is its snapshot and a parameter is a variable of type `Snap<T>`. So `on` below proves its promise in generic code, and
a caller with a `Flag<false, 'x'>` knows that the result is `false`:

```proverb-loose
fn on<const ON: bool, const C: char>(f: &Flag<ON, C>) -> (r: bool) gives(@(r === ON)) { ON }
```

**When two are the same.** Two values are the same when they are written the same, part by part: a text by its bytes, and a handle to static data by what it points to.
Proofs in a value are checked where the value is written, and aren't compared. A parameter is the same only as itself. So comparing types never searches for a proof.

**In a compiled function** the parameter is its value, and a function is compiled once for each (`gen.compile.const`), as for lengths today.

A value can't refer to an implementation or to a type parameter, so this adds no way for a constant to reach itself.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.arg` | `litmus-packages/constants/parameter-values.accept.json`, `litmus-packages/constants/parameter-values-differ.reject.json` |
| `core.check.const.arg` | `litmus-packages/constants/parameter-values.accept.json`, `litmus-packages/constants/parameter-values-differ.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None in what a program may write. |
| Contracts, logic and proofs | A const parameter of any type can be named in a contract, as one of type `usize` can today. |
| Ownership and permissions | None. A const argument holds no permission. |
| Erasure and runtime behavior | None. A compiled function sees only values. |
| Modules, compilation and caching | An instance is told apart by its values, so cache keys contain them. The key that `typeid` compares does too: two different values, or values of two types, never give one key. |
| C interoperability | None. |
| Diagnostics | A type shows the value as the source writes it. |
| Trust model and Lean model | The core compares more kinds of values when it compares types. The Lean model gets the same change first, with the proof that different types keep different keys. |

## Alternatives

- **A hidden type for each value**: see the motivation.
- **Turn every value into a number**, such as `true` into 1. The core would need no new values, but proofs and messages would have to turn
  them back, and a text has no such number of a reasonable size.
- **Only scalars.** That covers `bool`, `char` and the integers, and leaves out `Unit::Meter` and texts, which RFC 0138 accepts.

## Prior art

Rust's stable const generics take integers, `bool` and `char`. Its unstable `adt_const_params` adds structs, enums and `&'static str`, and compares them
as built up from their parts too, as "structural equality".

## Unresolved questions

None beyond whether to accept it. The build goes in this order: the Lean model, the kernel, erasure, and then the type checker and the elaborator. The examples
are written by hand and have not been run.
