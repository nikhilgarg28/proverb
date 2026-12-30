# RFC 0211: values as const arguments in the core

- **Status:** proposed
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

It accepts what RFC 0138 accepts, with one exception: two types can't need each other through a const parameter (see below). Accepting it authorizes the core part of step 4 of RFC 0138, for run-time const parameters.
An argument computed from a generic parameter, such as `[u8; C::BLOCK]`, `Flag<C::WIDE>` or `Ring<Self::HALF>`, stays unsupported until RFC 0213.

## Motivation

[RFC 0210](0210-constants-in-the-core.md) left const parameters of other types open, since they need a value inside a core type.
The other way is a hidden empty type for each value, `Flag<true>` as `Flag<True>`. A hand-written trial of that works, but each value then
needs a type, a trait and an implementation in the core, and it can't be extended to `Flag<C::WIDE>` later.

## Design

A const parameter in the core has a type, which the core checks itself: it is plain data of a fixed size, names no generic parameter,
and holds no proof, permission, `Ptr` or function pointer. A const argument is a value of that type or a const parameter in scope. An array length is a const
argument of type `usize`, as today.

```proverb-loose
enum ConstArg {
    Value(Data),     // 16, true, 'x', "north", (1, 2), Unit::Meter
    Param(Name),     // N
}
```

The compiler works a constant expression out before it hands the type to the core, as it does for lengths. So `Flag<{ 1 < 2 }, 'x'>` arrives as `Flag<true, 'x'>`.

**The one exception.** RFC 0138 doesn't rule this out, and here it is an error, since each type would need the other to exist first:

```proverb-loose
enum Kind { Leaf, Node(Static<Tag<{ Kind::Leaf }>>) }
struct Tag<const K: Kind> {}
```

**In a proof** a value is its snapshot and a parameter is a variable of type `Snap<T>`. So `on` below proves its promise in generic code, and
a caller with a `Flag<false, 'x'>` knows that the result is `false`:

```proverb-loose
fn on<const ON: bool, const C: char>(f: &Flag<ON, C>) -> (r: bool) gives(@(r === ON)) { ON }
```

**When two are the same.** Two values are the same when they are equal part by part: a text by its bytes, a handle to static data by what it points to, and
`[0; 4]` as `[0, 0, 0, 0]`. A float compares by its bits, so `0.0` and `-0.0` differ, as their snapshots do. A parameter is the same only as itself. So comparing types never searches for a proof.

**Handles.** With `struct Named<const NAME: Static<str>>`, two statics that hold the same text give one type, so `NAME` in a function is a handle to some static with
that text. Nothing says which one, and no proof can tell. This adds a second way to have a handle to `core.check.static-addr`, which today allows only `&static p`.

**Private fields.** `S<{ keys::MAIN }>` puts the whole value into the type, also where `MAIN` has private fields. The core holds all of it. That
such a value was built inside its module is checked by the type checker, not again by the core. A message shows the constant's name if the source wrote one, and
otherwise the type without its private parts. A proof outside the module can't use them (`const.use`).

**In a compiled function** the parameter is its value, and a function is compiled once for each (`gen.compile.const`), as for lengths today.

The core gets finished values, and a value names no constant, so this adds no way for a constant to be defined by itself.

## Rules

The proposed text is in [chapter 138](../../spec/138-proposed-constants.md).

| Rule | Examples |
|---|---|
| `core.syntax.const.arg` | `litmus-packages/constants/parameter-values.accept.json`, `litmus-packages/constants/parameter-type-dependent.reject.json` |
| `types.param.const` | `litmus-packages/constants/parameter-values.accept.json`, `litmus-packages/constants/parameter-type-of-itself.reject.json`, `litmus-packages/constants/parameter-type-through-third.reject.json` |
| `core.check.const.arg` | `litmus-packages/constants/parameter-values.accept.json`, `litmus-packages/constants/parameter-float-nan.accept.json`, `litmus-packages/constants/parameter-values-differ.reject.json`, `litmus-packages/constants/parameter-handle-differs.reject.json`, `litmus-packages/constants/parameter-float-zero.reject.json` |
| `core.check.static-addr` | `litmus-packages/constants/parameter-handle.accept.json`, `litmus-packages/constants/parameter-handle-content.reject.json` |
| `core.dyn.static` | `litmus-packages/constants/parameter-handle.accept.json`; a rejection isn't possible, since it only says what is in memory |

The type checker refuses most of these programs before the core sees them. The build adds programs in `litmus-chapter13/` for each condition of the
two core rules, among them a linear type, a private field and a value of the wrong type.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One restriction, in `types.param.const`: the type of a const parameter can't lead back to the declaration with the parameter. |
| Contracts, logic and proofs | A const parameter of any type can be named in a contract, as one of type `usize` can today. |
| Ownership and permissions | None. A const argument holds no permission. |
| Erasure and runtime behavior | None. A compiled function sees only values. |
| Modules, compilation and caching | An instance is told apart by its values, so cache keys contain them. The key that `typeid` compares does too: two different values never give one key, and equal values always give the same one. |
| C interoperability | None. |
| Diagnostics | A type shows its values as the source writes them, and a constant with private fields by its name. |
| Trust model and Lean model | The core compares more kinds of values when it compares types, and that comparison is trusted (`trusted.kernel` in design/TRUST.md, changed when the build lands). That `1 < 2` became `true` is not checked by the core, as for lengths today: a mistake there gives another type than the one written, but no false proof. The same goes for a value with private fields that another module wrote into a type: such a value is plain data without a proof or a permission. The Lean model gets the same change first, with the proof that two types have the same key exactly when they are the same. |

## Alternatives

- **A hidden type for each value**: see the motivation.
- **Turn every value into a number**, such as `true` into 1. The core would need no new values, but proofs and messages would have to turn
  them back, and a text has no such number of a reasonable size.
- **Only scalars.** That covers `bool`, `char` and the integers, and leaves out `Unit::Meter` and texts, which RFC 0138 accepts.

## Prior art

Rust's stable const generics take integers, `bool` and `char`. Its unstable `adt_const_params` adds structs, enums and `&'static str`, and compares them
as built up from their parts too, as "structural equality".

## Unresolved questions

None beyond whether to accept it. The build goes in this order: the Lean model, the kernel, erasure, and then the type checker and the elaborator. A user's own type,
such as `Unit`, also needs std's trait `Structural` (`types.class.structural`), which is not built yet. Scalars and texts don't. The examples
are written by hand and have not been run.
