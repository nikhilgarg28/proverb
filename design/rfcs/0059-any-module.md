# RFC 0059: The module that declares `Any`

- **Status:** draft
- **Issue:** issues/any-module.md
- **Supersedes:** none

## Summary

RFC 0012 made `Any`, the type former of trait values, a name of the
prelude, but did not say which module of `std` declares it. `mod.prelude`
lists each prelude name with its module, and `mod.std.builtin` lists the
names `std` declares by rule rather than in source. `Any` is in neither.

This RFC puts `Any` in a new module, `std::any`, declared by rule there,
and adds it to the prelude table. Accepting it authorizes those two
changes to chapter 16 and nothing else: what `Any` means stays as RFC
0012, RFC 0053, RFC 0022 and RFC 0057 decided. The owner chose the module
on 2026-12-11 (decision A1 of the issue).

The compiler's name resolution on the trait values build branch already
declares `Any` this way (`compiler/crates/resolve/src/names.rs`, with an
empty `std/any/any.prvb`), and the repository check reports the
mismatch with chapter 16 until this RFC lands there. On this design
branch the check reports the converse, that chapter 16 has `Any` and the
compiler does not, because a design change may not touch the compiler.
Nothing here has been run beyond that branch's resolution tests.

## Motivation

Every decided trait value example writes `Any` with no import:

```proverb
pub trait Show { fn show(&self) -> u32; }
fn total(v: Any<|S: Show| -> Box<S>>) -> u32 { .. }
```

A prelude name needs a home module: that is where a qualified path
reaches it (`std::any::Any`), where an import names it, and the module
`mod.coherence` and `mod.method.own` speak of. Without a row, the
compiler's prelude table and chapter 16 cannot agree.

## Design

`Any` is declared by rule in `std::any`. The module has no source items
today; it is the natural place for later trait value items, such as the
downcasts of RFC 0054. `Any` is usable in every file without an import,
and may also be named `std::any::Any` or imported from there.

`Any` names a type, and the same name is its constructor and its pattern
(`gen.any.construct`, `gen.any.destructure`), as a tuple struct's name is.
So it is found both where a type is expected and where a value or a
pattern's constructor is.

## Rules

| Rule | Examples |
|---|---|
| `mod.prelude` | `litmus-packages/any-module/prelude-any.accept.json`, `litmus-packages/any-module/qualified-any.accept.json` |
| `mod.std.builtin` | `litmus-packages/any-module/qualified-any.accept.json`, `litmus-packages/any-module/wrong-module.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | `std` gains the module `any`. A user module or import may shadow the prelude's `Any` as it may any prelude name. |
| C interoperability | None. |
| Diagnostics | An import of `Any` from another module is the usual "not found" error. |
| Trust model and Lean model | None in the trust model. The Lean reference of name resolution lists `Any` among its built-in and prelude names. |

## Alternatives

- `std::marker`, beside `Copy` and `Discard`. It holds classes, not type
  formers, and later trait value items would crowd it.
- `std::logical`. Most trait values hold run-time data; the module is for
  logical types.

## Prior art

Rust's `std::any` holds `Any`, `TypeId` and type names. Ours shares the
name, not the meaning: Rust's `dyn Any` is a type with downcasts, ours is
the former of every trait value type.

## Unresolved questions

None. Decision A1 is decided. After acceptance the build branch drops the
repository check's one error.
