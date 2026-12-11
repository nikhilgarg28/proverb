# RFC 0059: The modules that declare `Any` and `Closed`

- **Status:** proposed
- **Issue:** issues/any-module.md
- **Supersedes:** none

## Summary

RFC 0012 made `Any`, the type former of trait values, a name of the
prelude, but did not say which module of `std` declares it. `mod.prelude`
lists each prelude name with its module, and `mod.std.builtin` lists the
names `std` declares by rule rather than in source. `Any` is in neither.

This RFC puts `Any` in a new module, `std::any`, declared by rule there,
and adds it to the prelude table. RFC 0053 likewise made `Closed` a class
written in bounds (`gen.any.closed`) without a module; this RFC declares
it by rule in `std::marker`, beside `Copy`, `Discard` and `Logical`, and
in the prelude (decision A2, recommended, not yet chosen by the owner). It also says that every path or import
reaching `std::any::Any` is "the prelude's `Any`" that RFC 0057's rules
speak of, so `std::any::Any<|S: Show| -> Box<S>>` and a renamed import
read the bars as hidden types. Accepting it authorizes those two
changes to chapter 16 and nothing else: what `Any` means stays as RFC
0012, RFC 0053, RFC 0022 and RFC 0057 decided. The owner chose the module
on 2026-12-11 (decision A1 of the issue).

The compiler's name resolution and its Lean reference on the trait values
build branch (`claude/trait-values-surface-build`) already declare `Any`
this way (`compiler/crates/resolve/src/names.rs`,
`lean/Reference/Resolve.lean`, an empty `std/any/any.prvb`). The
repository check compares the compiler's prelude table with chapter 16,
so it reports one error on each side until the two meet: on this design
branch, chapter 16 has `Any` and the compiler does not, because a design
change may not touch the compiler; on the build branch, the converse. The
build branch merges this branch, which ends both. Nothing here has been
run beyond that branch's resolution tests.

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
today; later trait value items may go there, such as the downcasts
planned for RFC 0054 (the number is reserved; nothing is written). `Any`
is usable in every file without an import, and may also be named
`std::any::Any` or imported from there, under its own name or another.
Each of these is the prelude's `Any` for `syntax.any.type` and
`syntax.any.pattern`. A file may still declare its own `Any`, which
shadows the prelude's as any declaration does (`mod.prelude`); its
arguments are then read as a closure's type.

No `impl` block names `Any` (`gen.any.no-impl`), so `std::any` is the
module of no inherent methods, unlike `std::prim`.

`Closed` is a class like `Copy` and `Discard`: it is written in the bound
of a type, const or logical parameter (`fn wrap<C: Show + Closed>`,
`a: AllocId + Closed`) and no `impl` names it. So it is declared by rule
in `std::marker` with them and is in the prelude, and a bound writes it
with no import:

```proverb
pub trait Show { fn show(&self) -> u32; }
fn wrap<C: Show + Closed>(c: Box<C>) -> Any<|S: Show| -> Box<S>> { Any(c) }
```

`Any` names a type, and the same name is its constructor and its pattern
(`gen.any.construct`, `gen.any.destructure`), as a tuple struct's name is.
So it is found both where a type is expected and where a value or a
pattern's constructor is.

## Rules

| Rule | Examples |
|---|---|
| `mod.prelude` | `litmus-packages/any-module/prelude-any.accept.json`, `litmus-packages/any-module/qualified-any.accept.json`, `litmus-packages/any-module/prelude-closed.accept.json` |
| `mod.std.builtin` | `litmus-packages/any-module/qualified-any.accept.json`, `litmus-packages/any-module/shadowed-any.reject.json`, `litmus-packages/any-module/qualified-closed.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | `std` gains the module `any`. A user module or import may shadow the prelude's `Any` as it may any prelude name. |
| C interoperability | None. |
| Diagnostics | An import of `Any` from another module is the usual "not found" error. `dyn Trait`, which a Rust programmer may write after seeing `std::any::Any`, already has its own error pointing to `Any<\|S: B\| -> Body>` (`gen.no-dyn`). |
| Trust model and Lean model | None in the trust model. Build work: the Lean reference of name resolution lists `Any` among its built-in and prelude names, as the compiler does. |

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

None. Decision A1 is decided. The repository check's one error on each
branch ends when the build branch merges this one (see Summary).
