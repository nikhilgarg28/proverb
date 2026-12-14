# RFC 0064: Tuple comparisons for 1 to 12 components, in the library

- **Status:** accepted
- **Issue:** issues/tuple-comparison-arity.md
- **Supersedes:** none

## Summary

[RFC 0005](0005-type-and-numeric-decisions.md) decision T1-T2 says the
compiler generates "checked tuple implementations at each used arity", and
`gen.std.tuple-impl` says there is "no fixed arity cap". This RFC replaces
that one part. The standard library declares `PartialEq`, `Eq`,
`PartialOrd` and `Ord` for `()` and for tuples of 1 to 12 components, with
the model relations those traits require, and nothing is generated when a
program is built. A tuple of 13 or more components has no comparison
implementations. `gen.std.equality` and `gen.std.ordering`, which gave
tuples comparisons at any arity, now refer to that limit. The rest of T1-T2 is unchanged: comparisons
are component-wise and lexicographic, under the same bound on every
component, and `Option` and `Result` keep their variant order.

The owner decided this on 2026-12-12 in the thread "Close elab gaps in
litmus programs". It was a choice among three placements: one build-wide
generated module, generation per package after typing, or a fixed set in
std. This RFC records that choice and its rule. Nothing here has been run;
the examples are paper examples until the build PR.

## Motivation

```
fn ordered() -> bool { (1u32, 100u32) < (2u32, 0u32) }
```

Generated tuple implementations cannot live in the package that compares
the tuples. The orphan rule refuses them there (P0109: neither the trait
nor the type is the package's). So they have to belong to a place the
standard library owns. To generate them per build, the compiler would
first scan every package in the build, dependencies included, for the
arities used, then generate and check the implementations, and only then
type-check. That adds a serial step before any parallel work, which the
owner rejected for compile time. Rust takes the same approach: `core`
implements the comparison traits for tuples of up to 12 components through
a macro, and longer tuples have none.

## Design

```
let a = (1u32, 100u32);
let b = (2u32, 0u32);
a < b                        // true: the first components decide
(0u32, 1u32, .., 11u32) == (0u32, 1u32, .., 11u32)   // 12 components: compares
(0u32, 1u32, .., 12u32) == (0u32, 1u32, .., 12u32)   // 13: P0206, no `==`
```

For `()`, and for each arity n from 1 to 12, std declares the following for
`(A1, .., An)`. `()` is included, as Rust implements it apart from its tuple
macro, so `Option<()>` and `Result<(), E>` keep their comparisons
(`gen.std.equality`: the bounds apply even to empty aggregates).

- `impl<A1: ?Discard + PartialEq, ..> PartialEq`. Here `eq` gives
  `r <==> self == other`, and its body is `self.0 == other.0 && ..`.
- `impl<A1: ?Discard + Eq, ..> Eq`.
- `impl<A1: ?Discard + PartialOrd, ..> PartialOrd`. Here `partial_cmp`
  compares components in order and stops at the first result that is not
  `Some(Equal)`. `<`, `<=`, `>` and `>=` use it as `ops.trait.compare` says.
- `impl<A1: ?Discard + Ord, ..> Ord`. Here `cmp` is lexicographic, with
  std's `Ord` contract.
- `PartialEquiv`, `Equiv` and `TotalOrder` on the tuple's model (the tuple
  of its components' models, `types.logical.model.structural`),
  component-wise and lexicographic. `PartialEq`, `Eq` and `Ord` require
  them of the model (the table above `gen.std.equality`), and a structural
  model has no `==` without them (`gen.derive.model.relations`).

These are written once from a template, as std's integer files are
(`cargo xtask std`), and are checked by `proverb std build` with the rest of
the library. A program that compares tuples uses them like any other
library implementation. A tuple of 13 or more components implements none
of the four traits, so `==` on it is the ordinary "`==` is not defined"
error (P0206). The same follows elsewhere: a `T: PartialEq` bound is not met
at such a tuple, `#[derive(PartialEq)]` fails on a struct with a
13-component tuple field, and logical `==` is not defined on its model,
while `===` (logical equality) still is. Copy is structural
(`core.type.copy`) and Clone and patterns, `matches!` included, do not use
these traits, so none of them is capped. Proverb declares no `Hash`,
`Debug` or `Default` for tuples; whenever it does, the same limit applies. A user cannot add the implementations either, because of
the orphan rule. Twelve can later be raised to a larger number without
changing any other rule.

## Rules

| Rule | Examples |
|---|---|
| `gen.std.tuple-impl` | `litmus/type-numeric/tuple-arity.accept.prvb`, `litmus-packages/type-numeric/tuple-one.accept.json`, `litmus-packages/type-numeric/tuple-unit.accept.json`, `litmus-packages/type-numeric/tuple-past-twelve.reject.json` |
| `gen.std.equality` | `litmus-packages/type-numeric/tuple-one.accept.json`, `litmus-packages/type-numeric/tuple-unit.accept.json`, `litmus-packages/type-numeric/tuple-past-twelve.reject.json` |
| `gen.std.ordering` | `litmus-packages/type-numeric/tuple-one.accept.json` |

`litmus/type-numeric/tuple-arity.accept.prvb` changes. It compared
17-component tuples, which this RFC rejects, so it now compares
12-component tuples. The 17-component comparison it held becomes a
13-component rejection in the package case. The rejection is a package case
for now because the checker still compares tuples of any length, so a
single-file reject would fail today's litmus run; the build PR adds it as
`litmus/type-numeric/tuple-past-twelve.reject.prvb`.
`litmus/type-numeric/tuple-arity.reject.prvb` stays RFC 0005's example of a
component without `PartialEq`; this RFC does not change it.

Records updated: `design/TRUST.md` (the type and numeric obligations) and
the open task `issues/type-checking-reconciliation.md`, which both named
generated tuple implementations. On acceptance, `CHANGELOG.md` gains an
entry and RFC 0005's T1-T2 row notes this amendment.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `()` and tuples of up to 12 components meet `PartialEq`, `Eq`, `PartialOrd`, `Ord` bounds when their components do; longer tuples meet none |
| Contracts, logic and proofs | The contracts are std's trait contracts; std declares `PartialEquiv`, `Equiv`, `TotalOrder` on the models of tuples up to 12 components; logical `==` is undefined past 12, `===` is not affected |
| Ownership and permissions | None |
| Erasure and runtime behavior | Ordinary library implementations, compiled as any generic std impl |
| Modules, compilation and caching | No build-time generation or scan; the implementations are part of the checked std sysroot |
| C interoperability | None |
| Diagnostics | Comparing tuples of more than 12 components reports P0206 |
| Trust model and Lean model | No new trusted code; the bodies are checked like other std bodies |

## Alternatives

- **One build-wide generated module, cached per arity.** No cap. It needs
  a scan of every package in the build before type checking, a serial
  step the owner rejected.
- **Generation per package after a first type pass.** This gives the exact
  arities used, but needs two passes. Two packages could also generate the
  same implementation, which coherence would then have to reconcile.
- **A fixed set in std, plus generation above it.** This keeps both
  mechanisms. The owner preferred one, as in Rust.
- **A larger fixed set (20).** The owner allowed this if a real need shows
  up. Each arity adds four implementations whose bodies and proofs grow
  with n, so the sysroot's build time and size grow quadratically with the cap.

## Prior art

Rust's `core::tuple` uses the `tuple_impls!` macro, which implements
`PartialEq`, `Eq`, `PartialOrd`, `Ord`, `Debug`, `Hash` and `Default` for
tuples of up to 12 elements. Longer tuples have no implementations, and
Rust has no variadic generics to make more. Rust capped arrays the same
way (at 32) until const generics removed that cap in Rust 1.47.

## Unresolved questions

None for the owner beyond accepting the RFC. The cap is 12, and raising it
to 20 is pre-approved if needed.

Implementation sequence (build PRs, after acceptance):

1. Core models tuples as the tuple of their components' models (built,
   not yet on main).
2. Proof search proves a tuple's equality from its components'
   equalities.
3. The std template and `cargo xtask std` write the impls and model
   relations for `()` and arities 1 to 12.
   The type checker then stops treating tuples as comparable component by
   component without an implementation; selection finds these
   implementations instead.
4. The examples above run, the litmus marks are recorded, and the
   std coverage list is re-blessed.
