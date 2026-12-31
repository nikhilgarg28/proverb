# RFC 0226: Crates of Rust and Proverb modules

- **Status:** draft
- **Issue:** issues/mixed-crates.md
- **Supersedes:** none

## Summary

A Rust crate may have modules written in Proverb. `flow.rs` becomes `flow.prvb`,
nothing else in the crate changes, and `cargo build` still builds it. Rust and
Proverb code in the crate use each other's functions and types directly.

This draft proposes one answer to each question. **The owner has accepted none of
them**, and the ones that need a decision are marked **open** below and listed in
[the issue](../../issues/mixed-crates.md). Adopting Rust's references in the
language is also open. It is a separate decision, and nothing here depends on it.

It would change two decisions: `use` could name Rust items in a mixed crate, where
[a decision of 2026-12-23](../decisions/foreign-blocks-name-their-language.md) keeps
it for Proverb modules, and a program with a mixed crate could unwind, where
`overview.aborts` says that nothing does.

A spike, [PR 1159](https://github.com/nikhilgarg28/proverb/pull/1159), builds such
crates. [What it covers](#what-has-been-run) is less than these rules.

## Motivation

A project in Rust can take up Proverb today only by moving a whole library behind C
functions ([RFC 0115](0115-foreign-boundary.md)). Its types then stop being Rust
types at the boundary, and references, generics and traits don't cross it. A crate
is also a large first step. A module is a small one: it has an interface already,
and most have tests.

The compiler itself is the first user. Three of its modules have been swapped in the
spike, and each crate's tests pass.

## Design

### What it looks like

```rust
// src/lib.rs
mod gap;        // src/gap.prvb
mod size;       // src/size.rs

pub fn free(total: u32, name: &str) -> u32 {
    gap::gap(total, size::size(name))
}
```

```proverb-loose
// src/gap.prvb
fn less(a: u32, b: u32) -> u32 needs(@(b <= a)) { a - b }

pub fn gap(a: u32, b: u32) -> u32 {
    if b <= a { less(a, b) } else { 0 }
}
```

### How it is built

Cargo runs `proverb-rustc` in place of rustc, which one line in
`.cargo/config.toml` asks for. A crate without `.prvb` files goes straight to rustc.
For the others, Proverb

1. prints an outline of each Proverb module: its types and signatures, in Rust;
2. asks rustc, which it has as a library, about the crate with the outlines in place;
3. checks the Proverb modules against the answers;
4. prints them as Rust, and lets rustc compile the crate.

The printed code has no `unsafe` block. So rustc checks its types, borrows and use of
threads again, and a mistake in the printer can cause a wrong answer but no
undefined behavior.

**Open: generated files.** I propose that `flow.rs` is written beside `flow.prvb` and
is not committed. Rust's tools then find it where they expect it. Committing it would
let people without Proverb build the crate, at the cost of a file that can be out of
date.

### Package files (open)

A mixed crate would have no `Proverb.toml` (`mixed.package`). Cargo already decides
its dependencies, features and versions, and a second file could disagree. The spike
needs none.

| Where `Proverb.toml` differs from cargo | In a mixed crate | In a package that is all Proverb |
|---|---|---|
| Tables for one crate: `lib.dependencies`, `bin.dependencies`, `test.dependencies` | None | Removed |
| Exact `[cfg]` settings for a package | Cargo's features | Kept |
| Building runs no code of a package | Can't hold, since cargo runs `build.rs` | Kept |
| Names from Git, with no registry | Cargo's names, and crates.io | Kept |
| Public and private dependencies | Not checked | Kept |
| No profiles, only `--release` | Cargo's profiles | Kept |

Profiles do no harm: Proverb accepts `a + b` only with a proof that it doesn't
overflow, so a profile's overflow checks change nothing.

Removing the tables for one crate is its own question. No package in this repository
uses them. If the owner agrees, a second pull request changes
`pkg.crate.dependencies` and the rules that refer to it, removes
`pkg.crate.dependency-keys`, and changes their examples. This one leaves chapter 17
alone.

Cargo allows one program in place of rustc, so a build can't also use `sccache` that
way.

### Names (open)

`use crate::size::size;` would name a function in `size.rs` or in `size.prvb`
(`mixed.names`). The crate is one set of names, and a module can then change its
language without a change in the modules that use it. `import` stays the way to
name C.

`std` is harder, because both languages have one, and the two differ: `push` of
Proverb's `Vec` takes an allocator and can fail. I propose that `std` keeps its
meaning in Proverb, and that Rust's is `rust_std` (`mixed.std`). Text that is moved
from a Rust module then needs its `use` lines changed.

### Types and references

Types are shared, not converted (`mixed.types`). References inside types use what
Proverb has today:

| Rust | Proverb |
|---|---|
| `fn len(x: &Text) -> usize` | the same |
| `Option<&'a T>` | `Option<Ref<a, T>>` |
| `struct Parser<'a>` | `Parser<a>`, with `a: Lifetime` |
| `fn next(&mut self) -> Option<&'a [u8]>` | the same with `Option<Ref<a, [u8]>>`, and `needs(&Alive<a>)` |

If the owner adopts Rust's spelling of references, the left column is written in both
languages, and `mixed.references` becomes simpler. That is **open**.

A type with a lifetime and a destructor is refused (`mixed.references.drop`). Its
destructor may read what it borrowed, and Proverb drops a value without asking for
`Alive`.

`dyn`, associated types, `'static`, one lifetime that outlives another, and macros
have no form yet. An item that has one can't be used (`mixed.unsupported`), and the
rest of the crate can.

### What Proverb believes about Rust

Only the types (`mixed.claims`). If Proverb needs to know more about a result, it
tests it:

```proverb-loose
let half = size(n);             // Rust; nothing is known about `half`
if half <= n { half } else { n }
```

**Open: stopping the program.** A Rust function can panic or run out of memory, and
its signature says neither. I propose that each call needs `&Abort` (`mixed.abort`).
Proverb code then never claims more than is true. The cost is that nearly every
function that uses Rust has `needs(&Abort)`, also when it calls only `Vec::len`.

### What Rust can do with Proverb (open)

A Rust caller can't give a proof. Without a rule, it can break what Proverb proved:
in the spike, which has none, Rust code calls `less(1, 3)`, and sets a field to a
value that a proof beside it excludes. So:

- **Functions.** Rust can't call `less` (`mixed.needs`). The author can allow it in
  two ways: `#[rust(check)]` tests the proposition on entry, for Rust callers only
  (`mixed.needs.check`), and `#[rust(unsafe)]` makes it an `unsafe fn`
  (`mixed.needs.unsafe`).
- **Fields.** A struct with a proof in it keeps all its fields from Rust
  (`mixed.invariant`).
- **Logical parameters.** `NodeId<g>` is one Rust type for every `g`, so
  `std::mem::swap` could exchange the nodes of two graphs. Rust can't name such a
  type (`mixed.invariant.index`).
- **Values that must be given back.** Rust drops any value freely, and can write
  `None` over one that it holds by `&mut`. So it gets neither the value nor a
  `&mut` to it (`mixed.linear`).
- **Traits.** Rust can't implement a Proverb trait, whose laws it couldn't prove
  (`mixed.traits`). A trait without laws could be allowed later.

### Panics (open)

A Rust panic unwinds, and drops what each function on the way holds. In the spike a
key that had to be given back was lost in this way, and the program went on.

I propose that a panic ends the program where it would leave a function that holds
such a value, and unwinds otherwise (`mixed.panic`). The printer adds a guard to
those functions only. This keeps programs alive that catch panics, such as the
compiler's daemon, unless a value would be lost.

Nothing else is lost when a panic passes through Proverb code:

- Fields that a proof ties together are already changed only together.
- `values.open.sound` relies on there being no unwinding, for a place whose value has
  been moved out. rustc refuses to compile a move out of a `&mut`, so no such place is
  left behind. Proverb code that does this can't be used in a mixed crate.

## Rules

| Rule | Examples |
|---|---|
| `mixed.module` | `litmus-packages/mixed-crates/module-twice.reject.json`, `litmus-packages/mixed-crates/module.accept.json` |
| `mixed.package` | `litmus-packages/mixed-crates/module.accept.json`, `litmus-packages/mixed-crates/two-manifests.reject.json` |
| `mixed.names` | `litmus-packages/mixed-crates/module.accept.json`, `litmus-packages/mixed-crates/private-rust-item.reject.json` |
| `mixed.std` | `litmus-packages/mixed-crates/proverb-std-vec.reject.json`, `litmus-packages/mixed-crates/rust-std.accept.json` |
| `mixed.types` | `litmus-packages/mixed-crates/types-differ.reject.json`, `litmus-packages/mixed-crates/types.accept.json` |
| `mixed.unsupported` | `litmus-packages/mixed-crates/unsafe-function.reject.json`, `litmus-packages/mixed-crates/unsupported-unused.accept.json` |
| `mixed.references` | `litmus-packages/mixed-crates/reference-kept.reject.json`, `litmus-packages/mixed-crates/references.accept.json` |
| `mixed.references.drop` | `litmus-packages/mixed-crates/borrower-with-drop.reject.json`, `litmus-packages/mixed-crates/borrower-without-drop.accept.json` |
| `mixed.bounds` | `litmus-packages/mixed-crates/bounds-missing.reject.json`, `litmus-packages/mixed-crates/bounds.accept.json` |
| `mixed.impl` | `litmus-packages/mixed-crates/impl-asks-for-a-proof.reject.json`, `litmus-packages/mixed-crates/impl-rust-trait.accept.json` |
| `mixed.traits` | `litmus-packages/mixed-crates/proverb-trait-from-rust.reject.json`, `litmus-packages/mixed-crates/proverb-trait-inside.accept.json` |
| `mixed.derive` | `litmus-packages/mixed-crates/derive-missing.reject.json`, `litmus-packages/mixed-crates/derive.accept.json` |
| `mixed.claims` | `litmus-packages/mixed-crates/claim-tested.accept.json`, `litmus-packages/mixed-crates/claim.reject.json` |
| `mixed.abort` | `litmus-packages/mixed-crates/abort-not-declared.reject.json`, `litmus-packages/mixed-crates/module.accept.json` |
| `mixed.needs` | `litmus-packages/mixed-crates/needs-from-rust.reject.json`, `litmus-packages/mixed-crates/needs-inside.accept.json` |
| `mixed.needs.check` | `litmus-packages/mixed-crates/needs-check-undecidable.reject.json`, `litmus-packages/mixed-crates/needs-checked.accept.json` |
| `mixed.needs.unsafe` | `litmus-packages/mixed-crates/needs-unsafe-without-block.reject.json`, `litmus-packages/mixed-crates/needs-unsafe.accept.json` |
| `mixed.invariant` | `litmus-packages/mixed-crates/invariant-from-rust.reject.json`, `litmus-packages/mixed-crates/invariant.accept.json` |
| `mixed.invariant.index` | `litmus-packages/mixed-crates/indexed-from-rust.reject.json`, `litmus-packages/mixed-crates/indexed-inside.accept.json` |
| `mixed.linear` | `litmus-packages/mixed-crates/linear-held.accept.json`, `litmus-packages/mixed-crates/linear-overwritten.reject.json`, `litmus-packages/mixed-crates/linear-to-rust.reject.json` |
| `mixed.panic` | `litmus-packages/mixed-crates/linear-held.accept.json` |

`mixed.panic` has only an accepted example, because it says what a running program
does. A test in the spike shows it, and fails without the guard.

## What has been run

The 38 examples were tried on the spike on 2026-12-31. Its spelling differs in two
places, which were changed for the trial: it wants the crate's name where these rules
have `crate::`, and a comment in place of `#[rust(derive(..))]`.

- **18 behave as proposed**, for the reason given: calls and types in both directions,
  references, bounds, claims, privacy, and values that must be given back.
- **6 are accepted and should be refused.** The spike has no rule yet for `&Abort`,
  proofs that a Rust caller owes, fields beside a proof, `&mut` to a value that must be
  given back, a second file for a module, or a second manifest.
- **7 are refused and should be accepted.** The spike hides the fields of Rust structs,
  declares only those methods of a Rust trait that Proverb code calls, forgets derived
  traits, and can't print logical parameters or traits. It doesn't know the
  attributes `#[rust(check)]` and `#[rust(unsafe)]`.
- **7 are refused for another reason** than the one proposed, mostly because of those
  same gaps.

The spike has besides: two modules of `proverb-fmt` and one of `proverb-unify` in
Proverb, with all tests of those crates passing.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Rust types appear in Proverb with their visible fields. A Proverb interface is printed as a Rust one, without its proofs |
| Contracts, logic and proofs | Rust gives no facts. Proofs stay inside Proverb code |
| Ownership and permissions | Rust can be given `Discard` values only. Of permissions, it can give `Abort`, and `Alive` for lifetimes that rustc checks |
| Erasure and runtime behavior | What is erased isn't printed. A guard is added where `mixed.panic` asks for it, and tests where `#[rust(check)]` does |
| Modules, compilation and caching | rustc does the final compilation. Proverb's own backends aren't used. Whether a check can be skipped after an edit to Rust that changes no signature is left to the build |
| C interoperability | `import c` isn't available in a mixed crate at first; Rust's own C interface is |
| Diagnostics | Errors of Proverb are at the `.prvb` line. An error of rustc in printed code should be shown there too, which the spike doesn't do |
| Trust model and Lean model | Trusted: the printer, the program that reads signatures out of rustc, rustc, and all Rust code for its types and its own `unsafe`. The trust report lists the Rust items used. The Lean model doesn't change |

## Alternatives

- **The boundary of RFC 0115 for Rust**, as in draft RFC 0016
  ([PR 105](https://github.com/nikhilgarg28/proverb/pull/105)). It fits a Proverb
  program that uses a Rust crate. Types are converted at the boundary, and cargo
  isn't in charge. The two can exist together.
- **A crate as the smallest unit.** It needs no answer to modules that use each
  other. But the first step into Proverb becomes much larger, and the signatures still
  have to be translated.
- **rustdoc's JSON in place of rustc as a library.** The spike began that way. rustdoc
  is easier to install, but `std` had to be described by hand, it can't say whether a
  type implements a trait, and it took about 2 s on our largest crates against 0.4 s.
- **A build script.** Cargo runs it before the crate's dependencies are built, and
  Proverb needs their signatures.
- **`Cargo.toml` for every package.** It would give all of Proverb crates.io, and make
  most of our package code unnecessary. It would cost the rule that building runs no
  package's code, and our own package names. It can be decided after mixed crates have
  been used.
- **Trusted claims about Rust functions**, as `import c` has. They would save tests such
  as `half <= n`. They can be added later without changing these rules.
- **Doing nothing.** Rust projects then have no small first step.

## Prior art

Kotlin and Java can share a module: the Kotlin compiler
[runs first](https://kotlinlang.org/docs/maven-configure-project.html) and reads the
declarations in the Java sources, and the Java compiler then uses its result. This RFC
does the same, with outlines in place of compiled classes.
[Verus](https://verus-lang.github.io/verus/guide/) and
[Creusot](https://github.com/creusot-rs/creusot) prove Rust code inside Rust crates.
There, the program is Rust with annotations. Here it is Proverb, and rustc checks what
was printed.

## Unresolved questions

All are for the owner, in [the issue](../../issues/mixed-crates.md). They block the
build, not this review: package files, the tables for one crate, `use`, the name
`std`, `&Abort` for each call, proofs that Rust can't give, panics, and generated files.

Two things in Proverb limit what can be moved, and need no decision here:

- The compiler has no enums with a lifetime parameter, though `types.param.logical`
  allows them.
- rustc's libraries are unstable, and are tied to one release. Each upgrade of Rust
  needs work on the part that uses them.

If this is accepted, the build goes in this order: the wrapper and the rules for what
Rust can do, since those are needed for soundness; then fields, derives and trait
implementations; then errors at `.prvb` lines. The examples of this RFC run against it
as a test suite, and the three swapped modules stay as tests of real code.
