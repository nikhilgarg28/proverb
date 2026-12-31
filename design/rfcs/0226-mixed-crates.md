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

It would make exceptions in mixed crates to four accepted rules or decisions:

- `use` could name Rust items, where
  [a decision of 2026-12-23](../decisions/foreign-blocks-name-their-language.md) keeps
  it for Proverb modules.
- A program could unwind, where `overview.aborts` says that nothing does.
- An implementation of a Rust trait's method could need less than the trait says,
  where `gen.trait.contract` wants the two to be equal.
- Cargo would run the tests of a crate in one process, where `test.isolation` gives
  each a process of its own.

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

**Keeping Rust code out.** Rust code in the crate, or in one that depends on it, must
not use what `mixed.needs`, `mixed.hidden` and `mixed.traits` keep from it. Rust's own
privacy can't say this, since the Proverb modules of the crate need these items and
have no module in common that the Rust ones are outside of. So

- each such item and field is printed as `pub(crate)` at most, which stops other crates;
- its printed name starts with `prvb_`, as do the names of a trait's methods, and Proverb refuses a crate in which Rust
  code, after macros are expanded, contains such a name;
- a struct with hidden fields has one more field, which has no bytes and isn't `Copy`
  unless the struct is, so that `Small { ..*x }` can't copy it without naming a field;
- an enum with hidden variants is printed inside a struct, since Rust's variants are
  as public as their enum;
- a function with `#[rust(unsafe)]` or `#[rust(check)]` is printed twice: once
  for Proverb code, under such a name, and once for Rust code.

None of this has been built.

**Open: generated files.** I propose that `flow.rs` is written beside `flow.prvb` and
is not committed. Rust's tools then find it where they expect it. The cost falls on
libraries: cargo ignores the `.cargo/config.toml` of a dependency, so everyone who uses
a mixed library would have to install Proverb and configure it. A library could avoid
that by shipping the printed files in the package that it publishes, also when they
aren't committed.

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

Cargo has two settings for a program that runs in place of rustc, one for every crate
and one for those of the workspace, and runs one inside the other. The spike uses the
first, so `sccache` would have to take the second. That hasn't been tried.

A mixed crate that depends on another one sees its Rust interface (`mixed.dependency`).
Contracts are lost between the two, and a function that asks for a proof can't be
called. Shipping Proverb interfaces between crates can come later.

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

Proverb drops a value without asking for `Alive`, so a type whose destructor may read
what it borrowed is refused (`mixed.references.drop`). rustc knows which do: `Vec<&T>`
doesn't, a `struct Noisy<T: Debug>(T)` that prints itself when dropped does. The spike
notices this only for types that have a lifetime parameter themselves. rustc refuses
the printed code in the other cases, with an error in the wrong file.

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
A Proverb function that doesn't say `&Abort` then calls nothing that can stop the program.
One case is left out: a Rust destructor can panic too, and asking for `&Abort` wherever
a value is dropped would be too much. The cost is that nearly every
function that uses Rust has `needs(&Abort)`, also when it calls only `Vec::len`.

### What Rust can do with Proverb (open)

A Rust caller can't give a proof. Without a rule, it can break what Proverb proved:
in the spike, which has none, Rust code calls `less(1, 3)`, and sets a field to a
value that a proof beside it excludes.

Generic Rust code can do harm without naming anything. It can return a value that it
was given earlier, which for `NodeId<g>` and `NodeId<h>` mixes two graphs, since both are
one type in Rust. It can write `None` over a value that must be given back. With
`T::default()` it could even make a proof, which prints as `()`.

So one rule says which types may meet Rust code at all, `mixed.cross`. Ordinary
data crosses, and so does a struct that keeps a proof about itself. These don't: a bare
proof or permission, a tuple with one in it, a type with a logical parameter, a
value that must be given back, and whatever has one of these as a type argument. The others build on it:

- **Functions.** Rust can call a function if its types cross and it asks for no proof
  (`mixed.needs`). The author can allow more in two ways: `#[rust(check)]` tests the
  propositions on entry, for Rust callers only (`mixed.needs.check`), and
  `#[rust(unsafe)]` makes it an `unsafe fn` (`mixed.needs.unsafe`).
- **Fields.** A struct that crosses and has a proof in it keeps all its fields from Rust
  (`mixed.hidden`), and can't derive `Default` or `Clone` (`mixed.derive`).
- **Traits.** Rust can't implement a Proverb trait, whose laws it couldn't prove
  (`mixed.traits`). A trait without laws could be allowed later.

What this costs: `Vec<NodeId<g>>` with Rust's `Vec` is refused, and Proverb's `Vec` can't
be used in a mixed crate yet. A Proverb function that is generic and passes its `T` to
Rust has to say so with a Rust bound (`mixed.bounds`). So does one that Rust is to call:
Rust can't use `pub fn id<T>(x: T) -> T`, nor the fields of a `Pair<T>`, until `T` has such
a bound.

### Panics (open)

A Rust panic unwinds, and drops what each function on the way holds. In the spike a
key that had to be given back was lost in this way, and the program went on.

I propose that a panic ends the program where it would leave a function that holds
such a value, and unwinds otherwise (`mixed.panic`). The printer adds a guard to
those functions only. This keeps programs alive that catch panics, such as the
compiler's daemon, unless something would be lost.

The same guard is needed in three more places:

- **Open places.** `r.len = 200; log(); r.len = 3; r.inv = _;` is allowed, since the
  proof is only due when `r` is used as a whole. If `log` panics and a Rust caller
  catches it, that caller has an `r` whose proof is false. The same goes for a closure
  that captures `r`. `values.open.sound` counts on
  there being no unwinding.
- **`using` blocks** with something to do at their end, which `ops.using` promises
  on every way out.
- **`drop` of a type with a field that must be given back**, before it has been.

## Rules

| Rule | Examples |
|---|---|
| `mixed.module` | `litmus-packages/mixed-crates/module-twice.reject.json`, `litmus-packages/mixed-crates/module.accept.json` |
| `mixed.package` | `litmus-packages/mixed-crates/module.accept.json`, `litmus-packages/mixed-crates/two-manifests.reject.json` |
| `mixed.dependency` | `litmus-packages/mixed-crates/other-crate-needs.reject.json`, `litmus-packages/mixed-crates/other-crate.accept.json` |
| `mixed.names` | `litmus-packages/mixed-crates/module.accept.json`, `litmus-packages/mixed-crates/private-rust-item.reject.json` |
| `mixed.std` | `litmus-packages/mixed-crates/proverb-std-vec.reject.json`, `litmus-packages/mixed-crates/rust-std.accept.json` |
| `mixed.types` | `litmus-packages/mixed-crates/types-differ.reject.json`, `litmus-packages/mixed-crates/types.accept.json` |
| `mixed.cross` | `litmus-packages/mixed-crates/indexed-inside.accept.json`, `litmus-packages/mixed-crates/indexed-to-rust.reject.json`, `litmus-packages/mixed-crates/linear-held.accept.json`, `litmus-packages/mixed-crates/linear-inside-to-rust.reject.json`, `litmus-packages/mixed-crates/plain-to-rust.accept.json`, `litmus-packages/mixed-crates/proof-in-a-tuple-to-rust.reject.json`, `litmus-packages/mixed-crates/wrapped-index-to-rust.reject.json` |
| `mixed.unsupported` | `litmus-packages/mixed-crates/unsafe-function.reject.json`, `litmus-packages/mixed-crates/unsupported-unused.accept.json` |
| `mixed.references` | `litmus-packages/mixed-crates/reference-kept.reject.json`, `litmus-packages/mixed-crates/reference-tied.accept.json`, `litmus-packages/mixed-crates/references.accept.json` |
| `mixed.references.drop` | `litmus-packages/mixed-crates/borrower-with-drop.reject.json`, `litmus-packages/mixed-crates/borrower-without-drop.accept.json`, `litmus-packages/mixed-crates/generic-drop-of-a-reference.reject.json` |
| `mixed.bounds` | `litmus-packages/mixed-crates/bounds-missing.reject.json`, `litmus-packages/mixed-crates/bounds.accept.json` |
| `mixed.impl` | `litmus-packages/mixed-crates/impl-for-a-type-that-stays.reject.json`, `litmus-packages/mixed-crates/impl-rust-trait.accept.json` |
| `mixed.traits` | `litmus-packages/mixed-crates/proverb-trait-from-rust.reject.json`, `litmus-packages/mixed-crates/proverb-trait-inside.accept.json`, `litmus-packages/mixed-crates/trait-method-from-rust.reject.json` |
| `mixed.derive` | `litmus-packages/mixed-crates/derive-default-with-a-proof.reject.json`, `litmus-packages/mixed-crates/derive-missing.reject.json`, `litmus-packages/mixed-crates/derive.accept.json` |
| `mixed.claims` | `litmus-packages/mixed-crates/claim-tested.accept.json`, `litmus-packages/mixed-crates/claim.reject.json` |
| `mixed.abort` | `litmus-packages/mixed-crates/abort-not-declared.reject.json`, `litmus-packages/mixed-crates/module.accept.json` |
| `mixed.needs` | `litmus-packages/mixed-crates/gives-from-rust.accept.json`, `litmus-packages/mixed-crates/linear-overwritten.reject.json`, `litmus-packages/mixed-crates/needs-from-rust.reject.json`, `litmus-packages/mixed-crates/needs-inside.accept.json` |
| `mixed.needs.check` | `litmus-packages/mixed-crates/needs-check-undecidable.reject.json`, `litmus-packages/mixed-crates/needs-checked.accept.json` |
| `mixed.needs.unsafe` | `litmus-packages/mixed-crates/needs-unsafe-without-block.reject.json`, `litmus-packages/mixed-crates/needs-unsafe.accept.json` |
| `mixed.hidden` | `litmus-packages/mixed-crates/indexed-from-rust.reject.json`, `litmus-packages/mixed-crates/invariant-from-rust.reject.json`, `litmus-packages/mixed-crates/invariant.accept.json` |
| `mixed.panic` | `litmus-packages/mixed-crates/linear-held.accept.json` |
| `mixed.test` | `litmus-packages/mixed-crates/test.accept.json` |

`mixed.panic` has only an accepted example, because it says what a running program
does. A test in the spike shows it for a value that must be given back, and fails
without the guard. The spike has no guard for the other three cases. `mixed.test` is
about running too.

## What has been run

The 50 examples were tried on the spike on 2026-12-31. Its spelling differs in two
places, which were changed for the trial: it wants the crate's name where these rules
have `crate::`, and a comment in place of `#[rust(derive(..))]`.

- **23 behave as proposed**, for the reason given: calls and types in both directions,
  references, bounds, claims, privacy, tests, and holding a value that must be given
  back.
- **8 are accepted and should be refused.** The spike has no rule yet for `&Abort`,
  proofs that a Rust caller or another crate's Proverb code owes, fields beside a proof,
  `&mut` to a value that must be given back, such a value inside another type, a second file for a module, or a second
  manifest.
- **7 are refused and should be accepted.** The spike hides the fields of Rust structs,
  declares only those methods of a Rust trait that Proverb code calls, forgets derived
  traits, and can't print logical parameters or traits. It doesn't know the
  attributes `#[rust(check)]` and `#[rust(unsafe)]`.
- **12 are refused for another reason** than the one proposed, mostly because of those
  same gaps.

The spike has besides: two modules of `proverb-fmt` and one of `proverb-unify` in
Proverb, with all tests of those crates passing.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Rust types appear in Proverb with their visible fields. A Proverb interface is printed as a Rust one, without its proofs |
| Contracts, logic and proofs | Rust gives no facts. Proofs stay inside Proverb code |
| Ownership and permissions | Rust is given only values of types that cross, which are all `Discard`. Of permissions, it can give `Abort`, and `Alive` for lifetimes that rustc checks |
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
