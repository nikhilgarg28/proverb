# RFC 0249: Rust's `std` without a crate

- **Status:** proposed
- **Issue:** issues/rust-std-without-a-crate.md
- **Supersedes:** none

## Summary

A package can use Rust's own library without listing a Rust crate. It turns the library on in `Proverb.toml`, and the library's name
becomes `rust::std`. Nothing of this is built. It changes three rules of RFC 0228, and a name in one of RFC 0234.

## Motivation

Rust's `std` has files, sockets, processes, clocks and more that Proverb's own `std` doesn't have yet. Today `rust` is a module only in a
package that lists a Rust crate, so a program that wants only `std` has to list a crate that it doesn't need.

Rust's library must not come in unnoticed, either. A build with it downloads Rust once (about 440 MB) and links the library.
So the manifest decides, and a `use` alone doesn't turn it on.

## Design

```toml
[dependencies.rust]
std = true
```

```proverb-loose
use rust::std::collections::HashMap;
```

**Off by default.** A new package has no Rust in it. A `use` of `rust::std` is then an error that says what to add:

```text
error: Rust's `std` isn't turned on here
help: add `std = true` to `[dependencies.rust]` in Proverb.toml
```

The table that the message names is one that covers the use: for a `use` in a test it is `[dev-dependencies.rust]`.

**A listed crate turns it on.** The bridge links `std` for it anyway, and its functions often take or return types of `std`. This is as today.

**Each package says it for itself**, as it does for crates. A package that gets a `rust::std` value from a dependency can use the value.
To name its type through `rust::std` it needs the line. A name that the dependency re-exports works without it,
as for any other dependency. And since the line counts as a listed crate, whoever depends on such a package approves it with `trusted`.

**No version.** Each release of Proverb fixes the version of Rust, and `std` belongs to it. So `std = "1"` is an error. The line adds nothing to `Proverb.lock`, and isn't inherited from a workspace.

**Some targets have no `std`**, such as `thumbv7em-none-eabi`. There `std = true` is an error, and a listed crate doesn't turn `std` on.

**The line works in every table that may list crates.** In `[dev-dependencies.rust]` it holds for tests, and in the table of a target for that target.

**The name.** `rust_std` was chosen so as not to clash with `std`. Inside `rust::` there is no clash: a small package that exports a module
`std` built and ran beside Proverb's own. `use rust::std;` gives a file another `std`, as any import of that name does, and `use rust::std as rstd;` avoids that.
A crate can't have the key `std` any more. A crate with that package name can still be listed under another key with `package`.

## Rules

| Rule | Examples |
|---|---|
| `rust.std` | `litmus-packages/rust-std/no-crate.accept.json`, `litmus-packages/rust-std/beside-a-crate.accept.json`, `litmus-packages/rust-std/not-turned-on.reject.json`, `litmus-packages/rust-std/only-in-tests.reject.json`, `litmus-packages/rust-std/dependency-has-it.reject.json`, `litmus-packages/rust-std/dependency-not-approved.reject.json`, `litmus-packages/rust-std/with-a-version.reject.json`, `litmus-packages/rust-std/re-exported.accept.json` |
| `rust.names` | `litmus-packages/rust-std/former-name.reject.json`, `litmus-packages/rust-std/beside-a-crate.accept.json` |
| `rust.package` | `litmus-packages/rust-std/dependency-not-approved.reject.json`, `litmus-packages/rust-std/no-crate.accept.json` |
| `rust.toolchain` | `litmus-packages/rust-std/with-a-version.reject.json`, `litmus-packages/rust-std/no-crate.accept.json` |

The error for a target without `std` has no example, because a package case can't name a target. A test of the build will cover it.

Five accepted examples write `rust_std`. The PR that records the acceptance changes that word in them, and nothing else:
`litmus-packages/rust-crates/std-type.accept.json`, `litmus-packages/rust-crates/text-kept-as-owned.accept.json`,
`litmus-packages/generic-rust/map-of-numbers.accept.json`, `litmus-packages/generic-rust/two-strings.reject.json` and
`litmus-packages/generic-rust/argument-not-known.reject.json`. No release has the old name.

## Reworded rules

| Rule |
|---|
| `rust.generic.bytes` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `rust::rust_std` becomes `rust::std` |
| Contracts, logic and proofs | None |
| Ownership and permissions | None: a function of Rust's `std` needs what RFC 0228 says |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | Whether the module `rust` exists depends on one more line of the manifest |
| C interoperability | None |
| Diagnostics | One new error, for `rust::std` where it is off |
| Trust model and Lean model | None new: `assumed.rust-crates` covers Rust's `std`. The approval of a dependency covers it too |

What the C backend and generated Rust link is for RFC 0248, which isn't written yet.

## Alternatives

- **The `use` alone turns it on.** Less to write, but the download and the library then come from a line in any source file. Nikhil decided against it.
- **A switch that only refuses Rust's `std`.** A dependency would bring it in unless the program says no.
- **`[package] rust-std = true`.** It reads as well, but the line couldn't be given for tests or one target alone.
- **Keep the name `rust_std`.** Nothing changes, and a program writes `rust::rust_std::fs::File`.

## Prior art

In Cargo, `std` is there unless a crate writes `#![no_std]`. Proverb starts from the other side, since most programs need no Rust.

## Unresolved questions

Whether to accept, in [the issue](../../issues/rust-std-without-a-crate.md). Two points are recommendations that Nikhil hasn't decided: how the line is written, and the name `rust::std`.

After acceptance one build PR adds the manifest entry, the errors and the new name. The bridge's tests then build a program
with `std` alone, and check that one without the line doesn't ask for Rust.
