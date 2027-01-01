# RFC 0248: Print a checked package as readable Rust

- **Status:** proposed
- **Issue:** issues/readable-rust-output.md
- **Supersedes:** none

## Summary

**Safe Rust outside the generated crates cannot break what Proverb proved about them. Only a caller using `unsafe` can bypass that boundary.**

`bytes/src/lib.prvb`

```proverb
/// Read the byte at a proved index.
pub fn at(bytes: &[u8], i: usize) -> u8 needs(@(i < bytes.len())) {
    bytes[i]
}

pub extern "C" fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // The bound holds here.
    Some(at(&bytes, i))
}
```

`out/bytes/src/lib.rs`

```rust
/// Read the byte at a proved index.
/// Needs `i < bytes.len()`.
pub(crate) fn at(bytes: &[u8], i: usize) -> u8 {
    bytes[i]
}

pub fn byte(bytes: &[u8], i: usize) -> Option<u8> {
    if i >= bytes.len() {
        return None;
    }
    // The bound holds here.
    Some(at(bytes, i))
}
```

## Motivation

A Rust caller can pass `byte(b"", usize::MAX)` and get `None`. It cannot
call `at`. A reader can see the check that made the index safe.

## Design

### What the command writes

```sh
proverb build bytes --emit rust -o out
cd out
cargo test --workspace --locked
```

```text
out/
  Cargo.toml
  Cargo.lock
  report.json
  files.json
  bytes/
    Cargo.toml
    src/lib.rs
    src/c_api.rs
    include/api.h
```

The workspace manifest selects packages and sets both build profiles.

```toml
[workspace]
members = ["bytes"]
resolver = "3"

[profile.dev]
panic = "abort"

[profile.release]
panic = "abort"
```

`bytes/Cargo.toml` names the library, edition 2024, minimum Rust version,
dependencies and opt-in features. The report lists names, omissions,
requirements and the reasons for each export.

An edit to one body changes only that item's text when its dependencies
and interface are stable. Adding an unrelated function leaves the rest
alone. Run the same command to update the tree. Unchanged files keep
their timestamps. If someone edited a generated file, the command names
it and stops before changing anything.

### What a Rust caller can use

Write `extern "C"` or `extern "Rust"`. Case does not matter.
`proverb fmt` writes those spellings. A missing language gets a fix
inserting `"C"`. Use the same marker on C function pointers and
C-layout declarations. For example, `extern "c" type Count = u32;`
requests C layout. Rust needs no layout marker for a public type. Only `pub extern` declares a supported Rust entry. An invalid external declaration is an error at its source.
The two interfaces differ in both directions. Rust allows methods and
generics. C can ask for promises that a safe Rust call cannot make.

`pub extern "Rust" fn len(&self) -> usize` asks for a Rust method.
This form also admits generics and closures. It creates no C symbol.
A caller cannot forge a value by writing private fields or supply
an implementation whose laws Proverb had to prove.

A `pub extern "C" fn` also gives Rust a safe `pub fn` whenever possible.
One marker suffices. Rust lends `&Rust`, the shared bundle of roots
in `rust.rights`. That covers `&Heap` and `&Abort`. Keep the following
entries C-only and report the reason.

| What Rust cannot supply | Example from the signature |
|---|---|
| A root that the call may keep | `needs(Heap)` |
| The current thread or permission to wait | `needs(&Current<t>)` or `needs(&mut Suspend)` |
| A logical thread identity even without `Current` | `editor_lines<t: ThreadId>(e: &Editor<t>)` |
| A C caller's extra promises that Rust types cannot enforce | A retained `extern "C" fn()` with restricted effects, a loan with no expressible lifetime, or `Foreign<Db>` of unknown origin |
| An additional thread or process promise | A thread-bound handle without a thread check, or a callback into a library that may unload |
| Any `!Discard` value passed to the caller | A returned ticket, even inside a box |
| An exclusive permission for a result's destructor | `Box<u8, Malloc>` drops with `&mut Malloc` |

The host still provides RFC 0115's normal process and thread conditions,
such as keeping a library loaded while its code runs. A Rust caller
owes no extra proof or unchecked argument promise.

Safe Rust can forget anything. Never hand it a `!Discard` value, even
inside another type, via `&mut` or to a callback. Reject that Rust
declaration. Keep a valid C entry C-only and explain why. A proof or
sealed input right makes a named external declaration invalid.

Under [RFC 0049](0049-drop-contracts.md), a struct holding a vector can
derive `Drop`. The allocator in scope lets it drop there. It still fails
a `Discard` bound. For a by-value result, an author can write a destructor
with empty needs that discharges all field obligations. Check the whole
result again under `rust.generic.types`. Wrapping it in a Proverb `Box`
adds an exclusive allocator requirement.

### Calls between crates

`pub(crate)` keeps its meaning. An ordinary `pub fn` used only in
its crate becomes `pub(crate)`. If an integration test calls `at` above,
the library instead gives it a hidden unsafe entry.

```rust
#[doc(hidden)]
/// # Safety
/// The caller must establish `i < bytes.len()`.
pub unsafe fn at(bytes: &[u8], i: usize) -> u8 { bytes[i] }
```

```rust
// SAFETY: b"ab" has length 2 and 1 < 2.
let last = unsafe { bytes::at(b"ab", 1) };
```

Every call to that entry records the fact proved there, including calls
in the library. For erased rights, ghost arguments or restricted
constructors, require a precise unsafe contract and checked calls or
refuse the crossing.

The coordinator proposes `#[doc(hidden)] pub fn` for plain calls that pass
the full safe interface check. Anyone can still call them. Types needed
only by hidden signatures get hidden paths and private fields.

### What the guarantee covers

| Way in from safe Rust | What prevents it | Example |
|---|---|---|
| Build, update or match an invalid value | Keep fields and constructors private. Wrap exposed variants | `Entry { len: 99, ..old }` |
| Copy, clone, forget or leak | Exclude `!Discard` and operations that duplicate a unique right | `mem::forget(ticket)` |
| Exchange valid values tied to different objects | Withhold replaceable views, even of opaque types | `swap(a.key_mut(), b.key_mut())`, `replace`, `take`, `Pin::set` |
| Change an exact type or abandon a computation | Block incompatible coercions and maintain invariants at suspension | A saved type ID or a forgotten pending future |
| Combine individually safe calls | Check all reachable results and later uses, even through hidden types | `open(); close(); close();` |
| Cross threads | Restrict inferred `Send` and `Sync` on values, views and captured fields | A closure captures just a thread-bound handle's number |
| Supply an impl or callback | Seal and check every impl, including blanket impls. Exclude re-entry into partial state | A lying iterator or a closure calling `read()` during `update` |
| Catch a panic in tests or with `--all-features` | Stop unwinding at the call. Protect state before hooks or destructors can observe it | `catch_unwind` around `replace` |
| Change a dependency's assumptions | Bind each call to the checked configuration or refuse | A feature reduces the proved bound from eight to four |

The guarantee covers the proved properties of intact generated crates
under [the trust model](../TRUST.md), including their checked providers
and RFC 0115's host promises. It adds no guarantee of a clean exit,
termination or freedom from leaks where the source promises none.
A user can violate an unsafe contract. Generated unsafe code must still
be sound for every safe caller.

### Dependencies

Follow [`pkg.target` and `pkg.crate.own-library`](../../spec/17-packages.md#manifests-and-crate-selection),
[`mod.vis`](../../spec/16-modules.md) and [`org.targets` and `test.integration`](../../spec/19-configuration-and-tests.md).
One Proverb package becomes one Cargo package. Each library, binary and
integration test is a separate crate. Keep selected examples as separate
Cargo targets too. Binaries and integration tests import their package's
normal library by name. They cannot see its `pub(crate)` items.

Each dependency has its own library crate. For example, give both
`parser` and `reader` the same `tokens = { path = "../tokens", version = "=1.0.0" }`.
The two libraries share `Token` and its statics within one link.
Separately published libraries share them when Cargo resolves the same
package (name, version and source) and compatible build. Equal versions
at different paths do not suffice. Check configuration after feature
unification. Bind generated calls to the facts their proofs used, even
in a different workspace. If the selected library lacks a required
hidden entry, ask for it to be regenerated. Refuse incompatible builds.

Rust dependencies use ordinary imports and the versions locked in
`Proverb.lock`. There is no bridge in the output. Under RFC 0249, `std = true` in
`[dependencies.rust]` selects `std` for that package. `use rust::std::thread` prints as
`use std::thread`. Native and C links follow RFC 0249.

Report the smallest Rust library needed. `core` needs no allocator.
`alloc` adds allocation. `std` adds host services, including process
abort. `--rust-library alloc` sets a ceiling. Dependencies count too.

| Proverb | Rust when equivalent | What must agree |
|---|---|---|
| Scalars, references, slices, `str` | Core types | Width, validity, loans, lifetimes |
| `Option`, `Result`, tuples | Core equivalents | Convert only at the signature positions RFC 0234 permits |
| `Vec<T, A>` | `alloc::vec::Vec<T>` | Allocator, capacity and failure. Reserve fallibly and return the element on failure |
| `Box<T, A>` | `alloc::boxed::Box<T>` | Allocation, release and failure. Plain `Box::new` cannot recover an allocation error |
| `String` | `alloc::string::String` | Encoding, failure and type identity inside generics |
| `Ptr<T>`, `Foreign<T>` | Private pointer or handle | Provenance, lifetime, ownership and thread |
| Cells, atomics, locks | Checked library implementation | Access, ordering and failure, including poisoning |

For a mismatch, print the Proverb implementation, supply reviewed support
or refuse. Never assume `Malloc` is the Rust global allocator.

### Panics and tests

The printer allows only operations with a reason they cannot unwind
outside guarded calls. A failed `assert(ok)` calls
`std::process::abort`. A failed allocation returns the source error or
aborts when the source says to. A crate needing the abort helper requires
`std` even when it calls no Rust dependency.

Only crates calling Rust crates or caller-supplied closures or trait
implementations check the panic strategy. They reject unwinding builds
outside tests. Cargo builds tests with unwinding. A development dependency
enables `unwinding-tests` for the library used by those tests.

Mixed builds of tests and programs, examples, `--all-features`, an
explicit feature request or Cargo resolver 1 can let a program unwind
if its profile permits it. Generated workspaces use resolver 3 and
set both profiles to abort.

Keep the guarantee in every build. Where unwinding is possible, put
a private non-unwinding `extern "C"` boundary immediately around each
potentially unwinding call, including implicit calls. A panic leaving
the call aborts before a caller can catch it. For example, after
`*x = 0; f(); *x = 1;` an outer catch cannot reveal zero. Before `f`,
exclude observation of zero through re-entry, a panic hook, a destructor
or another thread. Otherwise refuse. A hook alone cannot do this.

```rust
#[test]
fn areas() {
    crate::testing::strict();
    assert!(square(3).size() == 9);
}
```

The module imports `crate::testing::assert` for tests.
The helper installs a panic hook. The test assertion marks its own failure
on the current thread. The hook consumes that mark and lets the harness
fail this test. Other panics reaching the hook abort the process.
Callbacks, production code and tests with cleanup still due use the
aborting assertion. Resuming an unwind bypasses the hook. Another hook
can replace it. Tests written by a consumer do not install it.

Cargo runs tests of one test binary together. An abort stops that binary.
Proverb's own harness keeps `test.isolation`. Use `cargo nextest run`
for a fresh process per test. The test harness needs `std` even for a
`no_std` library.

### C imports and exports

Nikhil chose [a separate C entry behind `c-api`](../decisions/rust-c-entries-use-c-api.md).
A Rust client calls the ordinary safe `pub fn` when one is available.
Adding C exports is a later build step.

Put foreign declarations and unsafe calls in private modules. Generate
`build.rs` and Cargo `links` entries for the selected native libraries.
Include required headers and distributable archives. List host requirements.
C++ needs a C interface and its runtime. RFC 0253 covers publishing C.

For example, build a C archive with
`cargo rustc -p bytes --release --features c-api --crate-type staticlib`.
Enable `c-api` only for that library. A binary with exports gets its
own feature. Neither switch enables a dependency's C symbols. In a `no_std`
library enable `extern crate std` for this final archive to provide the
panic handler and allocator. Refuse if the target or ceiling excludes it.

A separate module provides each unmangled symbol and the
header is exactly the one from `--emit header`. Even plain values use
the same adapter pattern.

```rust
#[cfg(feature = "c-api")]
mod c_api {
    // SAFETY: the final link reserves this symbol for this adapter.
    #[unsafe(no_mangle)]
    unsafe extern "C" fn demo_id(n: u32) -> u32 {
        crate::runtime::with_float_env(|| super::demo_id(n))
    }
}
```

The helper resets floating-point controls on entry and restores them
on return, including on callbacks. The adapter calls the safe function
where one exists. C-only entries have no safe Rust path.
For a slice, use `&[]` for zero length even
with a null pointer. Otherwise the unsafe conversion cites the C caller's
loan, range and validity promises. A Rust panic reaching `extern "C"`
aborts. No exception may enter from C++. Feature unification and
`--all-features` can enable C names. Check the final link for conflicts.

### What fails

A missing mapping, incompatible lock, unsupported target or loan rustc
refuses stops the command before it writes the destination. For example,
`replace calls assert, which requires std to abort. The selected ceiling is alloc. Allow std or remove the aborting path.`

### How to check the output

Run `cargo check --workspace --locked` on staged output by default.
It catches type and borrow errors. It can miss code generation errors
and unresolved native symbols. CI builds and runs both profiles,
including tests and C adapters.

Match each operation selected during type checking. Refuse unknowns.
A float bit conversion prints `f.to_bits()`. A numeric cast would compile
and give the wrong answer. Run repository programs through C and Rust.
For files valid in both languages, also check that each prints byte for
byte as itself, including comments.

### Build order

1. Print `bytes` above and a package containing LevelDB's `util/hash.prvb`
   and `util/coding.prvb`. Build both and pass their tests. Include
   comments, Cargo files, a safe Rust client and in-place updates.
   Use today's `extern` as C until the spelling change lands.
2. Print and build the whole LevelDB migration. Add the library mappings,
   native imports and opt-in `c-api` adapters its C++ callers need.
   Remove the obsolete positive `Discard` derives in the migration.
   Keep the two linear builders and their explicit C release functions.
   Report their boxed constructors as C-only.
   Link the generated library into LevelDB and pass LevelDB's own tests.
3. Cover the remaining dependency graphs, direct Rust calls and native
   providers. Refuse unsupported requests at every step.
4. Migrate the grammar, formatter, diagnostics and [existing examples](../rust-extern-migration.md)
   together. That separate migration needs `expectation-change`.

### Later

Cache item text in Gravel, format only changed files and use Jitter to
run the Proverb side of quick comparisons. Keep C in CI. Share the
directory updater, file inventory and cache with printed C.

## Rules

[Proposed chapter](../../spec/248-proposed-rust-output.md)

<details>
<summary>New and changed rules with examples</summary>

| Rule | Examples |
|---|---|
| `rustout.safe` | `litmus-packages/rust-output/safe-ok.accept.json`, `litmus-packages/rust-output/safe-bad.reject.json` |
| `rustout.command` | `litmus-packages/rust-output/destination-empty.accept.json`, `litmus-packages/rust-output/destination-occupied.reject.json` |
| `rustout.update` | `litmus-packages/rust-output/update-ok.accept.json`, `litmus-packages/rust-output/update-bad.reject.json` |
| `rustout.inputs` | `litmus-packages/rust-output/inputs-ok.accept.json`, `litmus-packages/rust-output/inputs-bad.reject.json` |
| `rustout.atomic` | `litmus-packages/rust-output/atomic-ok.accept.json`, `litmus-packages/rust-output/atomic-bad.reject.json` |
| `rustout.validate` | `litmus-packages/rust-output/validate-ok.accept.json`, `litmus-packages/rust-output/validate-bad.reject.json` |
| `rustout.report` | `litmus-packages/rust-output/report-ok.accept.json`, `litmus-packages/rust-output/report-bad.reject.json` |
| `rustout.modules` | `litmus-packages/rust-output/modules-ok.accept.json`, `litmus-packages/rust-output/modules-bad.reject.json` |
| `rustout.identity` | `litmus-packages/rust-output/identity-ok.accept.json`, `litmus-packages/rust-output/identity-bad.reject.json` |
| `rustout.files` | `litmus-packages/rust-output/files-ok.accept.json`, `litmus-packages/rust-output/files-bad.reject.json` |
| `rustout.source` | `litmus-packages/rust-output/source-ok.accept.json`, `litmus-packages/rust-output/source-bad.reject.json` |
| `rustout.stable` | `litmus-packages/rust-output/stable-ok.accept.json`, `litmus-packages/rust-output/stable-bad.reject.json` |
| `rustout.self` | `litmus-packages/rust-output/identical-ok.accept.json`, `litmus-packages/rust-output/identical-bad.reject.json` |
| `rustout.language` | `litmus-packages/rust-output/layout-enum-ok.accept.json`, `litmus-packages/rust-output/language-type-ok.accept.json`, `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json`, `litmus-packages/rust-output/language-type-bad.reject.json`, `litmus-packages/rust-output/layout-enum-bad.reject.json` |
| `rustout.case` | `litmus-packages/rust-output/case-ok.accept.json`, `litmus-packages/rust-output/case-bad.reject.json` |
| `rustout.spelling` | `litmus-packages/rust-output/spelling-ok.accept.json`, `litmus-packages/rust-output/spelling-bad.reject.json` |
| `rustout.layout` | `litmus-packages/rust-output/layout-ok.accept.json`, `litmus-packages/rust-output/layout-bad.reject.json` |
| `rustout.public` | `litmus-packages/rust-output/rights-ok.accept.json`, `litmus-packages/rust-output/rights-bad.reject.json` |
| `rustout.cross` | `litmus-packages/rust-output/cross-ok.accept.json`, `litmus-packages/rust-output/cross-bad.reject.json` |
| `rustout.hidden` | `litmus-packages/rust-output/hidden-ok.accept.json`, `litmus-packages/rust-output/hidden-bad.reject.json` |
| `rustout.signature` | `litmus-packages/rust-output/signature-ok.accept.json`, `litmus-packages/rust-output/signature-bad.reject.json` |
| `rustout.rights` | `litmus-packages/rust-output/loan-ok.accept.json`, `litmus-packages/rust-output/loan-bad.reject.json` |
| `rustout.symbol` | `litmus-packages/rust-output/symbol-ok.accept.json`, `litmus-packages/rust-output/symbol-bad.reject.json` |
| `rustout.environment` | `litmus-packages/rust-output/environment-ok.accept.json`, `litmus-packages/rust-output/environment-bad.reject.json` |
| `rustout.projection` | `litmus-packages/rust-output/projection-ok.accept.json`, `litmus-packages/rust-output/projection-bad.reject.json` |
| `rustout.rustabi` | `litmus-packages/rust-output/rust-entry-ok.accept.json`, `litmus-packages/rust-output/rust-entry-bad.reject.json` |
| `rustout.types` | `litmus-packages/rust-output/types-ok.accept.json`, `litmus-packages/rust-output/types-bad.reject.json` |
| `rustout.construct` | `litmus-packages/rust-output/construct-ok.accept.json`, `litmus-packages/rust-output/construct-bad.reject.json` |
| `rustout.moves` | `litmus-packages/rust-output/moves-ok.accept.json`, `litmus-packages/rust-output/moves-bad.reject.json` |
| `rustout.threads` | `litmus-packages/rust-output/threads-ok.accept.json`, `litmus-packages/rust-output/threads-bad.reject.json` |
| `rustout.generic` | `litmus-packages/rust-output/generic-ok.accept.json`, `litmus-packages/rust-output/generic-bad.reject.json` |
| `rustout.forget` | `litmus-packages/rust-output/mutable-ok.accept.json`, `litmus-packages/rust-output/nested-ok.accept.json`, `litmus-packages/rust-output/rust-ticket.accept.json`, `litmus-packages/rust-output/ticket-ok.accept.json`, `litmus-packages/rust-output/rust-ticket.reject.json`, `litmus-packages/rust-output/ticket-bad.reject.json`, `litmus-packages/rust-output/nested-bad.reject.json`, `litmus-packages/rust-output/mutable-bad.reject.json` |
| `rustout.crates` | `litmus-packages/rust-output/features-ok.accept.json`, `litmus-packages/rust-output/features-bad.reject.json` |
| `rustout.agreement` | `litmus-packages/rust-output/agreement-ok.accept.json`, `litmus-packages/rust-output/agreement-bad.reject.json` |
| `rustout.import` | `litmus-packages/rust-output/import-ok.accept.json`, `litmus-packages/rust-output/import-bad.reject.json` |
| `rustout.library` | `litmus-packages/rust-output/ceiling-ok.accept.json`, `litmus-packages/rust-output/ceiling-bad.reject.json` |
| `rustout.mapping` | `litmus-packages/rust-output/mapping-ok.accept.json`, `litmus-packages/rust-output/mapping-bad.reject.json` |
| `rustout.native` | `litmus-packages/rust-output/prototype-ok.accept.json`, `litmus-packages/rust-output/prototype-bad.reject.json` |
| `rustout.operation` | `litmus-packages/rust-output/float-ok.accept.json`, `litmus-packages/rust-output/float-bad.reject.json` |
| `rustout.unsafe` | `litmus-packages/rust-output/unsafe-ok.accept.json`, `litmus-packages/rust-output/unsafe-bad.reject.json` |
| `rustout.unwind` | `litmus-packages/rust-output/unwind-ok.accept.json`, `litmus-packages/rust-output/unwind-bad.reject.json` |
| `rustout.abort` | `litmus-packages/rust-output/abort-ok.accept.json`, `litmus-packages/rust-output/abort-bad.reject.json` |
| `rustout.panic` | `litmus-packages/rust-output/consumer-ok.accept.json`, `litmus-packages/rust-output/consumer-bad.reject.json` |
| `rustout.feature` | `litmus-packages/rust-output/feature-ok.accept.json`, `litmus-packages/rust-output/feature-bad.reject.json` |
| `rustout.barrier` | `litmus-packages/rust-output/barrier-ok.accept.json`, `litmus-packages/rust-output/barrier-bad.reject.json` |
| `rustout.reentry` | `litmus-packages/rust-output/reentry-ok.accept.json`, `litmus-packages/rust-output/reentry-bad.reject.json` |
| `rustout.tests` | `litmus-packages/rust-output/selection-ok.accept.json`, `litmus-packages/rust-output/selection-bad.reject.json` |
| `rustout.test-selection` | `litmus-packages/rust-output/test-selection-ok.accept.json`, `litmus-packages/rust-output/test-selection-bad.reject.json` |
| `rustout.harness` | `litmus-packages/rust-output/harness-ok.accept.json`, `litmus-packages/rust-output/harness-bad.reject.json` |
| `rustout.hook` | `litmus-packages/rust-output/same-file-ok.accept.json`, `litmus-packages/rust-output/same-file-bad.reject.json` |
| `rustout.cleanup` | `litmus-packages/rust-output/cleanup-ok.accept.json`, `litmus-packages/rust-output/cleanup-bad.reject.json` |
| `rustout.callback` | `litmus-packages/rust-output/callback-ok.accept.json`, `litmus-packages/rust-output/callback-bad.reject.json` |
| `fn.pointer.extern` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `foreign.callback.type` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `foreign.caller` | `litmus-packages/rust-output/projection-ok.accept.json`, `litmus-packages/rust-output/projection-bad.reject.json` |
| `foreign.definition` | `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json` |
| `foreign.roots` | `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json` |
| `foreign.value` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `foreign.value.enum` | `litmus-packages/rust-output/layout-enum-ok.accept.json`, `litmus-packages/rust-output/layout-enum-bad.reject.json` |
| `foreign.value.struct` | `litmus-packages/rust-output/layout-ok.accept.json`, `litmus-packages/rust-output/layout-bad.reject.json` |
| `ops.assert` | `litmus-packages/rust-output/callback-ok.accept.json`, `litmus-packages/rust-output/callback-bad.reject.json` |
| `refs.fn-pointer.extern` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `rust.toolchain` | `litmus-packages/rust-output/toolchain-ok.accept.json`, `litmus-packages/rust-output/toolchain-bad.reject.json` |
| `syntax.data` | `litmus-packages/rust-output/layout-ok.accept.json`, `litmus-packages/rust-output/layout-bad.reject.json` |
| `syntax.fn` | `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json` |
| `syntax.item` | `litmus-packages/rust-output/language-type-ok.accept.json`, `litmus-packages/rust-output/language-type-bad.reject.json` |
| `syntax.type` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `trust.abi` | `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json` |
| `trust.abi.call` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `trust.abi.callback` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `trust.abi.checks` | `litmus-packages/rust-output/signature-ok.accept.json`, `litmus-packages/rust-output/signature-bad.reject.json` |
| `trust.abi.definition` | `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json` |
| `trust.abi.export` | `litmus-packages/rust-output/rust-entry-ok.accept.json`, `litmus-packages/rust-output/rust-entry-bad.reject.json` |
| `trust.abi.foreign` | `litmus-packages/rust-output/rust-entry-ok.accept.json`, `litmus-packages/rust-output/rust-entry-bad.reject.json` |
| `trust.abi.pointer` | `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json` |
| `trust.abi.type` | `litmus-packages/rust-output/language-type-ok.accept.json`, `litmus-packages/rust-output/language-type-bad.reject.json` |
| `trust.abi.type.export` | `litmus-packages/rust-output/language-type-ok.accept.json`, `litmus-packages/rust-output/language-type-bad.reject.json` |
| `trust.abi.values` | `litmus-packages/rust-output/layout-ok.accept.json`, `litmus-packages/rust-output/layout-bad.reject.json` |

</details>

## Interactions

Nikhil chose the safe Rust guarantee, external interfaces, shared rights,
crate boundaries, unsafe proof calls, test hook and comparison strategy. See the [decision register](../decisions/README.md).

Extend `trust.abi.foreign` for safe Rust clients and `trust.abi.export`
for Rust entries. Explicit printing requires the release's Rust toolchain
even for a pure package, an exception to `rust.toolchain`. Use the accepted rules for stored references and implicit borrowing
(RFCs 0227 and 0229), constants (0243) and Rust calls (0228, 0232,
0234). The spike revision rejects some stored loans and adds explicit
dereferences. It only retains simple constant names. Preserve the
chosen implementation as blanket impls land.

On acceptance extend [TRUST.md](../TRUST.md) for the printer, export
checks, library mappings, Cargo graph, panic policy and Rust toolchain.
The Cargo exception to `ops.assert` differs from [process abort](../decisions/an-abort-ends-the-process.md).
It cannot justify unsafe code. Retain RFC 0115's host assumptions.
The trust report names every unsafe adapter and cross-crate call with its obligations.
There is no new proof assumption.

A later `using` scope could allow unwinding for particular calls. It
would need to specify obligations on exceptional exits and how a local
choice interacts with the crate strategy and test hook.

## Alternatives

The runtime IR loses source structure. Share names, locations and foreign
checks with C. A full comparison through erasure adds compiler work and
can come later. A separate test workspace costs a launch per test and
loses ordinary discovery.

## Prior art

[Cargo features](https://doc.rust-lang.org/cargo/reference/resolver.html#feature-resolver-version-2),
[panic hooks](https://doc.rust-lang.org/std/panic/fn.set_hook.html),
[unwinding across C](https://doc.rust-lang.org/reference/items/functions.html#unwinding),
[automatic traits](https://doc.rust-lang.org/reference/special-types-and-traits.html#auto-traits),
[forgetting values](https://doc.rust-lang.org/std/mem/fn.forget.html),
[process abort](https://doc.rust-lang.org/std/process/fn.abort.html),
[panic handlers](https://doc.rust-lang.org/reference/panic.html#the-panic_handler-attribute),
[Cargo discovery](https://doc.rust-lang.org/cargo/reference/cargo-targets.html#target-auto-discovery)
and [nextest isolation](https://nexte.st/docs/design/how-it-works/).

## Unresolved questions

None. The [decision issue](../../issues/readable-rust-output.md) records
the answers. RFC 0248 remains proposed.
