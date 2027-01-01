# RFC 0248: Print a checked package as readable Rust

- **Status:** proposed
- **Issue:** issues/readable-rust-output.md
- **Supersedes:** none

## Summary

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

`out/generated/src/bytes/src/lib.rs`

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
  generated/
    Cargo.toml
    src/lib.rs
    src/bytes/src/lib.rs
    src/c_api.rs
    include/api.h
  bytes/
    Cargo.toml
    src/lib.rs
```

The top-level `Cargo.toml` selects the crates and sets both build profiles.

```toml
[workspace]
members = ["generated", "bytes"]
resolver = "3"

[profile.dev]
panic = "abort"

[profile.release]
panic = "abort"
```

`generated` holds the implementation. Its root declares the modules
and any crate attributes. `bytes` depends on `generated` by path.
After any `#![no_std]` attribute it just says `pub use generated::bytes::*;`.
The report lists names, omissions, requirements and the checks that
justified each export.

An edit to one body changes only that item's text when its dependencies
and interface are stable. Adding an unrelated function leaves the rest
alone.

Run the same command to update the tree. Unchanged files keep their
timestamps. If someone edited a generated file, the command names it
and stops before changing anything.

### What a Rust caller can use

Write `extern "C"` or `extern "Rust"`. Case does not matter.
`proverb fmt` writes those spellings. A missing language gets a fix
inserting `"C"`. Use the same marker on C function pointers and
C-layout declarations. For example, `extern "c" type Count = u32;`
requests C layout. Rust needs no layout marker for a public type. An ordinary `pub fn` stays inside the generated
crate. An invalid external declaration is an error at its source.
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
| A duty that must eventually be discharged | A returned ticket that must clear a registration |

The host still provides RFC 0115's normal process and thread conditions,
such as keeping a library loaded while its code runs. A Rust caller
owes no extra proof or unchecked argument promise.

Rust may forget a result. For either language, a concrete `!Discard`
result qualifies only if forgetting can leak just its own storage and
normal destruction is safe. A Rust entry can then return a builder by
value without making it a generic `Type` under RFC 0234. Use `#[must_use]`.
A proof or a sealed input right makes a named external
declaration invalid in the first place.

### Dependencies

Select several libraries with repeated `-p`. They share one implementation
and one module per resolved package. Both can use the same `Token`.
Separate invocations produce distinct types.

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
aborting assertion. A caught panic across a partial write could expose
a broken invariant. Resuming an
unwind bypasses the hook. Another hook can replace it. Tests written by
a consumer do not install it.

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
`cargo rustc -p generated --release --features c-api --crate-type staticlib`.
The implementation crate leaves `c-api` off by default. In a `no_std`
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
        crate::runtime::with_float_env(|| super::demo::demo_id(n))
    }
}
```

The helper resets floating-point controls on entry and restores them
on return, including on callbacks. The adapter calls the safe function
where one exists. C-only entries
have no public Rust path. For a slice, use `&[]` for zero length even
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
| `rustout.command` | `litmus-packages/rust-output/destination-empty.accept.json`, `litmus-packages/rust-output/destination-occupied.reject.json` |
| `rustout.update` | `litmus-packages/rust-output/update-ok.accept.json`, `litmus-packages/rust-output/update-bad.reject.json` |
| `rustout.inputs` | `litmus-packages/rust-output/inputs-ok.accept.json`, `litmus-packages/rust-output/inputs-bad.reject.json` |
| `rustout.atomic` | `litmus-packages/rust-output/atomic-ok.accept.json`, `litmus-packages/rust-output/atomic-bad.reject.json` |
| `rustout.validate` | `litmus-packages/rust-output/validate-ok.accept.json`, `litmus-packages/rust-output/validate-bad.reject.json` |
| `rustout.report` | `litmus-packages/rust-output/report-ok.accept.json`, `litmus-packages/rust-output/report-bad.reject.json` |
| `rustout.modules` | `litmus-packages/rust-output/identity-ok.accept.json`, `litmus-packages/rust-output/identity-bad.reject.json` |
| `rustout.files` | `litmus-packages/rust-output/files-ok.accept.json`, `litmus-packages/rust-output/files-bad.reject.json` |
| `rustout.source` | `litmus-packages/rust-output/source-ok.accept.json`, `litmus-packages/rust-output/source-bad.reject.json` |
| `rustout.stable` | `litmus-packages/rust-output/stable-ok.accept.json`, `litmus-packages/rust-output/stable-bad.reject.json` |
| `rustout.self` | `litmus-packages/rust-output/identical-ok.accept.json`, `litmus-packages/rust-output/identical-bad.reject.json` |
| `rustout.language` | `litmus-packages/rust-output/layout-enum-ok.accept.json`, `litmus-packages/rust-output/language-type-ok.accept.json`, `litmus-packages/rust-output/language-pointer-ok.accept.json`, `litmus-packages/rust-output/language-ok.accept.json`, `litmus-packages/rust-output/language-bad.reject.json`, `litmus-packages/rust-output/language-pointer-bad.reject.json`, `litmus-packages/rust-output/language-type-bad.reject.json`, `litmus-packages/rust-output/layout-enum-bad.reject.json` |
| `rustout.case` | `litmus-packages/rust-output/case-ok.accept.json`, `litmus-packages/rust-output/case-bad.reject.json` |
| `rustout.spelling` | `litmus-packages/rust-output/spelling-ok.accept.json`, `litmus-packages/rust-output/spelling-bad.reject.json` |
| `rustout.layout` | `litmus-packages/rust-output/layout-ok.accept.json`, `litmus-packages/rust-output/layout-bad.reject.json` |
| `rustout.public` | `litmus-packages/rust-output/rights-ok.accept.json`, `litmus-packages/rust-output/rights-bad.reject.json` |
| `rustout.signature` | `litmus-packages/rust-output/signature-ok.accept.json`, `litmus-packages/rust-output/signature-bad.reject.json` |
| `rustout.rights` | `litmus-packages/rust-output/loan-ok.accept.json`, `litmus-packages/rust-output/loan-bad.reject.json` |
| `rustout.symbol` | `litmus-packages/rust-output/symbol-ok.accept.json`, `litmus-packages/rust-output/symbol-bad.reject.json` |
| `rustout.environment` | `litmus-packages/rust-output/environment-ok.accept.json`, `litmus-packages/rust-output/environment-bad.reject.json` |
| `rustout.projection` | `litmus-packages/rust-output/projection-ok.accept.json`, `litmus-packages/rust-output/projection-bad.reject.json` |
| `rustout.rustabi` | `litmus-packages/rust-output/rust-entry-ok.accept.json`, `litmus-packages/rust-output/rust-entry-bad.reject.json` |
| `rustout.types` | `litmus-packages/rust-output/types-ok.accept.json`, `litmus-packages/rust-output/types-bad.reject.json` |
| `rustout.construct` | `litmus-packages/rust-output/construct-ok.accept.json`, `litmus-packages/rust-output/construct-bad.reject.json` |
| `rustout.generic` | `litmus-packages/rust-output/generic-ok.accept.json`, `litmus-packages/rust-output/generic-bad.reject.json` |
| `rustout.forget` | `litmus-packages/rust-output/ticket-ok.accept.json`, `litmus-packages/rust-output/ticket-bad.reject.json`, `litmus-packages/rust-output/rust-builder.accept.json`, `litmus-packages/rust-output/rust-ticket.reject.json` |
| `rustout.crates` | `litmus-packages/rust-output/features-ok.accept.json`, `litmus-packages/rust-output/features-bad.reject.json` |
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

Nikhil decided the external interfaces, shared rights, one implementation,
test hook and comparison strategy. See the [decision register](../decisions/README.md).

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
The trust report names every unsafe adapter and its obligations.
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
[process abort](https://doc.rust-lang.org/std/process/fn.abort.html)
[panic handlers](https://doc.rust-lang.org/reference/panic.html#the-panic_handler-attribute),
[Cargo discovery](https://doc.rust-lang.org/cargo/reference/cargo-targets.html#target-auto-discovery)
and [nextest isolation](https://nexte.st/docs/design/how-it-works/).

## Unresolved questions

[Two choices for Nikhil](../../issues/readable-rust-output.md)

1. Allow only checked storage-only `!Discard` results to escape.
2. Keep separately generated libraries distinct. Generate together when types must cross.
