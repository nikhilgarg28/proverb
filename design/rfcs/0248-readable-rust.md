# RFC 0248: Print a checked package as readable Rust

- **Status:** accepted
- **Issue:** issues/readable-rust-output.md
- **Supersedes:** none

## Summary

**Safe Rust callers cannot break what Proverb proved.** The one exception
is a panic that unwinds through generated code in a test configuration.
Memory safety holds even then.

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

The workspace `Cargo.toml` sets both profiles to abort.

```toml
[workspace]
members = ["bytes"]
resolver = "3"

[profile.dev]
panic = "abort"

[profile.release]
panic = "abort"
```

`bytes/Cargo.toml` lists its targets, edition 2024, minimum Rust version,
dependencies and features. The report explains omissions and exports.

Run the command again after editing Proverb. Changing a body changes
only that item if its dependencies and interface stay the same.
Unchanged files keep their timestamps. An edited output stops the update.

### What a Rust caller can use

Only `pub extern` declares a supported entry. Use `extern "Rust"` for
methods, closures and generics. A `pub extern "C" fn` also gives Rust
a safe `pub fn` when its signature allows one.

Language names ignore case. `proverb fmt` writes `"C"` and `"Rust"`.
A bare `extern` gets a fix inserting `"C"`, including on pointers and
C-layout types.

Rust lends shared roots from `&Rust`, including `&Heap` and `&Abort`.
Report these valid C entries as C-only.

| What Rust cannot supply | Example from the signature |
|---|---|
| A root that the call may keep | `needs(Heap)` |
| The current thread or permission to wait | `needs(&Current<t>)` or `needs(&mut Suspend)` |
| A logical thread identity even without `Current` | `editor_lines<t: ThreadId>(e: &Editor<t>)` |
| A C caller's extra promises that Rust types cannot enforce | A retained `extern "C" fn()` with restricted effects, a loan with no expressible lifetime, or `Foreign<Db>` of unknown origin |
| An additional thread or process promise | A thread-bound handle without a thread check, or a callback into a library that may unload |
| Any `!Discard` value passed to the caller | A returned ticket, even inside a box |
| A destructor needing another allocator | A box tied to a particular arena |

A proof or sealed input right makes an external declaration invalid.
Reject a requested Rust entry if any part of its interface fails.
RFC 0115's host conditions still apply.

### Calls between crates

`pub(crate)` keeps its meaning. An ordinary `pub fn` used only in
its crate becomes `pub(crate)`. If an integration test calls `at` above,
the library instead gives it a hidden unsafe entry.

```rust
/// # Safety
/// The caller must establish `i < bytes.len()`.
#[doc(hidden)]
pub unsafe fn at(bytes: &[u8], i: usize) -> u8 {
    bytes[i]
}
```

```rust
// SAFETY: b"ab" has length 2 and 1 < 2.
let last = unsafe { bytes::at(b"ab", 1) };
```

Each call records its proof. Other obligations need a precise unsafe
contract or the printer refuses the call. Use
`#[doc(hidden)] pub fn` for unrestricted calls between crates.
Anyone can call a hidden function, so it needs the full safety check.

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
| Observe a partial write | Exclude re-entry and protect state before abort. A caught test unwind can still reveal it | `catch_unwind` around `replace` |
| Change a dependency's assumptions | Bind each call to the checked configuration or refuse | A feature reduces the proved bound from eight to four |

The [trust model](../TRUST.md) covers the generated tree, its providers
and the host. There is no extra promise of a clean exit, termination
or freedom from leaks. An unsafe caller can violate a contract.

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

When no mapping fits, print the Proverb implementation, supply reviewed
support or refuse.

### Which values Rust can keep

Rust may forget a result. Check every value the caller can obtain,
including nested values, mutable outputs and callback arguments.
Exclude linear values. Drop may use shared parts of `&Rust` and the
ambient allocator `Malloc`. It must give nothing back. Other allocators
stay out.

`Malloc` is a fieldless value anyone can make. Each drop can borrow its
own, even on another thread or inside a callback. The loan says nothing
about who else can allocate. The receipt for the block determines who can
free it. This uses [RFC 0090](0090-allocators-feed-the-heap.md) and
[RFC 0139](0139-allocators-are-named.md).

A C-backed `Box<T, Malloc>` can print as `MallocBox<T>`. Its destructor
drops `T` and calls the matching C `free` on the original allocation.
Use Rust's `Vec<T>` or `String` when Rust owns the storage throughout
and the allocation contract matches. Otherwise keep the C-backed
representation with its own destructor.

Generated crates never set `#[global_allocator]`. The final Rust program
chooses it, and Rust rejects two declarations. Ordinary Rust vectors,
boxes and strings use that allocator for both allocation and release.
`MallocBox` uses C's `malloc` and `free` directly. Copy to cross between
them. In the coordinator's trial, a Rust allocator that offset its
pointers worked alongside `MallocBox`. Passing a vector's pointer to
C's `free` aborted.

For LevelDB, derive `Drop` on `BlockBuilder`. Write `Drop` for
`FilterBlockBuilder` to release the private C++ string. Both boxed
constructors can then cross if the remaining interface checks pass.
Rust must never obtain the `Foreign<cxx_string>` itself or invalidate a
proof by forgetting the builder.

### Panics and tests

Print ordinary calls. A source abort or failed production assertion
ends the process without a panic. The helper requires `std`.

Only crates calling Rust crates or caller-supplied closures or trait
implementations check the panic strategy. They reject unwinding builds
unless `cfg(test)` or `unwinding-tests` is active. A development dependency
enables the feature for plain `cargo test`.

**A shipped program can enter this configuration.** A consumer can select
an unwinding profile and enable the feature directly, through
`--all-features` or in a mixed test and program build. The generated
workspace uses resolver 3 and aborts in both normal profiles.

```rust
fn replace(x: &mut u32, f: impl FnOnce()) {
    *x = 0;
    f();
    *x = 1;
}
```

If `f` unwinds through `replace`, an outer catch can see zero. The
exception covers that loss of a proved fact. Memory safety still has to
hold during cleanup and on later calls. Reject output that cannot ensure
it. Protect shared state against callbacks, hooks and other threads even
before an abort.

```rust
#[test]
fn areas() {
    crate::testing::strict();
    assert!(square(3).size() == 9);
}
```

The module imports `crate::testing::assert`. The helper installs a panic
hook. Only a direct assertion with cleanup
complete may mark its failure and let Cargo catch it. The hook aborts on
other panics. A replaced hook, `resume_unwind` or a consumer's own tests
can bypass it.

Cargo tests in one binary share a process. An abort ends that binary.
Use `cargo nextest run` for a process per test. Proverb's runner retains
`test.isolation`. Cargo tests need `std` even for a `no_std` library.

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
   Give both builders the destructors above. Keep the C release
   functions and let each consume its box once. Test both Rust constructors.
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

[Chapter 248](../../spec/248-proposed-rust-output.md).
`rustout.unwind-safety` replaces the proposed `rustout.barrier`.

<details>
<summary>New and changed rules with examples</summary>

| Rule | Examples |
|---|---|
| `rustout.safe` | `litmus-packages/rust-output/test-unwind-ok.accept.json`, `litmus-packages/rust-output/safe-ok.accept.json`, `litmus-packages/rust-output/safe-bad.reject.json`, `litmus-packages/rust-output/test-unwind-bad.reject.json` |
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
| `rustout.rights` | `litmus-packages/rust-output/drop-allocator-ok.accept.json`, `litmus-packages/rust-output/loan-ok.accept.json`, `litmus-packages/rust-output/loan-bad.reject.json`, `litmus-packages/rust-output/drop-allocator-bad.reject.json` |
| `rustout.symbol` | `litmus-packages/rust-output/symbol-ok.accept.json`, `litmus-packages/rust-output/symbol-bad.reject.json` |
| `rustout.environment` | `litmus-packages/rust-output/environment-ok.accept.json`, `litmus-packages/rust-output/environment-bad.reject.json` |
| `rustout.projection` | `litmus-packages/rust-output/projection-ok.accept.json`, `litmus-packages/rust-output/projection-bad.reject.json` |
| `rustout.rustabi` | `litmus-packages/rust-output/rust-entry-ok.accept.json`, `litmus-packages/rust-output/rust-entry-bad.reject.json` |
| `rustout.types` | `litmus-packages/rust-output/types-ok.accept.json`, `litmus-packages/rust-output/types-bad.reject.json` |
| `rustout.construct` | `litmus-packages/rust-output/construct-ok.accept.json`, `litmus-packages/rust-output/construct-bad.reject.json` |
| `rustout.moves` | `litmus-packages/rust-output/moves-ok.accept.json`, `litmus-packages/rust-output/moves-bad.reject.json` |
| `rustout.threads` | `litmus-packages/rust-output/threads-ok.accept.json`, `litmus-packages/rust-output/threads-bad.reject.json` |
| `rustout.generic` | `litmus-packages/rust-output/generic-ok.accept.json`, `litmus-packages/rust-output/generic-bad.reject.json` |
| `rustout.forget` | `litmus-packages/rust-output/drop-vector-ok.accept.json`, `litmus-packages/rust-output/drop-private-ok.accept.json`, `litmus-packages/rust-output/ticket-ok.accept.json`, `litmus-packages/rust-output/rust-ticket.accept.json`, `litmus-packages/rust-output/nested-ok.accept.json`, `litmus-packages/rust-output/mutable-ok.accept.json`, `litmus-packages/rust-output/mutable-bad.reject.json`, `litmus-packages/rust-output/nested-bad.reject.json`, `litmus-packages/rust-output/rust-ticket.reject.json`, `litmus-packages/rust-output/ticket-bad.reject.json`, `litmus-packages/rust-output/drop-private-bad.reject.json`, `litmus-packages/rust-output/drop-vector-bad.reject.json` |
| `rustout.drop` | `litmus-packages/rust-output/drop-vector-ok.accept.json`, `litmus-packages/rust-output/drop-private-ok.accept.json`, `litmus-packages/rust-output/drop-gives-ok.accept.json`, `litmus-packages/rust-output/drop-allocator-ok.accept.json`, `litmus-packages/rust-output/drop-allocator-bad.reject.json`, `litmus-packages/rust-output/drop-gives-bad.reject.json`, `litmus-packages/rust-output/drop-private-bad.reject.json` |
| `rustout.crates` | `litmus-packages/rust-output/features-ok.accept.json`, `litmus-packages/rust-output/features-bad.reject.json` |
| `rustout.agreement` | `litmus-packages/rust-output/agreement-ok.accept.json`, `litmus-packages/rust-output/agreement-bad.reject.json` |
| `rustout.import` | `litmus-packages/rust-output/import-ok.accept.json`, `litmus-packages/rust-output/import-bad.reject.json` |
| `rustout.library` | `litmus-packages/rust-output/ceiling-ok.accept.json`, `litmus-packages/rust-output/ceiling-bad.reject.json` |
| `rustout.mapping` | `litmus-packages/rust-output/drop-runtime-ok.accept.json`, `litmus-packages/rust-output/mapping-ok.accept.json`, `litmus-packages/rust-output/mapping-bad.reject.json`, `litmus-packages/rust-output/drop-runtime-bad.reject.json` |
| `rustout.allocator` | `litmus-packages/rust-output/global-allocator-ok.accept.json`, `litmus-packages/rust-output/global-allocator-bad.reject.json` |
| `rustout.copy-allocation` | `litmus-packages/rust-output/copy-allocation-ok.accept.json`, `litmus-packages/rust-output/copy-allocation-bad.reject.json` |
| `rustout.native` | `litmus-packages/rust-output/prototype-ok.accept.json`, `litmus-packages/rust-output/prototype-bad.reject.json` |
| `rustout.operation` | `litmus-packages/rust-output/float-ok.accept.json`, `litmus-packages/rust-output/float-bad.reject.json` |
| `rustout.unsafe` | `litmus-packages/rust-output/unsafe-ok.accept.json`, `litmus-packages/rust-output/unsafe-bad.reject.json` |
| `rustout.unwind` | `litmus-packages/rust-output/unwind-ok.accept.json`, `litmus-packages/rust-output/unwind-bad.reject.json` |
| `rustout.abort` | `litmus-packages/rust-output/abort-ok.accept.json`, `litmus-packages/rust-output/abort-bad.reject.json` |
| `rustout.panic` | `litmus-packages/rust-output/consumer-ok.accept.json`, `litmus-packages/rust-output/consumer-bad.reject.json` |
| `rustout.feature` | `litmus-packages/rust-output/feature-ok.accept.json`, `litmus-packages/rust-output/feature-bad.reject.json` |
| `rustout.unwind-safety` | `litmus-packages/rust-output/unwind-cleanup-ok.accept.json`, `litmus-packages/rust-output/unwind-cleanup-bad.reject.json` |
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

The [decision register](../decisions/README.md) records Nikhil's choices.
The [test exception](../decisions/rust-test-unwind-exception.md)
narrows their [safe Rust guarantee](../decisions/safe-rust-preserves-proofs.md).

[`rust.generic.types`](../../spec/234-proposed-generic-rust.md) still
excludes a drop that needs `&mut Malloc`. Printing a concrete value
does not grant it `Type` or let a Proverb caller pass it to a Rust
generic through the bridge. I recommend the same allowance in a separate
change once the bridge can check the same release and escape conditions.

Extend `trust.abi.foreign` for safe Rust clients and `trust.abi.export`
for Rust entries. Explicit printing requires the release's Rust toolchain
even for a pure package, an exception to `rust.toolchain`. Use the accepted rules for stored references and implicit borrowing
(RFCs 0227 and 0229), constants (0243) and Rust calls (0228, 0232,
0234). The spike revision rejects some stored loans and adds explicit
dereferences. It only retains simple constant names. Preserve the
chosen implementation as blanket impls land.

[TRUST.md](../TRUST.md) covers the printer, export
checks, library mappings, Cargo graph, panic policy and Rust toolchain.
The Cargo exception to `ops.assert` differs from [process abort](../decisions/an-abort-ends-the-process.md).
It cannot justify unsafe code. Retain RFC 0115's host assumptions.
The trust report names every unsafe adapter and cross-crate call with its obligations.
There is no new proof assumption.

A later `using` scope could allow unwinding for particular calls. It
would need to specify obligations on exceptional exits and how a local
choice interacts with the crate strategy and test hook.

## Alternatives

A [private `extern "C"` boundary](https://github.com/nikhilgarg28/proverb/tree/4b0d81c71ad896411ed6a6cd2d823beebdff6193/spikes/rust-output/cross)
around every potentially unwinding call stopped an escaping panic,
including `resume_unwind`. An outer catch saw zero without it. A hook
still saw a deliberately published zero before abort. The wrappers
obscure ordinary calls and implicit drops. Prefer plain calls and the
stated test exception.

The runtime IR loses source structure. Share names, locations and foreign
checks with C. A full comparison through erasure adds compiler work and
can come later. A separate test workspace costs a launch per test and
loses ordinary discovery.

## Prior art

[Cargo features](https://doc.rust-lang.org/cargo/reference/resolver.html#feature-resolver-version-2),
[panic hooks](https://doc.rust-lang.org/std/panic/fn.set_hook.html),
[unwinding across C](https://doc.rust-lang.org/reference/items/functions.html#unwinding),
[automatic traits](https://doc.rust-lang.org/reference/special-types-and-traits.html#auto-traits),
[unwind safety](https://doc.rust-lang.org/nomicon/exception-safety.html),
[forgetting values](https://doc.rust-lang.org/std/mem/fn.forget.html),
[process abort](https://doc.rust-lang.org/std/process/fn.abort.html),
[panic handlers](https://doc.rust-lang.org/reference/panic.html#the-panic_handler-attribute),
[Cargo discovery](https://doc.rust-lang.org/cargo/reference/cargo-targets.html#target-auto-discovery)
and [nextest isolation](https://nexte.st/docs/design/how-it-works/).

## Unresolved questions

None. Nikhil [accepted RFC 0248](../decisions/print-checked-crates-as-rust.md)
on 2027-01-02, including ambient `Malloc` and the test unwind exception.
[All questions are closed.](../../issues/readable-rust-output.md)
