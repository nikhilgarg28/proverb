# 248. Proposed: Rust source output

[RFC 0248](../design/rfcs/0248-readable-rust.md) · [Decision issue](../issues/readable-rust-output.md)

## Running the printer

r[rustout.command]
`proverb build pkg --emit rust -o dir` accepts a new directory, an empty directory or an intact workspace made by this command.

For example, an existing `dir/notes.txt` makes the command fail. It stays untouched.

r[rustout.update]
On a repeat run, rewrite only files whose bytes changed, add new outputs and remove obsolete owned files.

`files.json` lists relative paths and digests of the other outputs.
Validate it and the old files first. Preserve unrelated files like
`target/`. Refuse an invalid inventory, a missing or edited output,
a symlink escape or an unmanaged file in the way. For example,
`generated/src/lib.rs was edited. Save your changes and restore the file or choose another -o directory.`
An unchanged file keeps its timestamp, including the inventory itself.

r[rustout.inputs]
An unmanaged file may not join the generated build.

For example, refuse a newly added `generated/build.rs` that Cargo
would run. Declare targets and build scripts explicitly. Disable
implicit discovery and reject unmanaged configuration or source paths
that would change the checked build.

r[rustout.atomic]
If generation or validation fails, the previous output stays intact.

Stage writes and deletions together. A failed check after a rename must
leave the old path and contents in place.

r[rustout.validate]
Publish only after the selected Proverb targets pass their normal checks and the staged workspace passes `cargo check --workspace --locked`.

Check production targets by default. Building, linking, running tests
and checking both profiles with warnings denied are separate CI checks.

Use edition 2024 and the release's fixed rustc and rustfmt. Record that Rust version as the minimum.
Requesting Rust output is an exception to `rust.toolchain` for programs without Rust dependencies.
If rustc rejects a loan, show both uses in the Proverb file and suggest shortening the borrow.
Do not try a different borrow with a raw pointer.

r[rustout.report]
`report.json` identifies every omitted input, erased item, hidden interface, renamed item and displaced comment by its source location and reason.

For example, report that `at` stays internal because the caller owes a proof.

## Files and packages

r[rustout.modules]
All libraries selected together under `pkg.workspace.selection` use one implementation crate with one module per resolved Proverb package instance.

```sh
proverb build . -p parser -p reader --emit rust -o out
```

The two libraries contain only re-exports of approved interfaces, such as
`pub use generated::parser::*;`. The implementation itself has the same
visibility checks. It can call an internal function after checking the
original Proverb call. No unsafe function is needed for sharing.

```rust
let token: reader::Token = parser::parse(42);
let code = reader::read_token(token);
```

Separate invocations create distinct types and statics. Separately
published re-exports share identity only if Cargo resolves one instance
of the same implementation crate. Reject incompatible requirements
instead of duplicating a shared static.

r[rustout.files]
Each selected physical `.prvb` file has one `.rs` file at the same relative path in its package.

Thus `parser/src/table/block.prvb` becomes `parser/src/table/block.rs`.
A proof-only file keeps its comments. Two declarations loading the same
path still create distinct declarations under `mod.path`. Refuse if
the two uses would require different text.

r[rustout.source]
Retain names, comments, item order, explicit parentheses, literal spelling and named constants wherever Rust can express them with the same meaning.

```rust
/// Keep the low four bits.
const MASK: u32 = 15;

fn low(x: u32) -> u32 {
    let pair = (x, 42);
    (pair.0 & MASK) ^ pair.1
}
```

Keep `42` when Rust infers `u32`. Add a suffix when inference would
change the operation. Keep `MASK` at its uses. Place proof requirements
in the documentation of the internal function. Format deterministically
with the release's rustfmt and fixed settings.

r[rustout.stable]
An item's printed text depends only on its own source, its resolved dependencies and its required Rust interface.

Editing one body with those inputs otherwise fixed changes only that
item in its module. Adding an unrelated function leaves existing items
byte-identical. Never number names by traversal order. A new import,
name conflict, changed signature, visibility or library requirement
can affect other output. Compare source files separately from digests
and source locations in the report.

r[rustout.self]
Each shared-language fixture must check as Proverb, compile unchanged as Rust, print byte for byte as itself and agree in execution through C and Rust.

Use private functions in rustfmt layout. Include control flow, arithmetic,
records, matches, generics, references and comments. Extend the set with
stored loans and deref coercions as RFCs 0227 and 0229 land. The compared
module includes its last newline. Put `#![no_std]` and guards in the
generated root. Append a caller to a copy of the module for execution.
Allow unused private items in the standalone Rust probe.

## The language of an external declaration

r[rustout.language]
Every `extern` on a function, function pointer or type declaration must name its language in a string.

```proverb
pub extern "c" fn read_code(x: u32) -> u32 { x }
type Callback = extern "C" fn(u32) -> u32;
pub extern "C" type Count = u32;
```

`extern fn f() {}`, `type Callback = extern fn();` and `extern type Count = u32;`
each get the fix `insert "C" after extern`. Ordinary `fn` types and
`import c` keep their spelling.

r[rustout.case]
Recognize only `"C"` and `"Rust"`, ignoring ASCII case.

`pub extern "rust" fn id(n: u32) -> u32 { n }` is valid.
For `extern "Go" fn f() {}` report
`unknown extern language "Go". Expected "C" or "Rust".`

r[rustout.spelling]
`proverb fmt` and generated Rust spell every retained qualifier `"C"` or `"Rust"`.

For example, format `extern "rUsT"` as `extern "Rust"`.

r[rustout.layout]
Only `extern "C"` requests a representation for a type declaration.

Write `extern "C" struct`, `extern "C" enum` or `extern "C" type`.
`extern "Rust" struct` is an error. Rust visibility comes from the
interface. RFC 0115 still excludes `extern "C" union`.

### Changes to existing rules

In `syntax.item`, `syntax.fn`, `syntax.data` and `syntax.type` replace
each `extern` prefix with `extern` followed by a language string.
In `trust.abi` and its definition, value, type, pointer, callback and
call rules, and in RFC 0115, the C rules apply to `extern "C"`.
This includes private declarations, aliases and callbacks. The C cases
of `fn.pointer.extern` and `refs.fn-pointer.extern` retain their distinct
pointer type and lifetime rules. An `extern "Rust" fn` pointer takes a
matching Rust entry and never converts to a C pointer. The Rust signature
checks below apply to it too.

Extend `trust.abi.export` and `trust.abi.foreign` to admit the safe Rust
interfaces below. The named C exports, C header, `foreign.roots` and
`foreign.caller` keep their C meanings.

## Calling from Rust

r[rustout.public]
Only an unrestricted `pub extern "C" fn` or `pub extern "Rust" fn` can publish a free function to Rust.

```proverb
pub fn ordinary(x: u32) -> u32 { x }
pub extern "C" fn read_code(x: u32) -> u32 { x }
```

`ordinary` becomes `pub(crate)` even without a proof. `read_code` becomes
`pub fn read_code`. A re-export cannot promote `ordinary`. This extends
`trust.abi.foreign` to allow the checked Rust source interface.

r[rustout.signature]
Check an external declaration against the original signature before erasure and diagnose any invalid request at the declaration.

```proverb
pub extern "C" fn bad(i: u32) -> u32 needs(@(i < 5)) { i }
```

This is an error under `foreign.roots`. Hiding `bad` would lose a requested export.
An ordinary proof-taking function is valid inside the implementation.

r[rustout.rights]
A safe Rust caller supplies only shared loans from `&Rust` as defined by `rust.rights` and `rust.generic.implement`.

```proverb
pub extern "C" fn shared() needs(&Heap, &Abort) {}
pub extern "C" fn retained() needs(Heap) {}
```

`shared` can cross. `retained` is C-only because `foreign.roots` gives
the call a new root that it can keep. A safe caller supplies no proof,
ghost argument, sealed right, exclusive loan of a root, `Current` or
`Suspend`. Express implicit loan evidence using Rust lifetimes and bounds.

r[rustout.symbol]
The implementation crate exports the named C symbols of `--emit header` exactly when its `c-api` feature is enabled.

Leave it off by default. Ship that same header. In a private module
generate a separate `#[unsafe(no_mangle)] unsafe extern "C" fn` per
symbol. The adapter for `read_code` calls the safe function. For
`retained` it calls a private body. Neither path exposes a raw entry
to safe Rust. This switch does not remove internal callbacks needed by
a C import. A collision in a known link is an error. A host linking
the archive must reserve the names. Only a validated final link may
supply a required allocator or panic implementation. A panic reaching this ABI aborts.

r[rustout.environment]
Every foreign entry and callback establishes and restores the controls in `ops.float.env`.

For example, save a C caller's upward rounding mode, compute with ties
to even and restore upward rounding before returning. Use reviewed
target support or refuse the target. A Rust platform guarantee can
discharge this check only where it covers the entire entry.

r[rustout.projection]
A valid named C entry has a safe Rust function exactly when the Rust interface and checked implementation discharge all obligations specific to the call.

For example, `&str` guarantees UTF-8. A raw pointer cannot establish
a live loan. Require a safe wrapper for a kept callback with restricted
effects or report it as C-only. Enforce object identity, aliasing,
thread affinity and synchronization as well as argument validity.
The ambient conditions of `foreign.caller` parts 5 and 6 remain host
assumptions, including no asynchronous cancellation, signal-handler
entry, unloading in use or re-entry after fork before exec. No safe
Rust call may need a special precaution to satisfy them. The C adapter
relies on all six promises.

r[rustout.rustabi]
An unrestricted `pub extern "Rust" fn` definition or inherent method requests a safe Rust entry under RFCs 0228, 0232 and 0234 in reverse, with the concrete result exception in `rustout.forget`.

```proverb
impl Buffer {
    pub extern "Rust" fn len(&self) -> usize { self.used }
}
```

This extends `trust.abi.export`. It emits `pub fn len(&self) -> usize`
without a C symbol or stable binary ABI. Apply the same restrictions on
proofs and logical arguments as for a named C entry. Permit Rust lifetimes
and runtime type parameters. Unmarked methods stay internal.

r[rustout.types]
Expose only types explicitly published as extern types or required by an approved public signature through a permitted dependency path.

For example, the receiver makes `Buffer` nameable. A dependency must
permit this path under its own visibility rules.

r[rustout.construct]
Safe Rust construction and mutation must preserve every invariant assumed by an entry.

Keep fields private unless the type is extern and those public fields
can safely be written. Hide an enum's variants behind a wrapper if
construction could forge a value. Check conversions, derives and mutable
views as well. For example, a private length must stay within its buffer.

r[rustout.generic]
A published generic function must work for every implementation and type its Rust bounds admit.

A trait needed as a public bound can cross only if each method, default
and associated item is safe to expose. A trait method requiring proof
cannot be public even on a sealed trait. Seal implementation if a law
requires checked implementors. Refuse if that cannot express the API.
For a callback with no permitted effects, an arbitrary Rust closure would
be too powerful. Check retained calls, other threads, reentrancy, drop,
`Send` and `Sync` under RFC 0234.

r[rustout.forget]
A concrete `!Discard` result of a `pub extern "C" fn` or `pub extern "Rust" fn` may reach safe Rust only if dropping it is valid and forgetting it can only leak its own storage.

For example, a builder that owns only counters and buffers can qualify
by value as well as in a box.

```proverb
pub extern "Rust" fn new(interval: usize) -> BlockBuilder {
    BlockBuilder { interval: interval, entries: 0 }
}
```

```rust
#[must_use]
pub fn new(interval: usize) -> BlockBuilder {
    BlockBuilder { interval, entries: 0 }
}
```

Check the original fields through scalars, closed records, tuples,
arrays and reviewed owning containers. Require a matched allocator.
Check every path that creates, moves, changes or ends that value.
Allow local operations and reviewed allocation and release. Reject
unknown effects, escaping loans, external rights, handles, global writes
or duties another proof needs. Include erased `gives`, callbacks and
replacements through `&mut`. A fieldless ticket that must clear a
registration fails. Keep a valid C entry returning such a ticket
C-only. Reject a requested Rust entry at its declaration.
Mark the function and generated result type
`#[must_use]`. A warning cannot prevent `mem::forget`.

This exception applies only to the concrete result. It grants no
`Type` implementation under `rust.generic.types`. A Rust caller can still
pass a builder to `id<T>`. Check that call with an opaque Rust value or
restrict the bound.

## Dependencies

r[rustout.crates]
The final Cargo resolution must match the Rust portion of `Proverb.lock` apart from replacing synthetic package nodes and their edges.

Translate it to `Cargo.lock`. Compare sources, versions, checksums,
aliases, features, path inputs and target conditions with `--locked`.
A consuming workspace ignores a dependency's lock. Validate the actual
resolution again there for the checked guarantee.

r[rustout.import]
Call each resolved Rust item directly through its Rust path without linking a bridge.

`use rust::memchr::memchr;` becomes `use memchr::memchr;`. Keep the
selected implementation, conversions, lifetimes, thread affinity and
async execution. Under RFC 0234 a converted `Option` in a signature
does not justify replacing one inside a generic argument. Verify sizes,
alignments, offsets and tags against the target.

r[rustout.library]
Select the least sufficient target library among `core`, `alloc` and `std` within the requested ceiling.

Report the first requirement for each increase. For example a core-only
library can export `id`. The optional C static library is a final link.
It may require `std` to supply a panic implementation. Account for that
separately and reject an unavailable or forbidden tier. A core library uses
`#![no_std]`. Alloc adds `extern crate alloc`. A library supplies neither
the final allocator nor a panic handler. Count target dependencies with
unknown requirements as std. Exclude host tools and test harnesses.
RFC 0249 governs permission to import Rust std in the source. An
implementation helper cannot authorize an import.

r[rustout.mapping]
Use a library mapping only when it preserves the source contract, including failure and ownership.

For example, `Vec::push` can return the original element on failure.
Try to reserve first. Check the allocator and observable capacity
before choosing Rust's vector. The [RFC table](../design/rfcs/0248-readable-rust.md#dependencies)
lists the candidate mappings.

r[rustout.native]
Each native import must resolve to the selected provider or an explicit final host requirement under `pkg.native.link`.

Use one Cargo provider per identity. Generate `links` and `build.rs`
when needed. Carry required headers, static archives with target and
digest, system names, link order and dynamic loading requirements.
A header supplies no implementation. Compile package C and C++ into
declared libraries first. C++ requires a C facade with no escaping
exception. The spike compiler lacks the accepted `headers` search.

## Operations and panics

r[rustout.operation]
Print the operation selected by elaboration or refuse emission if its meaning cannot be preserved.

`f.to_bits()` and `f as u64` are different operations. Match the
resolved typed tree exhaustively. Preserve evaluation order, drops,
borrows, constant values and distinct static cells. Use safe indexing
and preserve checked and wrapping arithmetic in every profile.

r[rustout.unsafe]
Unsafe code is confined to private, reviewed foreign and primitive adapters.

For example, a `Ptr` read needs a local `// SAFETY:` comment with
provenance, lifetime, alignment, initialization and aliasing evidence.
A `trusted` reason alone cannot supply an implementation. Use safe memory
operations and atomics with the required ordering where equivalent.
A rejected borrow or a proved index never justifies unsafe code.
Every unsafe operation and attribute needs a local safety justification.
For `no_mangle` name the reserved symbol and who checks uniqueness.

r[rustout.unwind]
Outside the guarded calls below, every generated production operation must have a checked reason it cannot unwind.

Use a closed list. Missing entries fail emission.

| Operation | Reason or required translation |
|---|---|
| Primitive comparison, bit conversion, wrapping addition | The selected primitive has no panic path |
| Safe indexing, checked integer operations | The checked bound or explicit branch excludes a panic in both profiles |
| Capacity growth | Reserve fallibly before inserting. Handle the error according to the source |
| Dynamic borrow or thread creation | Use a matching fallible operation, handle its error or refuse |
| Formatting, implicit calls and drops | Check all invoked code, including failure paths. Refuse unknown behavior |

r[rustout.abort]
A source abort, a failed production assertion and a failed `or_abort()` end the process without a Rust panic.

```rust
fn assert(ok: bool) {
    if !ok {
        std::process::abort();
    }
}

fn replace(x: &mut u32, ok: bool) {
    *x = 0;
    assert(ok);
    *x = 1;
}
```

On failure even `catch_unwind` cannot return and reveal the intermediate
zero. The helper requires `std`. Refuse a lower ceiling or a target
without std at this use. A panic strategy alone says nothing about a
custom panic handler.

r[rustout.panic]
A crate that calls a Rust crate or a caller-supplied closure or trait implementation rejects `panic = "unwind"` unless `cfg(test)` or the `unwinding-tests` feature is active.

Include indirect calls, calls on drop and source calls through `rust::std`.
This includes a `no_std` crate linked to an unwinding program. A helper
using only reviewed non-unwinding operations does not count as an import.
Apply the check to the shared implementation, including when it is
a dependency. No other crate gets this check.

```rust
#[cfg(all(panic = "unwind", not(any(test, feature = "unwinding-tests"))))]
compile_error!("Proverb requires panic = abort in the workspace root");
```

r[rustout.feature]
A guarded library enables `unwinding-tests` through a development dependency on itself.

```toml
[features]
unwinding-tests = []

[dev-dependencies]
generated = { path = ".", features = ["unwinding-tests"] }
```

A consumer's own tests need the same development edge to the guarded
library. Use resolver 3. The final workspace controls the profile.
A mixed build of tests and programs, `--all-features` or explicitly
selecting the feature can admit an unwinding program if its profile
allows it. Both profiles in a generated workspace specify abort.
Unsafe adapters must remain memory-safe even with the exception.

## Tests

r[rustout.tests]
Emit each selected unit test in its original module as a Rust `#[test]`.

Keep test-only modules under `#[cfg(test)]`. Keep examples as separate
targets. Do not treat fenced Proverb text as a Rust doc test.

r[rustout.test-selection]
Each Cargo test target must see exactly the source declarations selected for it under `test.integration`.

For example, an integration test can call `pub fn ordinary` while its
library's unit tests stay absent. Generate a test root that loads the
integration module and the normal library modules by path in the same
test binary. The Proverb checker determines access first. Do not publish
`ordinary`. Use a root per distinct selection, reusing the same files.
Where `cfg(test)` alone would also enable a dependency's tests, use a
root-local macro to include just the selected items. Disable Cargo's
automatic discovery for targets supplied explicitly. Keep production
feature checks separate. Refuse a selection that cannot be represented.

r[rustout.harness]
Run printed tests under Cargo's test harness, where cases in one binary share a process.

An abort can end the run before the next case. `test.isolation` still
applies to Proverb's own runner. Test code may use std even in a core
library. Convert a returned test result once under `test.termination`
and report a failure to Cargo.

r[rustout.hook]
Each generated test installs a shared hook that aborts on every panic except a marked failure of the test's own assertion.

```rust
#[cfg(test)]
use crate::testing::assert;

#[test]
fn areas() {
    crate::testing::strict();
    assert!(square(3).size() == 9);
}
```

Evaluate the condition before marking. Only on failure set a
thread-local bit immediately before raising the panic. Consume it
in the hook before reporting. Use a fixed message with no user formatting.
No check depends on a file name. The hook is a precaution. It cannot
justify any safety assumption. A replaced hook, `resume_unwind` or
a consumer's own tests can bypass it. In an unwinding test a caught
dependency panic could reveal `x == 0` if the dependency was called
between the two writes in `replace`.

r[rustout.cleanup]
Only mark a test assertion if failure can return to the harness without skipping any obligation under `test.cleanup`.

A live registration ticket, an invariant awaiting restoration or a
pending `using` exit requires the aborting assertion. If in doubt, abort.
After normal cleanup an ordinary assertion can be marked. This exception
to `ops.assert` applies only to Cargo tests. `rust.panic` still governs
the bridge. Generated tests call Rust directly and cannot promise to
contain unwinding when the hook is bypassed.

r[rustout.callback]
An assertion inside a callback, worker or production helper always uses the aborting form.

For example, emit `with_callback(|| assert(ok))`. A marked `assert!`
there could unwind across a partial write. Only direct assertions returning straight to the harness get the test
exception to `ops.assert`. A test function called as a helper must
use the aborting form on that path.
