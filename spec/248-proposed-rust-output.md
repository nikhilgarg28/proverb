# 248. Rust source output

[RFC 0248](../design/rfcs/0248-readable-rust.md) · [Decision issue](../issues/readable-rust-output.md)

## The guarantee

r[rustout.safe]
Safe Rust outside the generated crates cannot break a property Proverb proved about them, except when a panic unwinds through generated code in the test configuration of `rustout.feature`. Memory safety has no exception.

For example, `open(); close(); close();` must preserve every fact
used by a later call. Check the whole reachable interface before
erasure, including hidden names, inferred types, callbacks and
concurrent calls. Refuse a requested safe interface that fails.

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
`bytes/src/lib.rs was edited. Save your changes and restore the file or choose another -o directory.`
An unchanged file keeps its timestamp, including the inventory itself.

r[rustout.inputs]
An unmanaged file may not join the generated build.

For example, refuse a newly added `bytes/build.rs` that Cargo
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
Emit one Cargo package per resolved Proverb package and one Rust crate per selected Proverb crate, including its dependencies.

Follow [`pkg.target` and `pkg.crate.own-library`](17-packages.md#manifests-and-crate-selection)
and [`org.targets`](19-configuration-and-tests.md#targets-and-configuration).
For example, a library, two binaries and an integration test in one
package give four targets under one `Cargo.toml`. Each binary and
integration test uses the library by name. A unit test belongs to its
crate. Keep any selected example as its own Cargo target. The current
`pkg.target` list has no separate example kind.

r[rustout.identity]
Within one link, all uses of one resolved library instance must share its types and statics.

```rust
let token: reader::Token = parser::parse(42);
let code = reader::read_token(token);
```

Both depend on the same library defining `Token`. Use one path locally.
Independent publications can share a Cargo package identity (name,
version and source) and compatible target build. Separate path copies
do not establish identity. Distinct versions can have different types
and statics. Refuse a split where the checked graph requires sharing.
Separate executables give no shared address guarantee.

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
Only an unrestricted `pub extern "C" fn` or `pub extern "Rust" fn` publishes a supported Rust function.

```proverb
pub fn ordinary(x: u32) -> u32 { x }
pub extern "C" fn read_code(x: u32) -> u32 { x }
```

`read_code` becomes `pub fn read_code`. Preserve [`mod.vis`](16-modules.md)
including `pub(crate)`. Keep `ordinary` at `pub(crate)` if used only
in this crate. A re-export cannot promote it to an external entry.

r[rustout.cross]
A proof-taking `pub fn` used by another crate must cross as `#[doc(hidden)] pub unsafe fn`, with the required fact documented at the entry and justified at each generated call.

```rust
/// # Safety
/// The caller must establish `i < bytes.len()`.
#[doc(hidden)]
pub unsafe fn at(bytes: &[u8], i: usize) -> u8 {
    bytes[i]
}
```

```rust
// SAFETY: the literal b"ab" has length 2 and 1 < 2.
let last = unsafe { bytes::at(b"ab", 1) };
```

A binary or integration test of `bytes` needs the same call as another
package's library. Only already accessible Proverb items qualify. Use
a local `// SAFETY:` comment for each call, including ones in the
defining crate. Preserve the obligation through inlining, function
pointers, closures, macros and trait dispatch. If a separately generated
library lacks the entry, require regeneration with that interface.

r[rustout.hidden]
A non-external `pub` item needed across crates may use `#[doc(hidden)] pub` without `unsafe` only if it passes every check for arbitrary safe Rust callers.

For example, `ordinary` can cross this way. Anyone can still call it.
For an erased ghost argument, sealed permission or restricted constructor,
use a hidden unsafe function only if its full precondition can be stated
and every generated call proves it. Otherwise refuse. Name types needed
only in hidden signatures through hidden public paths. Keep representation
private. Enforce the same checks on anything reachable through those paths.

r[rustout.signature]
Check an external declaration against the original signature before erasure and diagnose any invalid request at the declaration.

```proverb
pub extern "C" fn bad(i: u32) -> u32 needs(@(i < 5)) { i }
```

This is an error under `foreign.roots`. Hiding `bad` would lose a requested export.
An ordinary proof-taking function is valid inside its crate.

r[rustout.rights]
A safe Rust caller supplies only shared loans from `&Rust`. Generated code may satisfy a destructor's `&mut Malloc` locally under `fn.contract.ambient`.

```proverb
pub extern "C" fn shared() needs(&Heap, &Abort) {}
pub extern "C" fn retained() needs(Heap) {}
```

`shared` can cross. `retained` is C-only because `foreign.roots` gives
the call a new root that it can keep. A safe caller supplies no proof,
ghost argument, sealed right, exclusive loan of a root, `Current` or
`Suspend`. Express implicit loan evidence using Rust lifetimes and bounds.

r[rustout.symbol]
A generated crate exports its named C symbols from `--emit header` exactly when its own C export feature is enabled.

Use `c-api` for the library and distinct `c-api-bin-<name>` switches
for exporting binary targets. Cargo features belong to the package.
Test each switch only in its target. Leave them off by default and do
not forward them to dependencies. Ship that same header. In a private module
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
An unrestricted `pub extern "Rust" fn` definition or inherent method requests a safe Rust entry under RFCs 0228, 0232 and 0234 in reverse.

```proverb
impl Buffer {
    pub extern "Rust" fn len(&self) -> usize { self.used }
}
```

This extends `trust.abi.export`. It emits `pub fn len(&self) -> usize`
without a C symbol or stable binary ABI. Apply the same restrictions on
proofs and logical arguments as for a named C entry. Permit Rust lifetimes
and runtime type parameters. Apply the same cross-crate checks to unmarked methods.

r[rustout.types]
Expose only types explicitly published as extern types or required by an approved external or hidden signature through a permitted dependency path.

For example, the receiver makes `Buffer` nameable. A dependency must
permit this path under its own visibility rules.

r[rustout.construct]
Every safe way to construct, inspect or change a value must preserve the facts its users rely on.

Keep fields private unless the type is extern and arbitrary writes are
valid. For example, hide both length and storage if length must fit.
Check pattern matching, record updates, variant constructors, conversions,
derives and mutable views. Wrap an enum if exposing its variants would
allow forgery. Check even a type whose name the caller cannot write.
If a proof relies on an exact type or lifetime, block implicit coercions
that change it. For example, a stored type identifier must still match
after conversion. Use an invariant type parameter or refuse.

r[rustout.moves]
A safe interface must remain valid after every ownership operation its Rust types allow.

For example, two private, valid keys might fit different locks. Returning
`&mut Key` permits `mem::swap`, `replace` and sometimes `take`. If the
proof relates each key to a particular lock, offer no such view.
Even a pinned key can be replaced by `Pin::set`. A shared `&Cell<Key>`
allows a swap. Check moves, copies, clones, drops and leaks, including
through generic containers. Every suspended future must tolerate being
dropped or forgotten at that point.

r[rustout.threads]
Allow Rust to infer `Send` or `Sync` only where Proverb allows the corresponding transfer or shared access.

For example, a thread-local handle represented by an integer needs a
private marker such as `PhantomData<*mut ()>` to block both traits.
Check derived views and the fields actually captured by closures.
A closure capturing only the integer can lose the marker. Refuse
incompatible representations.

r[rustout.generic]
A safe generic entry must work for every implementation, callback and type its Rust bounds admit.

Seal law-bearing traits to checked implementations. Check blanket impls
and defaults too. A sealed trait still exposes its methods. Never expose
a proof-taking method as safe. For example, a safe implementation of
`ExactSizeIterator` can lie about its length. Check the result, require
a checked implementation or refuse. Check retained callbacks, drop and
re-entry under RFC 0234.

r[rustout.forget]
A signature that hands safe Rust a `!Discard` value at any depth, including through `&mut` or a callback, is an error for `extern "Rust"` and C-only for `extern "C"`.

For example, reject `Option<Ticket>` when `Ticket` is linear. Check
type arguments, captured values and every projection the caller can
obtain. A private field consumed by the enclosing type's checked
`Drop` stays internal only if Rust cannot extract it and forgetting
the enclosing value cannot invalidate a proved fact. Neither a private
name nor a destructor alone suffices. Report the path to the duty.

r[rustout.drop]
A result given to safe Rust must drop with at most shared parts of `&Rust` and ambient `Malloc`, give nothing and use no other allocator.

Check the instantiated drop, including elements, fields and all sides
of `Merged`. Apply the same test to hidden safe results, callbacks and
mutable outputs. A generated transfer that requires stronger guarantees
needs a hidden unsafe entry and a caller that checks the disposition.

[`values.drop.discard` and `mem.containers.drop`](49-proposed-drop-contracts.md)
distinguish conditional drop from linearity. `Box<u8, Malloc>` passes.
`Vec<u8, Arena<k, Malloc>>` fails even when a particular Proverb
caller could lend the arena. A drop giving back a permission fails too.
This check grants no [`Type`](234-proposed-generic-rust.md) implementation.

[`fn.contract.ambient`](90-proposed-allocators.md) and
[`mem.alloc.malloc`](139-proposed-named-allocators.md) allow a fresh
fieldless `Malloc` at each drop. Borrow that value exclusively. Never
reuse a live mutable loan. Two threads, or a callback and its caller,
may each have one. Their snapshots are equal under `perm.fungible.held`.
Neither loan proves exclusive access to the system heap. `heap.bytes`
requires the matching receipt and the whole allocation for release.

## Dependencies

r[rustout.crates]
The final Cargo resolution must match the Rust portion of `Proverb.lock` apart from replacing synthetic package nodes and their edges.

Translate it to `Cargo.lock`. Compare sources, versions, checksums,
aliases, features, path inputs and target conditions with `--locked`.
A consuming workspace ignores a dependency's lock. Validate the actual
resolution again there for the checked guarantee.

r[rustout.agreement]
No generated call may rely on a fact that a different build of its callee can invalidate.

For example, another client can enable a feature that changes a bound
from eight to four in the same library version. Guard the caller's
assumption in the consuming build.

```rust
const _: () = assert!(cursors::CAPACITY == 8, "changed contract");
```

Freeze or check every fact used by the proof, including changes to
code, types, impls, target, features and transitive assumptions. Check
the actual feature union, including test builds. A lockfile alone cannot
enforce this. Refuse when the consuming build cannot enforce agreement.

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

A C-allocated box can print as `MallocBox<T>` with private fields.
For example, on a target where C's `free` matches the allocation,
keep the pointer to the initialized value separately from the optional
allocation base.

```rust
impl<T> Drop for MallocBox<T> {
    fn drop(&mut self) {
        // SAFETY: this box uniquely owns one live, aligned T.
        unsafe { self.value.as_ptr().drop_in_place() }
        if let Some(base) = self.base {
            // SAFETY: original base from this C runtime, still owned here.
            unsafe { free(base.as_ptr()) }
        }
    }
}
```

For a synthetic empty allocation, `base` is `None`. Only construct
this wrapper after initialization. A consuming move must prevent a
second drop. Never build a Rust vector from a C buffer on
the strength of an address alone. If the mapping holds throughout the
value's lifetime, create and grow a Rust `Vec<T>` with its own allocator
and let its normal destructor run.

r[rustout.allocator]
Generated crates never set `#[global_allocator]`. The final Rust program chooses its allocator.

Rust rejects a second such declaration. Rust's ordinary `Vec`, `Box`
and `String` allocate and release through the selected allocator.
`MallocBox` uses C's `malloc` and matching `free` for its own storage.

r[rustout.copy-allocation]
Moving data between Rust global storage and C storage requires copying it into a fresh allocation of the destination kind.

For example, a program can select an allocator that returns a pointer
16 bytes past the start of a block. Its vector and a `MallocBox<u64>`
can coexist. Passing the vector's pointer to C's `free` is invalid.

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
Only reviewed foreign and primitive adapters and checked cross-crate obligations may use `unsafe`.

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
Apply the check per crate, including dependencies. Check generic
bodies where printed. A generated caller can rely on another generated
crate's checked boundary. No other crate gets this check.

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
demo = { path = ".", features = ["unwinding-tests"] }
```

A consumer's own tests need the same development edge to the guarded
library. Forward the test feature to guarded dependencies on test
paths, without enabling optional dependencies. Use resolver 3. The final workspace controls the profile.
A mixed build of tests and programs, `--all-features` or explicitly
selecting the feature can admit an unwinding program if its profile
allows it. Both profiles in a generated workspace specify abort.
The test configuration means `panic = "unwind"` together with `cfg(test)`
or the feature, even for a shipped executable. It does not exempt a
normal return, including a panic caught entirely inside a dependency.

r[rustout.unwind-safety]
Every safe call must remain memory-safe during unwinding, during cleanup and on every later use of the affected state.

Print ordinary calls. For example, in a build admitted by the test
exception a caller can use `catch_unwind` around

```rust
fn replace(x: &mut u32, f: impl FnOnce()) {
    *x = 0;
    f();
    *x = 1;
}
```

If `f` resumes an unwind, the caller can see zero. This loss of a
proved fact is allowed only on that exceptional path. It must never
permit an uninitialized read, invalid pointer use or double free.
Check destructors, foreign adapters and later hidden unsafe calls
without relying on facts an unwind can destroy. Restore or recheck
facts needed for safety, or refuse emission. A hook cannot prove them.

r[rustout.reentry]
At every point where outside code can run, every fact it can observe or change must already be protected.

A panic hook, a destructor or a concurrent reader may run before abort.
Protect observers before the panic even under `panic = "abort"`.
For example, a zero held only through an exclusive loan can be inaccessible.
A public getter into a temporarily zeroed global would break the proof
even if the process then aborts. Restore the invariant before the call, exclude
observation and re-entry, or refuse. A dependency may catch its own
panic. Rely only on what its checked contract promises on return.

## Tests

r[rustout.tests]
Emit each selected unit test in its original module as a Rust `#[test]`.

Keep test-only modules under `#[cfg(test)]`. Keep examples as separate
targets. Do not treat fenced Proverb text as a Rust doc test.

r[rustout.test-selection]
Each Cargo test target must see exactly the source declarations selected for it under `test.integration`.

An integration test compiles as its own crate. Link the normal library
with its unit tests disabled, using the test graph's feature union.
Call `demo::ordinary()` through the hidden safe path or `bytes::at`
through the checked unsafe path. A `pub(crate)` helper is inaccessible.
Disable automatic discovery of explicitly supplied targets. Refuse
a selection Cargo cannot represent.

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
a consumer's own tests can bypass it. Memory safety still applies in all three cases.

r[rustout.cleanup]
Only mark a test assertion if failure can return to the harness without skipping any obligation under `test.cleanup`.

A live registration ticket, an invariant awaiting restoration or a
pending `using` exit requires the aborting assertion. If in doubt, abort.
After normal cleanup an ordinary assertion can be marked. This exception
to `ops.assert` applies only to Cargo tests. `rust.panic` still governs
the bridge. Only a clean test failure gets the hook's exemption.

r[rustout.callback]
An assertion inside a callback, worker or production helper always uses the aborting form.

For example, emit `with_callback(|| assert(ok))`. A marked `assert!`
there could unwind across a partial write. Only direct assertions returning straight to the harness get the test
exception to `ops.assert`. A test function called as a helper must
use the aborting form on that path.
