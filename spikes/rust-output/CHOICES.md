# Questions for Nikhil before RFC 0248

This is the initial report, before the four decisions and [further tests](FOLLOWUP.md).
These are recommendations for discussion in descending order of impact.
The examples describe possible output. The [trial](README.md) implements
only a subset. No new rule or trust is in force.

| Open choice | Recommendation | Main cost |
|---|---|---|
| 1. What to print from | Typed source with checked lowering for each operation | Track correspondence |
| 2. Safe public API | Hide anything needing more than Rust types guarantee | Fewer public items |
| 3. Package graph | Private Proverb modules per root | Independent composition needs checks |
| 4. Panic and tests | Guard every payload, run tests as children | Extra processes and all-target diagnostics |
| 5. Runtime | Derive core, alloc or std with an optional ceiling | Check target dependency closure |
| 6. Proverb std | Map exact matches, adapt the rest | Audit contracts and allocation |
| 7. Rust crates | Preserve resolved Cargo graph and call directly | Conversions still need checking |
| 8. Unsafe | Private audited sites only | Some accepted programs can't be printed |
| 9. Native inputs | Publish one complete link plan | Target-specific artifacts |
| 10. Files and command | Checked, deterministic Cargo tree and report | Requires pinned tools |

## 1. Which facts decide what runs?

**Recommend the typed tree for shape and checked lowering for meaning.**
Keep source identities through elaboration and erasure. Run the same
package, configuration, core, entry and foreign checks as a build. Require
each executable operation or group to account for its checked lowering,
including inputs in evaluation order, moves, places, copies, drops,
control flow, selected implementation, lifetime adjustments, width and
overflow mode. Require an erasure reason for everything else, including
fields and apparent arguments with effects. A missing or conflicting
correspondence stops emission at the source. Never reconstruct a semantic
choice from a spelling.

```rust
let f = f64::from_bits(b);
f.to_bits()                       // FloatBitConversion
// f as u64                       // a different computation, also well typed
```

The [typed printer](src/code.rs) has to interpret a broad `Cast`.
[Erasure](../../compiler/crates/erase/src/chapter13/body.rs) already
knows `FloatBits`. Use that distinction in an exhaustive emission plan
and check the resulting Rust operation independently. Keep bit patterns
for NaNs and negative zero. Always test a bit cast and a numeric cast
next to one another. [The damaged output](README.md#what-ran) compiled
cleanly and failed the behavioral test. Also compare against execution
of the checked program, including branches, drops, overflow and aliasing.
A snapshot and a successful rustc run alone would miss this error.

The typed tree alone preserves source but makes the printer a second
unchecked implementation of lowering. Runtime IR alone shares more with
C, but reconstructing lifetimes, generic bodies, patterns, method syntax
and loops from specialized operations loses information. The combined
approach costs a correspondence check. Keep it per declaration, with
local source coordinates, and check generic bodies before specialization
as well as each reachable instance. If only instances are justified,
emit those privately or diagnose the unsupported generic export.

Reuse [source_print](../../compiler/crates/source_print/src/lib.rs)
for documentation, comment positions, path parts and collision handling.
Share declaration identities, module provenance, checked entries,
layout data, foreign checks and native inputs. C's expression folding,
ASCII file allocation, pointer representation and labels stay C-specific.
Rust needs a borrow-aware expression printer. Share new comment and
source-order data with C without changing the C ABI.

## 2. What can an arbitrary safe Rust caller reach?

**Recommend a closed implementation with a checked safe surface.** Start
from original signatures and reachable operations before erasure. Publish
a source-public item as safe only if *every* well-typed safe use meets its
entry requirements and everything it exposes stays valid. Keep other
runtime items private or `pub(crate)` and say why in the report.

```rust
pub(crate) fn at(bytes: &[u8], i: usize) -> u8 { bytes[i] }
pub fn byte(bytes: &[u8], i: usize) -> Option<u8> { bytes.get(i).copied() }
```

* No safe public function for `needs(@…)`, a proof, ghost input or permission
  in either parameter list. A caller can't satisfy a hidden precondition
  by reading a doc comment. Keep even `&Heap` and `&Abort` internal by
  default. Erasing a runtime parameter doesn't confer a right. An optional
  narrow policy could admit separate entry wrappers for repeatably
  borrowable ambient rights at documented process cost. It would need a
  rule for who grants them, reentrancy and threads. Never synthesize an
  exclusive, by-value, thread-bound or generative right.
* A source wrapper with no hidden obligations handles bad input itself,
  e.g. `byte(b"", usize::MAX) == None`. No invented checks, default
  results or promises of totality. Safe callers can repeat, interleave,
  pass arbitrary values and retain, forget or drop results. Do not export
  `fn open() -> Ticket` if `Ticket` is `!Discard`. Neither `#[must_use]`
  nor `Drop` prevents `mem::forget`. Apply this recursively to fields,
  references, returned closures and containers. Erased proof results
  may be docs only if losing them creates no obligation.
* For `Percent { n: u8, /* proof n <= 100 */ }` hide the field,
  constructor, writable views and unchecked variants. Consider
  `Default`, `Clone`, conversions, `DerefMut`, `Send`, `Sync`, pinning,
  destructors, associated types and private types returned by public APIs.
  A private field alone doesn't stop a public method violating the invariant.
* A public trait's methods are public. Sealing stops outside implementations,
  **not calls**. Keep a trait with restricted methods private. For
  `fn sort<T: Order>(…)` whose proof uses a law, a foreign Rust `impl Order`
  supplies no proof. Keep it internal, specialize for checked types or
  expose a closed, independently justified set. Include blanket impls,
  callbacks, function pointers, re-exports and trait implementations on
  externally nameable types in the reachability check. Refuse any unavoidable
  leak. RFC 0234's approved Rust-facing methods and closures have their own
  gateway, including the rights lent by Rust.
* Keep C ABI entries separate. Preserve only approved symbols and promises
  through explicit C adapters. Calling an exported C function with arbitrary
  pointers from safe Rust must be impossible. [The C test](C.md#who-can-call-what)
  shows why even a proof-free C signature isn't enough.

An explicit opt-in `pub unsafe fn` with a `# Safety` section could make
some obligations callable across crates. It shifts verification to people
who may have no way to express the proof, and a logical law isn't always
a Rust memory-safety precondition. Omitting items simplifies the surface
but loses readable code and breaks generated callers. Either alternative
must list each change. Only generated, checked code belongs inside the
private boundary, including test code. Editing or adding Rust inside it
ends the assurance.

## 3. Where do package boundaries go?

**Recommend one generated crate per selected root target, with each
Proverb dependency once as a private module tree.** Preserve file
hierarchy below a stable package identifier, share one module for diamond
dependencies and keep renames in `use`. Distinguish equal names at
different versions. Avoid multiple copies of process state or types in
one linked program.

```rust
#[path = "shapes/lib.rs"] mod shapes;
use crate::shapes::{Area, square}; // square remains pub(crate)
```

Separate Cargo crates mirror independent publishing and incremental builds,
but another crate cannot call `pub(crate)`. A public hidden module leaks
its contents. A public unsafe interface or explicit checked wrappers
would be needed. Combining packages risks orphan-rule changes, conflicting
impls, lost type identity and duplicate globals across independently
generated roots. Check coherence and visibility again. Resolve shared roots
together or refuse compositions that require distinct owners of the same
identity. A library and its independent example may share a public API
without sharing internals. Mixed hand-written modules are later work.

## 4. What enforces process abort, including tests?

**Recommend an unconditional target guard, both abort profiles, and
out-of-process tests.** Apply even to `no_std` libraries. Nothing in
this choice grants a future unwind scope.

```rust
#[cfg(panic = "unwind")]
compile_error!("Set panic = 'abort' in the workspace root. Run the separate test harness.");
```

Use a separate std test workspace with `#[cfg(test)]` and `#[test]` proxies
launching checked aborting children. No test feature that relaxes the
guard. Build children under a locked normal profile, verify status and
test identity, distinguish assertion failure, signal, timeout and a test
that didn't run. Make a failure in any child fail the suite. Keep user
test selection, ignored tests and integration boundaries. A test-only
child can call a private test in its original module. Never leave a test
dispatcher in a distributed executable.

The cost is extra processes and a deliberate diagnostic from ordinary
`cargo test` or all-target checks when they try to compile a guarded
dependency for unwind. Point the user to the test workspace and payload-only
checks. A joint workspace can improve the standalone binary experience,
but fails with guarded dependencies. A `cfg(test)` exception admits
broken state and misses dependencies. Profile settings alone lose to the
consumer. A hook or outer catch misses cases in [the trials](RUST.md).
Guard the generated targets, verify target dependency settings, and
require a compatible final panic handler and foreign boundary. Host
build scripts and proc macros run separately. This is a build guarantee
for the specified toolchain and inputs, not a way to constrain an
arbitrary downstream linker.

## 5. How much of Rust ships?

**Recommend deriving the least sufficient library tier per target, with
an optional user ceiling.** Record the tier and first requiring edge
in the output report. Include target features, runtime helpers and
transitive Rust dependencies. A new requirement changes that report and
fails a tighter ceiling before publication.

```rust
#![no_std]                 // core
extern crate alloc;        // add for a fallible vector
use alloc::vec::Vec;
// A hosted thread entry instead needs std.
```

Do not copy Rust's sysroot into the package. The selected toolchain
provides core, alloc and std. A core library needs no global allocator.
An alloc library needs a compatible allocator in the final program.
An executable needs an entry and a proven abort implementation too.
Use std for a hosted launcher unless a checked smaller runtime exists.
The std test runner doesn't raise the library's tier. Reject an unknown
dependency requirement under a strict ceiling. Otherwise report it as
requiring std until checked. See [the probes and target error](RUST.md)
and [native measurements](C.md#what-a-rust-call-costs-today).

**Dependency on pending RFC 0249.** Use its package eligibility and native
selection unchanged. In the generated target, the authorized manifest
option selects std for that package, without a Cargo dependency named
`std`. An authorized `use rust::std::thread` becomes `use std::thread`.
Leave authorization errors to 0249 before printing. A transitive std
requirement or a hosted launcher cannot grant access to another package.
This base has `rust::rust_std` with a listed crate. No option name or
standalone option behavior was tried here.

Always using std is simpler and excludes core-only targets. A required
manual tier duplicates dependency knowledge and easily goes stale.
Inferring a tier from imports alone missed a transitive std dependency.
The native build and the generated crate have different costs. The
former needn't acquire a Rust runtime merely because a Rust printer exists.

## 6. How is Proverb's std represented?

**Recommend a small reviewed map plus versioned support for differences.**
Print ordinary library bodies where the contracts require them. Do not
translate all of std or equate two types by name. Keep the distinction
between Proverb and Rust types whenever identity, layout, traits,
specialization, pinning, proofs or a foreign call can observe it.

```rust
if v.try_reserve(1).is_err() { return Err(x); }
v.push(x);
Ok(())
```

`Option` and `Result` may use their familiar Rust forms where conversion,
layout and identity agree. Use `Vec<T, A>` and `Box<T, A>` only with
a verified allocator correspondence. Preserve allocator state, allocation
and deallocation pairing, capacity and growth where observable, failure
results, zero-sized elements and destruction. A private adapter or generated
implementation may be necessary even for `Malloc`. Don't substitute the
host global allocator just because it's available. [The failure trial](RUST.md#allocation-failure)
shows why plain `push` is wrong for a recoverable failure. Even
`.or_abort()` can fold only after checking failure and drop behavior.
Reject unsupported fallible boxing or allocator operations at the call.

Plain aliases are smallest but can change semantics. Printing all of std
duplicates the runtime, still needs primitives and complicates direct
Rust calls. A compiler-maintained mapping should identify exact declarations,
representations, preconditions and effects. Have the compiler check the
signatures and layouts per target, compare execution and injected failures
against Proverb, and require review of each contract as trusted code.
Rust type checking cannot verify the contract.

## 7. How should external Rust crates cross?

**Recommend direct calls using structured data from the existing Rust
analysis.** Keep the checked item, crate identity, actual type arguments,
bounds, conversion and lifetime plan. Emit `use memchr::memchr;` and
`memchr(12, &bytes[..])` with [the original dependency requirement](samples/words/Cargo.toml).
No runtime bridge or shim text reader in the delivered Rust.

Move the Cargo resolution in `Proverb.lock` into `Cargo.lock`, rewriting
synthetic local roots and edges only. Copy permitted path sources with
relative paths. Preserve renames, sources, checksums, exact versions,
features, default-feature choices, target conditions and resolver. Check
the resolved graph as well as `--locked`, since a lock alone doesn't freeze
features. In the example `memchr = "2"` stayed at 2.8.4. Refuse a conflict,
missing locked source or changed feature graph. Downstream workspaces can
replace a library lock. Revalidate at the final build or label the result
outside the checked configuration. Pinning every direct version still
leaves transitive choices. Re-resolving loses reproducibility.

Design against [0228](../../spec/228-proposed-rust-crates.md),
[0232](../../spec/232-proposed-more-rust-functions.md) and
[0234](../../spec/234-proposed-generic-rust.md) together.
A direct call can need adapters for copied arrays and references, wide
integers, never results, nested conversions, Rust-chosen type parameters,
Rust traits distinct from Proverb's, and same-byte generic values.
Respect `Type` exclusions, `Any` and identity, lifetimes, opaque cells,
`Send` plus `Sync`, thread affinity, drop rights, retained closures and
callbacks. Preserve waiting, cancellation and the single Tokio runtime
where required. Refuse an unsupported adapter instead of guessing.
Keeping the C bridge would reuse conversions at the cost of hidden ABI
and runtime work. Here only two straightforward free functions were
printed. The base still used `rust::Rust` in the callback trial and
didn't exercise the accepted generic surface.

## 8. How much unsafe code is acceptable?

**Recommend safe ordinary Rust, with narrow audited primitive and ABI
adapters.** Keep `bytes[i]`, safe slicing, `mem::replace` and safe
atomics when their contracts match. No `get_unchecked` for a proved
bound. An unnecessary check is a possible performance cost. Removing
it converts mistranslation into possible undefined behavior.

```rust
// SAFETY: answer.h declares a no-argument function returning uint32_t.
// The trusted declaration says it only returns a number.
unsafe { ffi::native_answer() }
```

Keep raw declarations and each unsafe operation private and local.
Cite the original trusted declaration, exact ABI, ownership, alignment,
initialization, provenance, aliasing, lifetime, retention, thread and
no-unwind facts applicable at the call. A `trusted` label supplies
neither an implementation nor blanket permission. Use checked bodies
where present. Require a reviewed binding for a bodyless trusted primitive.
Keep `Ptr` raw or opaque until the permission for a particular access
has been accounted for. No generic transmute, invented reference lifetime
or unchecked move. Use safe Rust memory functions where equivalent.
Preserve atomic order, width, layout, target support and Proverb's
additional ordering barriers. Reject an unimplemented case. Banning
all unsafe would lose C and low-level memory. A broad unsafe fallback
would make every borrow mismatch a trust decision.

Use explicit `wrapping_add` for wrapping operations. For checked operations
use e.g. `a.checked_add(b).expect("addition overflow")` under the abort
policy, or `+` only if the checked range and operands match exactly.
Preserve division, signed minimum, shift and cast rules. Never depend
on a consuming workspace's release overflow flags.

* [0227](../../design/rfcs/0227-references-with-lifetimes.md) and
  [0229](../../design/rfcs/0229-deref-as-in-rust.md) mean real `&'a mut T`,
  last uses, reborrows and checked deref chains. This base still has
  place modes and `Ref`. Print explicit reborrows or qualified calls
  where inference could differ. If rustc refuses, use a verified safe
  rewrite or stop at both loans with the Rust diagnostic mapped back.
* [0243](../../design/rfcs/0243-const-fn.md) is accepted and in progress.
  Use the checked literal for an evaluated constant. Match the evaluator
  for made statics and `[const { Gate::new() }; N]`, preserving distinct
  cells. Emit `const fn` where Rust can express the promise. Do not
  silently weaken a public const interface.
* The blanket-impl proposal on `origin/codex-blanket-impls` was draft
  0244 when inspected and absent from this base. Carry the selected
  implementation and check header overlap and Rust coherence. Use
  `<T as Trait>::method(x)` if needed. Refuse a conflict, never let a
  different impl win because the program happens to type-check.

## 9. How do native inputs travel?

**Recommend the same checked link plan as [C](C.md#independent-fixes-to-consider).**
Use private `unsafe extern "C"` blocks, narrow wrappers and separate
approved C exports. Include package headers and compile target prototype
and layout assertions. Keep system headers as named prerequisites.
Resolve package-relative `search` and compare providers before invoking
Cargo. Give each native identity one provider, using a small sys crate
with `links` and `build.rs` per identity where needed.

```rust
println!("cargo::rustc-link-lib=static=answer");
println!("cargo::rerun-if-changed=libanswer.a");
```

For system dynamic libraries emit the named linkage. For a selected
package dynamic library, preserve the exact provider and loader
requirements. For static libraries copy target-matched archives where
allowed, preserve order and search paths without accidentally selecting
a namesake. Verify target and hash or diagnose the external prerequisite.
Use a C ABI facade for C++ with its runtime and no exceptions crossing.
There is no source-list key on this base. Do not glob `.c` or `.cc`.
If such a form is approved, copy listed sources and headers and compile
them for the target with the specified language, flags and rebuild inputs.
A bare `extern` block is simpler but strands the consumer.
The spike copied [one archive and header](output.py) and built C++
test doubles separately.

## 10. What does the user get?

**Recommend `proverb build pkg --emit rust -o out/rust`**, by default
under the package's target directory, with the normal target, selection,
offline and lock rules. A standalone printer is easier to prototype but
can check a different program. Stage a fresh tree and publish atomically
only after validating it. Never overwrite unrelated files. A refusal
should name the source, what can't be preserved and what to do, e.g.

```text
src/map.prvb:18 — push must return the element on allocation failure.
No checked Rust adapter exists for Arena. Use a supported allocator or
build this target with an existing backend. No files were published.
```

* One `.rs` per selected physical `.prvb` with the same path below its
  package and the same inline modules, item order, names, doc and ordinary
  comments. Preserve proof-only files as comments. Attach comments on
  erased code to its place without promoting them to another item's docs.
  Keep Proverb snippets out of Rust doctests. Use raw identifiers where
  possible and stable suffixes for collisions. Diagnose file collisions
  that would lose the hierarchy. List every rename, erased item, hidden
  export, adapter, support file, target exclusion and unmet prerequisite.
* Keep test bodies in corresponding files of the checked test target.
  Preserve integration tests and examples as separate targets with
  their actual visibility and dependency sets. Emit the proxy harness
  beside the payload. Test-only sources and dev dependencies stay out of
  normal builds. A proof-only test still needs its check and a recorded
  outcome. No unconditional passing stub.
* Edition 2024, minimum 1.101 for this trial. Use the [fixed toolchain of
  the Proverb release](../../design/decisions/proverb-fixes-the-rust-version.md)
  for verified builds and its rustfmt with explicit configuration, no
  ambient config. Preserve order, normalize paths and newlines, exclude
  clocks and absolute paths, compare two clean emissions. Exact compiler,
  target, dependencies and flags matter even if newer Rust compiles.
  Hand-formatting avoids a tool but increases printer complexity.

## Trust to record if approved

Extend [TRUST.md](../../design/TRUST.md) for `trusted.backend` and
`trusted.erasure` to include source correspondence, coverage, export
closure, Rust representation and lowering, support mappings, target
build inputs, the panic policy, rustc and the linker. Reuse the applicable
checks and assumptions of `trusted.evaluator`, `trusted.reference-check`,
`trusted.roots`, `trusted.atomics` and `trusted.rust-bridge` as amended
by the accepted RFCs. Direct Rust removes a C conversion only when
there is no conversion left to justify. Keep `assumed.rust-crates`,
`assumed.c-contracts`, `assumed.c-headers`, `assumed.foreign-callers` and
`assumed.target` scoped to actual use. A safe Rust caller owes only what
Rust enforces.

List each unsafe site, assumption, adapter and evidence level in the
trust report. Record hashes of the final formatted sources, target
and checked dependency graph. Edits or a new workspace require renewed
validation. Tests find counterexamples, they don't establish equivalence.
No decision here would reverse the process-abort, fixed-toolchain,
reference, const or foreign-boundary decisions. A bypass for tests, a
law supplied by arbitrary Rust or an ABI change would need separate
approval.
