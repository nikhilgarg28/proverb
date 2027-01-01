# 248. Proposed: Rust source output

[RFC 0248](../design/rfcs/0248-readable-rust.md) is a draft. Its four
recorded choices constrain these proposed rules. Nikhil's later direction
informs the refinements below. These remain open.

## Selection and source

r[rustout.command]
`proverb build pkg --emit rust -o dir` produces a Cargo workspace for the selected
packages, target and configuration. Repeat `-p` for libraries of one
workspace under `pkg.workspace.selection`.
Select one target configuration. The output directory must be absent or empty.
Use normal build checks, including core, entry and foreign checks. Stage the
whole tree, compile it with warnings denied on the fixed toolchain in dev
and release, and publish only on success. Allow a specific unused item
only for a reported reason, such as an internalized Proverb interface.
On failure name the original site, reason and remedy. Do not
change the destination. Requesting Rust output explicitly requires the
release's Rust toolchain even for a pure package. This is an opt-in
exception to `rust.toolchain`. Other builds are unchanged. Use edition
2024, record the validated compiler as the initial minimum, and disable
ambient formatting and build overrides in validation.

For example, point from the refused Rust loan to both source uses and
suggest shortening the borrow. For a missing target library, report
`this call to std::thread requires std for <target>. Choose a target with std or remove the call`.
List excluded inputs and erased declarations even on a successful print.

r[rustout.operation]
Each runtime operation has the meaning selected by elaboration. The printer
matches those operations exhaustively on the typed tree. An unknown operation,
lost evaluation effect, unsupported layout, different impl or loan refused by
rustc is an emission error. No unsafe fallback is allowed.

Keep arguments and drops in order. Use safe indexing. Distinguish
`f.to_bits()` from a numeric cast, and explicit wrapping from checked
arithmetic. Use ordinary arithmetic only with the corresponding proof or
an explicit check with matching failure semantics in every profile. Preserve
the chosen coercions, last uses, lifetimes, const promises, evaluated values
and distinct cells in made statics and repeated const blocks. Use qualified
calls when lookup would change. Require a reviewed implementation for each
executed trusted primitive. Keep unsafe operations inside private adapters
with a local `// SAFETY:` comment identifying the contract and checked facts.
For a pointer operation this includes provenance, lifetime, alignment,
initialization and aliasing. Use safe memory operations and atomics with
the selected ordering where equivalent. A `trusted` reason is evidence
to review, never a license to infer a Rust implementation.

r[rustout.modules]
One invocation emits one implementation crate and one thin crate per
selected library. Resolve the selected graph once. Generate each distinct
Proverb package instance once as a module in the implementation. Aliases
refer to the same module, type and storage. Two `mod` declarations using
the same file under `mod.path` still define separate items and statics.
Load the one emitted file twice in that case. Refuse if the two contexts
require different Rust text. Keep separate source target
scopes and validate each original dependency edge. Reject incompatible
target, feature or configuration requirements instead of silently unifying
them or duplicating a shared static. Unit and integration test configurations
remain separate builds as in `test.integration`.

The implementation crate is itself reachable. Only approved items can be
public there. Use private package modules and public modules of explicit
re-exports for the selected libraries. The thin crates contain only `pub use`
of these approved interfaces. Clients may name the same type through either
crate. A checked Proverb call between modules may use a `pub(crate)` function
after its proof and visibility checks. No public escape or unsafe call is
needed. Keep each Proverb integration test a separate checked root with
the normal library as a dependency. If a binary or integration root needs
private calls, place both checked modules in that target's implementation
with their separate configurations. Use an internal launcher. Reject a target if
that would require a new public entry or a second copy of a shared package.

Separate invocations create distinct nominal types and statics even with
identical source. Publishing thin crates separately shares identity only
when clients resolve exactly one compatible implementation crate instance.
Reject a promised shared identity if the final graph duplicates it.

Keep each selected physical `.prvb` as one `.rs` at its path relative to
its package. Preserve inline modules, item order, ordinary and doc comments
and usable names. Keep a proof-only file as comments. Disambiguate names
deterministically. Reject a file collision. Report name mappings and every
excluded target, erased item, hidden item and displaced comment by location.
Use the release's rustfmt, stable paths and fixed settings. Identical inputs
give identical text.

r[rustout.self]
For each file in the shared-language test corpus the emitted module is
byte-identical to the input, including comments and whitespace. Apply the
ordinary typed printer and formatter. No copying, post-comparison trimming
or ignored lines. Keep crate attributes, support declarations and guards
in a generated root outside these modules. The input is a complete library
module. Compile it unchanged as a Rust library, allowing unused private
items in this probe alone. After comparison, append a same-module caller
to a separate copy on each side. The compared bytes remain the exact
prefix. This lets a private `eval` run without changing its visibility.

The corpus uses rustfmt layout, private functions and types, no special
contracts, exports or setup, and operations with identical syntax
and semantics on the tested inputs. The issue lists the tested subset.
Each file must independently pass Proverb checking, compile as Rust, match
the emitted bytes and produce the same observations through C and Rust.
Identical text alone cannot establish equal semantics.

## What safe code can reach

r[rustout.public]
Only an unrestricted `pub extern fn` or the proposed `pub extern "Rust" fn`
can publish a free function to Rust. An ordinary `pub fn`, including one requiring
proof, becomes at most `pub(crate)` inside the implementation, even if
proof-free. Re-exports never widen eligibility. Check the original signature
before erasure. Diagnose an invalid external declaration at its source.
Never erase a requirement to make it callable.

Apply RFC 0115 to the C form, including `foreign.roots`, logical parameters,
type and callback restrictions. Retain its approved symbol and header,
including for a C-only entry. Generate the C ABI adapter in a private
module. Include its global exports in the C-facing final artifact only.
Do not inject unmangled names into an arbitrary Rust client's link.
Require a unique definition at final link. Reject collisions, including
interposition on a host runtime symbol. Keep the adapter inaccessible
through safe Rust paths. Use an unsafe
C entry where the caller owes a contract. Exporting the symbol does not
make the Rust item public. Where a safe projection exists, also expose a
normal Rust `pub fn` with the source name and Rust types. Report a C-only entry with the reason. An unsupported
required C adapter fails emission.

Both the safe projection and the proposed Rust-only entry extend
`trust.abi.foreign` as amended by RFC 0115. Allow Rust source clients
to use the checked functions, types and bounds below. Generic and trait
interfaces here make no C ABI promise. Keep `foreign.caller` and the
existing C definition rules for calls through C.

r[rustout.rights]
The Rust caller lends `&Rust` under `rust.rights`, exactly as when Rust
calls a program implementation under RFC 0234. A public Rust entry may
need any shared subset. Expand aliases and permission tuples under
`perm.tuple`. No proof, ghost input, sealed right, exclusive or owned root,
`Current` or `Suspend` is supplied. A C entry taking `Heap` by value may
keep it after return under `foreign.roots`. A shared loan cannot authorize
that. Such an entry remains C-only, as do entries requiring thread evidence
or other C caller promises that Rust cannot enforce. Do not broaden which
signatures are accepted in the C language form.

Preserve implicit `Alive`, `Live` and `Outlasts` requirements of `refs.alive`
with Rust lifetimes and bounds. Check every well-typed safe input, repeated
and concurrent calls, reentrancy, retained results, drops and forgetting.
Do not assume a Rust caller obeys the extra promises of `foreign.caller`.
Apply the test to function pointers, closures, methods, conversions,
constructors, variants, writable views, derives and auto traits too.
For example, a C callback with no root permissions cannot become an
unrestricted Rust callable. It could abort or access the operating system
despite the callback's checked signature. Keep that entry C-only unless
the Rust type enforces the callback restrictions.

r[rustout.rustabi]
**Open syntax.** `pub extern "Rust" fn` on a free definition or inherent method
requests a safe Rust entry and no C symbol. Apply the named-entry proof
and logical restrictions of RFC 0115 and `rustout.rights`. Runtime
type parameters and Rust lifetimes are allowed. This extends
`trust.abi.export` without changing the existing C form. Reject any
unsupported signature at the declaration, including a logical thread
parameter without Rust evidence. Emit an ordinary Rust function or
inherent method. This is a source API, with no stable binary ABI promise.

Apply the crossing types of RFCs 0228, 0232 and 0234 in reverse with
the same conversions, retention, lifetimes, generic bounds and ownership
checks. A generic function must be callable for every Rust instantiation
admitted by its Rust signature. Reject a required law that a caller can
violate. Do not rely on a hidden Proverb `Type` bound. For example, a
Rust caller can put a returned builder into `id<T>(x: T) -> T`. Check
the body with that opaque Rust value too. If it depends on a stronger
fact, enforce a closed bound in Rust or reject the export.
A runtime type is public if explicitly published as an extern type or
needed by an approved public signature, including a method receiver.
Provide a nameable path only with source visibility and dependency
authorization. Keep fields and constructors private except for checked
public fields of extern types and their checked construction paths.
Every value that safe Rust can construct must be valid at every entry.
Hide enum representation behind a wrapper if needed to prevent fabrication.

An unrestricted source `pub trait` needed by a published bound or
trait object may cross as a named interface only when
every callable method, default and associated item passes the check.
Sealing limits implementors, never callers. Admit Rust implementations
only where no additional laws, preconditions or result guarantees are
assumed. Otherwise restrict implementation to checked types if callers
can still use the interface safely. Reject an unrepresentable requested
interface. No unmarked inherent methods become public.
Trait implementations of existing Rust traits keep RFC 0234's separate
rules, including `rust.generic.implement.lifetimes`. A public trait
implementation cannot hide an individual method.

r[rustout.forget]
A `!Discard` result can cross a safe public boundary only through a
concrete safe projection of a C entry where forgetting
the result can only leak owned storage and ordinary Rust destruction
is valid. It does not grant `Type` or relax `rust.generic.types` for
`extern "Rust"` or a generic crossing. For the proposed exception mark the
returning function `#[must_use]`, also marking a generated nominal owner.
A warning is no enforcement.

Check every outward transfer, including an erased `gives` right, a
callback argument and a replacement through `&mut`. Apply the same
check to any destructor that another party could rely on, even where
Proverb supplies a `Discard` drop. A duty hidden behind a scalar return
type still disqualifies the entry.

A sufficient first check admits a closed set of private representations built
from plain scalars, arrays, tuples, closed records and reviewed owning boxes
and vectors with a matched allocator. Inspect original fields, including
erased parts, recursively at each instantiation. Exclude external permissions,
loans, unknown type parameters, raw or foreign handles, callbacks, shared
state and unreviewed drop code. Internal allocation rights of reviewed owners
can only end or leak with their own storage. Require the entire creation,
transfer, mutation and ending path to be closed over that storage. Check
transitive effects and contracts, including trusted operations. Start with a
closed list of field operations, local arithmetic, moves
and reviewed allocation and release primitives. Follow all reachable
constructors, methods and callers returning the value. Reject escapes
to a global or unreviewed operation, writes outside the owned tree,
outstanding obligations or external proof dependencies at the boundary.
Require an explicit checked summary for each exception. Unknown cases stay
ineligible for a safe Rust call. An explicitly requested Rust entry fails
at its declaration. A C entry keeps its C ABI. This changes no Proverb `Discard` judgement.

`Box<BlockBuilder>` holding three owned vectors and counters is a candidate.
A fieldless ticket whose release clears an outstanding registration fails even
when its Rust representation contains no pointer. `mem::forget`, safe cycles
and moving a value out of a box must all be harmless to other code.

## Dependencies

r[rustout.crates]
Rust calls use the resolved Rust declarations directly, preserving checked
conversions, types, traits, lifetimes, thread and drop restrictions, callback
retention and runtime requirements. Emit plain `use` imports and matching
Cargo dependencies. For RFC 0234 convert the signature positions it names,
never recursively substitute inside a generic argument. Preserve program
type identity there. Check target sizes and alignments, required offsets,
tags and validity with rustc against the checked layout. A Rust generic
bound cannot supply a Proverb law. Preserve the checked async executor,
thread affinity and completion behavior or refuse that call.

Publish no bridge dependency. Translate
the Cargo part of `Proverb.lock` to `Cargo.lock`, changing only synthetic
package nodes and their edges. Preserve resolved versions, sources, checksums,
aliases, selected features, target conditions and permitted path dependencies.
Include a machine-readable graph and validate it under `--locked` at
publication and at a new workspace boundary. Refuse a mismatch in the
validation step. A downstream Cargo build ignores a dependency's lock.
Require revalidation of the actual final resolution for the checked
guarantee. Do not rely on a particular dependency version for the memory
safety of a public interface under ordinary safe Cargo use.

The authorized option of pending RFC 0249 selects std for that package.
Do not infer source authorization from another dependency's requirements.

r[rustout.library]
Report the smallest sufficient tier per target and the first edge requiring
it. Honor an optional `--rust-library core|alloc|std` ceiling. A core library
uses `#![no_std]`. The alloc tier adds `extern crate alloc`. Include target
dependencies and support in the calculation, excluding host tools. Require
the actual target components. A final executable also needs an entry,
an appropriate panic runtime and, when required, a compatible allocator.
A library supplies no global allocator or panic handler.

Use a mapped type only after checking the conditions in the RFC's library
table, including failure behavior, ownership, layout and identity. Emit an
equivalent implementation or refuse. Report the adapter and evidence.
Treat a Rust dependency of unknown
requirements conservatively as std, or require a checked capability
declaration to target a smaller tier. A crate using only core may still
be linked into an unwinding host.
A higher tier in the test harness does not raise the library minimum.

r[rustout.native]
Generate private `unsafe extern "C"` declarations and audited calls from
the checked foreign interface. Carry over selected native providers and
headers, validate ABI and layout against the target and give each identity one
Cargo provider using `links` and `build.rs` as needed. Name system libraries.
Preserve exact package dynamic libraries and loading requirements. Include
permitted static archives with target and hash, preserving link order.
Apply `pkg.native.link` search and header order. A header alone names no
provider. Require any remaining host symbols at final link and list them for
library consumers. Preserve required C-facing exports under RFC 0115 in
separate ABI adapters or refuse. Report missing inputs. Use a C facade for
C++ with the appropriate runtime.
No exception may cross. Do not discover adjacent sources implicitly.
The driver at the spike revision refuses `headers` and source lists. Build
and name the archive explicitly for C and C++ sources today.

## Panic and tests

r[rustout.panic]
Only a generated crate calling a Rust crate or a caller-supplied closure or
trait implementation checks the target panic strategy. Count direct imports through `rust::std`
as Rust calls. Include indirect calls and calls on drop. Check the shared
implementation when any included body qualifies. A thin re-export needs
no second check. A guarded crate refuses a normal build with unwinding,
including a dependency build, regardless of profile, features or other
targets in the invocation. Set dev and release to abort for such roots.
A library's profiles cannot enforce the choice on its consumer. Put the
check in target code (`#[cfg(panic = "unwind")] compile_error!(...)`
for a guarded payload). Reject an unwinding host build of that code too.
Include callbacks, runtime adapters and worker threads in the audit.
No generated boundary catches a panic and continues.

The requirement that an abort ends the process applies in every tier.
A crate with none of these calls has no strategy guard. In particular
`ops.assert` cannot become a catchable Rust `assert!` in such a crate.
The handling of
panicking mappings in this case is an open blocker in the decision issue.

r[rustout.tests]
Plain `cargo test` runs the selected tests. Emit `#[cfg(test)]` for test-only
modules and `#[test]` on cases in place. Only test execution can receive
an unwind exception in a guarded crate. Test bodies retain file and module
scope. Select test-only code only in its own target. A single implementation
crate's `cfg(test)` must never enable tests in dependency modules. Emit
a target-specific module graph for each distinct test selection.
Keep integration tests
as separate roots with a normal library, examples as their own targets and
Rust doc tests distinct from fenced Proverb text. Validate production and
test graphs separately as in `test.integration`. Report the
selection and fail on a missing expected test, unexpected abort or failing
`Termination` report. Never expose a normal dispatcher or a feature that disables the
guard. The implementation of this boundary remains open.

Preserve `test.result`, `test.permissions`, `test.termination`, `test.report`, `test.cleanup`
and `test.isolation`. An in-file test may launch the checked body as a
child. Each selected case needs a fresh process, one report conversion,
a framed outcome and a successful exit to pass. Never infer success from
stdout. An ignored failed helper does not override the report. The spike's native unit test
only exercises discovery and computation.

r[rustout.hook]
In a generated test process, install an aborting panic hook before running
any checked body. Call one shared helper at the start of each generated
test, in the child that executes it. A hook in the parent cannot do this. Use std for this harness even for a core library.
Do not identify an assertion by a file name, line or message. Report a
failed test result through the normal result path. An actual panic
reaching the hook ends the process immediately, on any thread. A failed
Proverb `std::ops::assert` remains an abort under `ops.assert`.

For example, the only extra line in a test is `testing::strict();`.
A private helper uses `Once` to install a global hook which aborts
without calling the previous hook. An assertion panic in the same file
ends that process too. Continue with other selected cases in fresh
processes.

A hook is a best-effort test precaution. It cannot replace an aborting
production build or justify an unsafe operation. `resume_unwind` bypasses
it. Another hook can replace it. Test code outside this harness does not
install it. The mechanism for isolating cases and building dependencies
with plain Cargo while maintaining `rustout.panic` is still open.
