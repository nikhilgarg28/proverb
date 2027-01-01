# 248. Proposed: Rust source output

[RFC 0248](../design/rfcs/0248-readable-rust.md) is a draft. Its four
recorded choices constrain these proposed rules. Other details are open.

## Selection and source

r[rustout.command]
`proverb build pkg --emit rust -o dir` produces a Cargo package for the selected
root, target and configuration. The output directory must be absent or empty.
Use normal build checks, including core, entry and foreign checks. Stage the
whole tree, compile it with the fixed toolchain in dev and release, and publish
only on success. On failure name the original site, reason and remedy. Do not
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
One selected root and its Proverb dependencies form one Rust crate.
Resolve each selected target separately, including the normal library edge
of a binary or integration test. A checked Proverb client can call the
private Rust translation of a proof-taking function from its own root's
module copy, after the source visibility and proof checks. A handwritten
Rust client has only the public Rust interface.
A dependency has one private module tree per resolved identity, even through
two aliases. Keep every selected physical `.prvb` as one `.rs` at its path
relative to its package, preserving inline modules. A collision that would
merge two files is an error.

Keep item order, ordinary and doc comments and usable names. Keep a
proof-only file as comments. Use stable disambiguation for Rust names.
Include a report mapping names and accounting for each excluded target,
erased item, hidden export and displaced comment by source location.
Format with the release's rustfmt, stable paths and fixed settings. Identical
inputs give identical text. Separately generated roots define distinct nominal
types even for a common dependency. Do not promise interchange or one shared
static across roots. Use a common root when identity matters.

## What safe code can reach

r[rustout.public]
A source-public function requiring a proof is `pub(crate)`. A source-public
function needing only roots allowed by `foreign.roots` with `&` or by value
is public if its remaining interface is safe. First check the implicit
`Alive`, `Live` and `Outlasts` requirements of `refs.alive` against the
Rust signature. Discharge them only where Rust lifetimes and bounds
enforce them. Expand aliases and tuples (`perm.tuple`), so `&Rust` is a
shared borrow of each root. Count each root at most once as in RFC 0115. Grant a shared root for the call
or a fresh owned root per call. State the authorized effects in its docs,
including those possible after return for an owned root. No safe caller
supplies a proof, ghost, sealed permission, root by `&mut`, `Current`,
`Suspend`, or evidence of a law.

Classify original signatures before erasure. A Rust caller can use all
type-correct inputs, repeat calls concurrently, retain results and forget
values. Enforce lifetime, ownership, thread and reentrancy restrictions
in Rust or hide the entry. A root grants no access to an exclusive object
and extends no lifetime. An ordinary checked call still passes the required
rights. In particular an owned `Spawn` may support a background task,
but the caller’s storage must still outlive any worker use. An owned `Globals`
permits global access, never a promise that callers are serialized.
Keep approved C symbols and their caller promises separate.

Apply this check to fields, constructors, variants, conversions, writable
views, pointers to functions, closures, impls, derives, auto traits and
re-exports. Hide a trait whose methods cannot be called freely. Sealing
alone only limits implementations. Do not let arbitrary Rust implementations
supply laws. Keep the implementation private or specialize for checked types.
Provide a public path for each nameable public signature type, including
approved dependency re-exports. Refuse unavoidable leaks. Check nested
and inferred results too.

r[rustout.forget]
A `!Discard` result is hidden unless forgetting it can only leak owned storage
and ordinary Rust destruction is valid. For the proposed exception mark the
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
private. This changes no Proverb `Discard` judgement.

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
as Rust calls. Include indirect calls and calls on drop. Such a crate refuses a normal build with unwinding,
including a dependency build, regardless of profile, features or other
targets in the invocation. Set dev and release to abort for such roots.
A library's profiles cannot enforce the choice on its consumer. Put the
check in target code (`#[cfg(panic = "unwind")] compile_error!(...)`
for a guarded payload). Reject an unwinding host build of that code too.
Include callbacks, runtime adapters and worker threads in the audit.
No generated boundary catches a panic and continues.

The requirement that an abort ends the process applies in every tier.
A crate with none of these calls has no strategy guard. The handling of
panicking mappings in this case is an open blocker in the decision issue.

r[rustout.tests]
Plain `cargo test` runs the selected tests. Emit `#[cfg(test)]` for test-only
modules and `#[test]` on cases in place. Only test execution can receive
an unwind exception in a guarded crate. Test bodies retain file and module
scope. Select test-only code only in its own target. Keep integration tests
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
