# RFC 0006: Code organization, packages, configuration and tests

- **Status:** proposed
- **Issue:** issues/code-organization.md
- **Supersedes:** none

## Summary

Use explicit modules, descendant privacy and distinct package/crate identities.
Add registry-free packages, crate-specific public/private dependencies, whole-
declaration cfg, and ordinary tests with a return-value protocol and isolated
processes. Keep the incremental edit/run workflow fine-grained.
A module remains separately compilable; items remain independently checked
and cached inside it. File layout does not make a crate a body-compilation unit.

The owner requested this direction. This RFC makes the exact rules reviewable;
it is not an implementation or a claim that the examples compile. It revises
the directory-module/file-private choices in chapter 16 and name-binding,
crate ownership for implementations, and the file boundary for logic opacity.
Existing decided fixtures remain unchanged until an explicitly authorized
migration reconciles them. The staged rules describe the proposed replacement.

The agreed Scope::Needs extension is included below for one-record traceability.
Its normative patch and boundary examples are a separate stacked PR, without
a second RFC. It does not make the whole testing proposal accepted, and the
module/testing proposal can be reviewed without merging that scope patch.


This record consolidates the package/manifest design from
[PR #36](https://github.com/nikhilgarg28/proverb/pull/36) and the proposed public/private
dependency design from [RFC 0001 / PR #43](https://github.com/nikhilgarg28/proverb/pull/43).
The original branch records and review history are preserved there. RFC 0001
was never accepted; this is a consolidation of proposals, not a claim of formal
supersession of an accepted numbered RFC. Its six rule identifiers are retained,
with crate-based edges, module opacity and re-exports replacing its old assumptions.
The earlier package record's authority-based identity and lock policies are
retained; its one-crate package and directory-module organization are replaced
by the owner's newer direction. The consolidated RFC remains proposed.

## Motivation

A small unit test should live beside its implementation without exporting
internals, repeating cfg on every helper, inventing a testing-only assertion
language or rebuilding an entire crate after editing one test:

```proverb
fn answer() -> u32 { 42u32 }

#[cfg(test)]
mod tests {
    use std::test::{TestResult, expect_eq};

    #[test]
    fn answer_is_42() -> TestResult {
        expect_eq(&super::answer(), &42u32, "answer changed")?;
        Ok(())
    }
}
```

Moving the child module to `tests.prvb` and replacing its body with `mod tests;`
must preserve its identity and access. A different sibling module does not
gain private access merely because it appears in the same file. Production
compilation excludes the whole tests module before name/type/proof checking.

These are proposed source forms. The examples are paper programs, not evidence
of parser, resolver, proof, runtime or performance support.

## Design

### Package, crate, module and file

A package is the manifest/version/distribution unit. A crate is one library,
executable or integration-test root and its explicit module tree. A module is
a namespace with declarations and a compilation signature. A file is storage
for one out-of-line module or a tree of inline modules. They are not synonyms.

```text
Proverb.toml
src/
  lib.prvb                  library crate root
  main.prvb                 default executable crate root
  parser.prvb               loaded by mod parser; in lib.prvb
  parser/
    tests.prvb              loaded by mod tests; in parser.prvb
  net/
    mod.prvb                alternative directory-module form
    client.prvb             loaded by mod client; in net/mod.prvb
  bin/
    inspect.prvb            additional executable crate root
    migrate/main.prvb       alternative root for another executable
tests/
  public_api.prvb           integration-test crate root
```

`lib.prvb` and `main.prvb` are the conventional roots; `bin/` contains additional
executables. There is no special `bin.prvb` root. An explicit manifest path can
use that spelling if desired. Both `foo.prvb` and `foo/mod.prvb` are supported;
if both exist for an active `mod foo;`, report ambiguity. An inline module's
out-of-line children are resolved under its logical name as specified in
`mod.no-declaration`. Avoid implicit recursive directory scanning and path
attributes in the first version. Undeclared files contribute nothing.

A package with both lib and main has two crates. `crate::parser` in the binary
means the binary's parser, not the library's. The binary imports its library by
its dependency name. `pub(crate)` never crosses that boundary. An integration
crate likewise sees only the normal library's published API.

`mod`, `crate`, `self`, `super`, the visibility forms and their syntax are fixed
by this proposal. Item definitions and use bindings share the module's relevant
namespace. Descendants use parent names through `super`/`crate` or an explicit
import; access permission does not inject unqualified names.

### Privacy, re-exports and contracts

Unmarked items, fields and ordinary methods are visible in the declaring module
and descendants. `pub(self)` is explicit default privacy; `pub(super)` and
`pub(in crate::ancestor)` widen to an ancestor subtree; `pub(crate)` reaches the
crate; `pub` permits external use through accessible paths. Parent access to a
child's private fields is not implied. This is module privacy, not file privacy.

Explicit re-exports are proposed so a public API need not expose its file layout:

```proverb
mod detail { pub struct Parser {} }
pub use crate::detail::Parser;
```

The item is public while its defining module is private. The alias exposes one
identity, not a duplicate type. It cannot widen a private item's own visibility,
re-export an inaccessible field or create a second impl identity. Every path
segment must be accessible unless an accessible re-export supplies another path.
No glob imports or glob re-exports are added. Declared visibility is an upper
bound; signatures/contracts must use dependencies reachable throughout the API's
effective audience. A dependency can be reachable by a public re-export even
when its defining path is private. Signature serialization records identities
and usable public paths, not a hardcoded inaccessible spelling.

Runtime function bodies are opaque to callers. Logical definitions remain
unfoldable in their defining module only; descendant access to the declaration
does not grant unfolding. Proofs using a logical body record its hash. Publishing
a lemma exposes its contract, not its proof body. This is an intentional limit
on source-layout-induced proof dependencies.

### Implementation placement and coherence

Moving impls to a child module must not become illegal merely because types and
traits are organized in different files. An inherent impl stays in the owning
crate; a trait impl belongs to either the trait's crate or the underlying type's
crate. Private fields still require normal access. Sharing a package is not
ownership, and aliases/re-exports do not launder ownership.

This widens the previous defining-module restriction and is decision O5. It
requires a declaration-only impl index keyed by trait/type identity and bounds.
Across the resolved dependency graph duplicate/overlapping impls remain errors;
source order does not choose a winner. Blanket impl and specialization policies
are unchanged. Lookup caches depend on relevant index buckets, including absence.

For the current own/outside method model, same-defining-crate trait impls become
own methods. Outside implementations retain the explicit trait-module import
requirement. This preserves Proverb's lookup model rather than implicitly
adopting all trait-lookup semantics from another language. Existing collision
rules remain in force; adding an impl can introduce a diagnosed method collision.

### Packages, manifests and registry-free distribution

One package has at most one library, plus binary and test crates. A repository
can contain any number of packages with separate manifests, identities and
versions. A workspace coordinates selected members and a root lockfile without
adding dependencies or private access. Fetching a repository does not select
all its members for checking or compilation.

```text
github.com/acme/toolkit
  Proverb.toml                 optional workspace root
  codec/Proverb.toml           package github.com/acme/toolkit/codec
  codec/src/lib.prvb
  codec/src/bin/inspect.prvb
  transport/Proverb.toml       independently versioned package
  transport/src/lib.prvb
```

The canonical manifest and lock filenames are `Proverb.toml` and `Proverb.lock`,
retaining the earlier package proposal's casing. The lowercase illustrative
fixtures introduced by this RFC are migrated in this revision; other RFCs'
historical fixtures are not silently rewritten. There is no case-insensitive
fallback. Commands select a directory explicitly (default `.`), not by searching
parents. Loose-source/core modes remain explicit and do not discover or fetch
dependencies from source imports.

The complete initial semantic table inventory is below. Unknown keys or wrong
types are errors except within metadata. A manifest is data, never a build script.
Wire encodings for discovery, locks and source digests remain separately listed
implementation prerequisites; this table does not claim those protocols exist.

| Table | Fields and defaults |
|---|---|
| Root | Required `manifest-version = 1`; tables listed here only |
| package | Required identifier `name`; optional `identity`, `version`, `publish` (Boolean, default false); identity requires version. Version is a stable numeric MAJOR.MINOR.PATCH, allowing zero-major metadata. Local packages may omit identity/version. publish governs future publication commands, not whether Git source can be fetched. |
| dependencies | Source requirement entries keyed by identifiers: either `path`, or `package` plus exactly one of `version`, `tag`, `branch`, `rev`; a remote entry may add `git` and `subdirectory` location constraints. Optional `cfg` is a list of declared selections. `public` is permitted only for shorthand edges described below. |
| crates.NAME | Required `kind = "lib"`, `"bin"` or `"test"` and `root`; optional dependencies subtable. Names are unique within the package. Relative roots stay within the package. Explicit entries replace inferred targets as specified by pkg.target. |
| crates.NAME.dependencies | Alias entries have exactly one of `dependency = "CATALOGUE_KEY"` or `local-crate = "LIBRARY_NAME"`, and optional Boolean public (default false). A local edge cannot select itself. |
| dev-dependencies | Same source entries as dependencies, available only in this package's test configurations; all edges private (public omitted/false only). Aliases cannot collide with active normal aliases. |
| cfg | `flags` list and `values` map of key to allowed strings; semantics under cfg.inputs |
| workspace | Explicit `members` list of relative package directories; no wildcard discovery; root may also contain package |
| overrides | Root-only table keyed by full requested identity; each replacement has path or authorized git/rev/subdirectory. Replacement identity must match. |
| metadata | Uninterpreted user tables; do not affect resolution or execute code |

A manifest must contain package, workspace, or both. An explicit library name
overrides the conventional library target; otherwise its target key is `lib`.
The conventional main target key is `main`; other binary/test keys come from
their conventional filenames. Inferred name collisions are diagnosed, not
resolved by directory order. The default alias for the package's library is its
package.name, independent of the target key. An explicit alias can differ.

Here is the full form for a package with a library and CLI:

```toml
manifest-version = 1

[package]
name = "codec"
identity = "github.com/acme/toolkit/codec"
version = "1.4.0"

[dependencies]
bytes = { package = "acme.dev/bytes", version = "^2.1.0" }
args = { package = "github.com/acme/args", version = "^1.0.0" }

[crates.codec]
kind = "lib"
root = "src/lib.prvb"
[crates.codec.dependencies]
bytes = { dependency = "bytes", public = true }

[crates.inspect]
kind = "bin"
root = "src/bin/inspect.prvb"
[crates.inspect.dependencies]
codec = { local-crate = "codec" }
args = { dependency = "args" }
```

Source requirements are shared declarations, not automatically imported edges.
An explicit dependencies table, including an empty one, specifies that crate's
whole ordinary edge set. Catalogue public fields are forbidden whenever an
explicit ordinary crate table is present: exposure then belongs only to edges.
Without an explicit table the library uses catalogue entries as shorthand;
a sole binary in a library-less package does likewise. Other binaries get no
external catalogue edges. Binaries and integration tests without explicit tables
have a private default edge to their own library under package.name. A dev table
adds test-only edges and cannot shadow ordinary ones. Unit tests inherit their
crate's edges; dependencies never inherit test=true. These defaults preserve the
simple lib/main layout without making a CLI-only dependency a library dependency.

For a simple library, this shorter form defines its implicit dependency edge:

```toml
manifest-version = 1
[package]
name = "client"
version = "1.0.0"
[dependencies]
codec = { package = "github.com/acme/toolkit/codec", version = "^1.4.0" }
```

External edges always select a package's one library, so no external crate
selector is necessary. A binary-only package is not a source library dependency;
tool installation/invocation is separate future tooling. A package with two
libraries must split them into two packages, optionally in one workspace/repo.

### Identity, Git selection and fetching

| Identity component | Example | Role |
|---|---|---|
| Canonical package | github.com/acme/toolkit/codec | Naming authority plus package path |
| Selected instance | Release 1.4.2 at a full Git commit | Root resolution |
| Defining crate | lib or an explicit crate key | Nominal identity, coherence and visibility |
| Consumer alias | wire | Source import root; does not rename definitions |
| Source locator | repository URL + codec directory | Acquisition, not nominal identity |
| Source digest | Algorithm-tagged digest of selected bytes | Integrity and cache input, not a type identity |

GitHub maps exactly owner/repository to a Git repository and the remaining path
to a package directory. No repository-boundary probing is allowed. Thus
github.com/acme/toolkit/codec selects codec/Proverb.toml in acme/toolkit.
Independent identities such as acme.dev/codec can authorize a repository and
subdirectory through static HTTPS discovery. Both mapping and manifest identity
must agree; a repository cannot claim someone else's authority by self-declaration.
Explicit URLs do not bypass that check. Credentials remain outside committed
metadata, and private authentication failures never fall back to public names.

The initial transport fetches the repository tree at the required commit into
a shared Git cache; it need not fetch all history. Multiple packages at one
revision share source storage. Different packages may select different revisions
of the same repository and keep separate immutable snapshots. Sharing a repo
does not unify versions. Only selected crate edges are resolved and compiled;
an invalid unrelated package manifest in a fetched tree is not a build input.

A path dependency within a fetched repo is deliberately different: ../common
means common in that same commit, not an arbitrary checkout on the user's machine
and not an independently selected release. It imposes that exact sibling snapshot.
To independently version common, use its canonical identity and a version range.
All fetched sibling packages must declare their distributed identities. A path
escaping the fetched tree is rejected. Local development paths may use siblings;
module loading may never cross package boundaries even when the files are nearby.

Version ranges work directly over Git release tags. A repository-root package
uses v1.4.2; a nested codec package uses codec/v1.4.2 (or the full nested path).
The tagged manifest must have the requested identity and matching version.
Exact tag/rev selectors remain exact, while explicit branch selectors are locked
to commits. Range requests use stable >=1 major releases initially: =1.4.2 or
^1.4.0 (below 2.0.0). Zero-major packages remain usable via exact tags/revisions;
broader SemVer syntax is a tracked follow-up, not guessed by the first resolver.

One selected instance per canonical package identity and one user-cfg set per
identity remain the initial policy. A compatible existing lock wins; otherwise
prefer newer eligible releases satisfying every active constraint. Conflicting
dependency chains are errors. Visibility does not enable duplicate versions.
Two versions of the same identity cannot coexist merely because both edges are
private, while two independently named packages in one repo can select different
commits. The representation keeps identity, selection and contents separate.

One root lock covers selected normal/test crate edges, package instances and cfg.
Dependencies' own locks do not dictate consumer versions. A library can still
commit a development lock. Unused records may remain in the root lock; building
one target does not activate all recorded edges. --locked requires sufficient
records and forbids resolution changes, --offline uses only available local
metadata/source, and --frozen combines them. A moved tag cannot alter a locked
build; a digest mismatch fails. Locking source does not pin compilers, target
SDKs or native libraries, and does not guarantee availability or byte-identical
machine code. Vendored sources must retain identities and integrity metadata.

A workspace explicitly lists packages and shares a root lock when selected.
It does not search parent directories when a member is selected directly.
Root-only overrides can replace one identity's source graph-wide, making the
replacement provenance explicit. They supersede source selectors for that identity
while preserving version/cfg requirements; same-identity replacements only.
A plain path edge is not an implicit override, and cross-identity substitution
is deferred. Mirrors cannot change locked contents; forks/patches must be visible.

### Public/private dependencies and public signatures

The six rules from RFC 0001 are folded here, retaining private-by-default and
transitive public authorization. Their graph nodes now identify resolved crates,
not entire packages. A public edge permits exposing the target crate in APIs;
it grants neither access to its private items nor possession of its permissions.
Another all-public path may authorize an otherwise private direct dependency.
A sibling binary's public edge cannot authorize its library's API exposure.

```proverb
// Allowed when this crate has a public dependency path to bytes.
pub fn decode(input: bytes::Bytes) -> Message;
pub use bytes::Bytes;
```

The checker traverses all public semantic declarations, including unused ones,
with a visited set: parameter/results, public fields, bounds/associated types,
client-visible trait implementations, model types, contracts, permissions,
published laws and required C interfaces/layouts. Transparent aliases and
re-exports preserve identity; neither can conceal exposure. A consumer of codec
may spell codec::Bytes through its direct codec edge; spelling bytes::Bytes
requires a direct bytes alias. Inferred values need no additional alias.

Private runtime fields and equally private structural-model fields alone do not
expose their implementation dependency. Public class properties and exposed
model types still do. Ordinary function bodies and proof helpers remain private
implementation/proof-replay inputs. Logic bodies unfold only within their defining
module, reconciling RFC 0001's earlier file-opacity assumption. A generated C
header can expose a private source field's type through an obligatory public layout.

Diagnostics show the originating crate, exposed declaration and shortest missing
authorization path, with the manifest edge that needs changing. The compiler may
reuse a client's type/proof checks if its actual semantic dependencies are equal.
Private visibility does not remove layout, impl-index, proof-replay, specialization
or linking dependencies. Package/repository fetch granularity does not become
the unit of compiler invalidation. No measured speedup is claimed by this record.

The one-instance resolver rejects incompatible versions before declaration
checking. The migrated distinct-identity fixture therefore uses two distinct
identity-less local package locations, not a graph that pretends the resolver
admits two versions of one canonical identity.

### Preserved policies and remaining packaging work

This consolidation retains source distribution with ordinary checking, no automatic
dependency build/install hooks, a graph-wide inventory of trusted foreign contracts,
and the distinction between source provenance and proof correctness. It creates
no trust entry. Native library/header requirements remain explicit; a package
does not silently install OS dependencies or establish ABI validity by name.
The earlier package record's optional future registry policies (immutable archives,
authorized namespace ownership, yank retention and publication checks of the
packaged dependency closure) remain background constraints, not a registry API
introduced by this RFC. They are retained in the predecessor record linked above.

The follow-up issue records precise discovery/redirect and lock/digest encodings,
canonical path/symlink equivalence, submodules/file inclusion, broader release
grammar, native requirement schemas, toolchain pin formats and publication APIs.
None may be invented silently during implementation. Existing accepted policies
not changed here retain their prior authority. This revision does not copy or
reinterpret the predecessor's 71 operation scenarios as executable package tests;
new registered fixtures explicitly cover the consolidated boundaries.

### Conditional compilation

Use Rust-shaped attributes and boolean predicates, but gate complete entities:

```proverb
#[cfg(all(test, not(target_os = "windows")))]
mod process_tests;

#[cfg(backend = "vector")]
mod vector;

#[cfg(not(backend = "vector"))]
mod scalar;
```

`all`, `any`, unary `not`, flags and key/value predicates are allowed. A pair of
cfg attributes means conjunction. Unknown keys/values are errors even when that
inline declaration is inactive. Compiler-owned target facts describe the target,
not the host. User-defined options are declared in the package manifest:

```toml
manifest-version = 1

[package]
name = "sample"
version = "0.1.0"

[cfg]
flags = ["trace"]

[cfg.values]
backend = ["scalar", "vector"]
```

A key can have several selected values; predicates test membership, not an
implicit mutually exclusive enum. Libraries requiring exactly one backend must
make their selected declaration set reject invalid combinations. The first CLI
syntax is `--cfg trace` and `--cfg 'backend="vector"'`, scoped to the selected
package. Dependency tables may specify their own `cfg` list. The resolved graph
records the selected set for each package; conflicting requests for one package
identity are errors. This proposal does not silently adopt feature union or
multiple configured instances. `test` is compiler-owned and cannot be set by a
user cfg flag to turn dependencies into test builds.

Functions, types/traits, constants/statics, imports, whole impls and module
containers can be gated. Fields, enum variants, parameters, contract clauses,
individual members, statements and expressions cannot. To choose a different
shape, gate whole type declarations. Module grouping supplies the requested
cfg block without conditional token fragments or a new block-expression form.

A loaded file must parse even where inactive. False out-of-line modules are not
opened. Selection precedes name/type/proof checking: only the selected program
is checked and lowered. A failed proof in excluded code is not a failed build;
a failed proof in included code is. No assurance over all flag combinations is
claimed. CI should select the configurations a project supports.

### Test functions and return values

Both styles are ordinary checked code:

```proverb
use std::test::{TestResult, expect_eq};

#[test]
fn simple() {
    assert_eq!(actual(), expected(), "regression in decoder");
}

#[test]
fn fallible() -> TestResult {
    expect_eq(&actual(), &expected(), "regression in decoder")?;
    Ok(())
}
```

`#[test]` means discovery, shape validation and test-only inclusion. It requires
a named module-level function, no ordinary parameters, no type parameters and
a concrete result implementing the designated `std::test::Termination` trait.
Methods, local nested functions, logic functions and foreign declarations do
not qualify. Any module of the selected target can contain tests. An ordinary
helper needs its own cfg or a gated containing module to disappear in production.
`#[ignore("reason")]` changes scheduling, not checking.

The library protocol is schematically:

```proverb
pub enum Report { Passed, Failed(TestFailure) }

pub trait Termination {
    fn report(self) -> Report;
}

pub trait IntoTestFailure {
    fn into_test_failure(self) -> TestFailure;
}
```

Both traits permit linear Self; their methods have no ambient needs or extra
gives. Each implementation must consume its receiver and all owned resources
through checked code. The standard conditional Result implementation likewise
allows potentially linear T and E; default Discard bounds must not sneak in.

| Returned type | Interpretation |
|---|---|
| `()` | Passed |
| `Result<T, E>` where T: Termination and E: IntoTestFailure | Ok(t) calls t.report(); Err(e) becomes Failed(e.into_test_failure()) |
| `TestResult = Result<(), TestFailure>` | Structured failure data preserved by identity conversion |
| User-defined type implementing Termination | Its checked report method chooses the verdict |

This is nominal trait selection, not recognition of variant names or a method
named report. The trait does not prove that a test is meaningful: an implementation
can deliberately report Passed, just as a unit-returning test can assert nothing.
The protocol applies to tests; sharing it with main is a separate future decision.

IntoTestFailure is needed to consume errors safely. There is no blanket
Debug-based conversion that silently drops a linear error, and no overlapping
specialization for TestFailure. The initial std implementations are identity for
TestFailure and bounded formatting for u32 error codes. A custom error can
implement the consuming conversion explicitly, releasing its resources before
returning a failure. An error that requires an external permission must be handled
inside the test while that permission is available, or carry the required resource
in its owning return value. The harness grants none to report conversion.

TestResult, Report, Termination and the helpers are ordinary explicitly imported
std::test APIs, available outside test builds. They need not enter the global
prelude. expect_eq borrows its operands and returns TestResult; it neither aborts
on unequal values nor accumulates failures. `?` is ordinary propagation. Ignoring
an error does not secretly mark the test failed. A custom message is stored in
TestFailure along with location and available expected/actual renderings.

The first library uses bounded owned diagnostic storage, records truncation and
needs no ambient allocator. `TestFailure::message(&str)` copies a message into it.
More capable constructors must expose their allocation requirements. Reports
cannot retain references to test locals. Caller locations are supplied to designated
expect helpers; wrapper functions must forward SourceLocation explicitly. Ordinary
helpers do not capture expression text. Assertions below do so through fixed syntax.

A returned value is consumed by report exactly once. After conversion and cleanup,
the child runner consumes/serializes the Report using its own transport resources
and emits the final outcome. Aborting during report, error conversion, formatting
or cleanup fails the test. The parent additionally requires a normal successful
child exit. Returning Ok before cleanup is never enough to count as success.
Failure reporting remains enabled in release and when debug output is disabled.

The entry wrapper cannot fabricate permissions or facts. Today the accepted
executable-entry policy supplies no nonempty needs at all. Tests start with that
same restriction. If the separate root-capability design is accepted, test entries
may declare its allowed roots explicitly and receive exactly those. No false
proposition, PointsTo token or arbitrary resource is granted because this is a test.

An early return or ? must satisfy ordinary linear cleanup and using exits. RFC
0002's local try destination can retain an outer resource for explicit cleanup,
but remains a proposed dependency for that convenience. Test failure never
authorizes unwinding or implicit linear disposal. Abort ends the process without
running using exits. Parameterized registration, injected contexts, async test
adapters and expected-abort annotations remain deferred.

### Reserved built-in syntax and assertions

Reserve `name!(...)` for a fixed set of built-ins. This leaves room for a later
macro design without implementing one or giving user functions special powers.
Only bare identifiers and parentheses are supported initially; unknown names,
qualified forms and user definitions in the bang namespace are errors. An ordinary
function named assert or snap may coexist and cannot hijack a bang form.

| Form | Meaning |
|---|---|
| `snap!(x)`, `model!(x)` | Observe a runtime place without moving it |
| `final!(x)` | Name the value at the end of an exclusive borrow; existing pending-value restrictions apply |
| `held!(x)` | Consume an owned value into Held, with existing erasure semantics |
| `prove!(P)`, including `by e`, `by compute`, `by linear` | Existing checked proof forms |
| `debug!(f"...")` | Removable diagnostic output from observational place captures |
| `abort!()` | Terminate the process without unwinding |
| `assert!(condition[, message])`, `assert_eq!(a, b[, message])` | Checked library behavior with call-site diagnostics and controlled evaluation |

Bang denotes special syntax/capture/evaluation, not runtime effects, unsafety or
trust. Snapshots still grant no permission. held! still moves. prove! still needs
a proof. This is a spelling migration for those forms, not new logical power.

The ordinary library assert remains useful and has a checked body:

```proverb
fn assert(c: bool) gives(@c) {
    if !c { abort!(); }
}
```

The sketch follows today's abort policy; an accepted Abort capability would
appear in the ordinary signature and every wrapper would preserve that requirement.
The wrappers lower to checked branches/comparisons and library calls, never a
trusted proof-producing assertion primitive. Equality gives the comparison's
declared relation rather than snapshot identity.

Evaluate the condition once, or equality operands once left to right. Borrow
place operands for comparison and diagnostics; do not move a user's linear value
to print it. Temporaries still have ordinary cleanup obligations. Capture caller
location and operand text. A message is an f-literal or a StaticStr expression
(including a string literal); dynamic text can be captured by the f-literal.
Evaluate an optional message only on the failure path;
its expression still has to type/proof check there and satisfy the usual ownership
and permission requirements. A message cannot return, break, continue or use ?
to reach a destination outside its evaluation: a failure must not escape the
fatal path and become a passing test. Control flow wholly inside a nested loop,
closure or local try remains ordinary. Shared input borrows remain active until formatting
finishes. If diagnostics themselves abort, the test still fails.

debug! retains the existing f-literal grammar with place captures: it does not
accept an arbitrary statement block or side-effecting source expression. When
disabled, its formatting and output do not run, but the form is still checked.
It exports no proofs, ownership discharge or control-flow assumptions. This keeps
elision from accepting an otherwise invalid program. Assertions and failure
reporting always run, regardless of release/debug settings.

Fatal assertion diagnostics use an always-enabled adapter over the existing
diagnostic-output boundary, never removable debug! call sites. This extends the
use of that ambient diagnostic channel to failures; it is not permission for
ordinary program I/O and does not alter program-owned state. No trust table or
trusted declaration is changed in this proposed PR. On acceptance, reconcile the
debug naming in design/TRUST.md and the printing record explicitly; implementation
must audit the fatal-output adapter and harness protocol. No new proof axiom is
needed, and no allocation permission may be hidden in either adapter.

The affected rule patches use the new spellings. Other existing examples and
historical records retain their old syntax until the accepted migration; they are
not evidence of compatibility aliases. The mod.prelude table remains the
current compiler inventory, with its proposed removal stated explicitly; the
repository checks that inventory against the unchanged compiler. Plain model/snap/final/prove/debug/abort
calls cease to be built-ins under this proposal, but ordinary user functions with
those names remain legal. This PR does not rewrite main's decided fixtures.

### Harness, modes and CLI

Initial isolation is a bounded set of fresh child processes, one test per child.
Reuse compiled executables, not dirty process state. A unit-test executable
contains a private generated dispatch table keyed by test identity; the harness
invokes one entry, so test functions need not be public or foreign exports.
There is no executable per test and no proof bypass in the generated entry.

A child reports a framed structured outcome on a dedicated control channel.
Stdout/stderr are separately captured. Parent success needs both an explicit
successful outcome and a normal successful exit. Abort, signal, timeout, truncated
protocol, early process exit or malformed result are failures. Captured output is
bounded/spooled, so arbitrary printing cannot deadlock the control protocol.
Process creation failure is an infrastructure error, never a skipped passing test.
The timeout includes startup, and the harness reaps timed-out children. External
filesystem/network effects and detached child processes remain the test's problem;
fresh processes are isolation, not a sandbox or automatic rollback.

```sh
proverb test                         # normal targets, unit and integration tests
proverb test --lib parser            # library unit tests matching parser
proverb test --integration public_api
proverb test --exact sample::lib::parser::tests::empty
proverb test --list
proverb test --no-run
proverb test --jobs 4 --timeout 30s
proverb test --ignored
proverb test --include-ignored
proverb test --watch --exact sample::lib::parser::tests::empty
```

Names consist of package, target and module/function path; diagnostics print the
canonical identity. Substring filters are convenience; exact mode is reliable for
editor reruns. Explicit filters with zero matches fail. Default command success
means every selected nonignored test passed, normal selected production targets
checked, and no infrastructure error occurred. `--no-run` reports build success,
not passed tests. Machine-readable output should include individual status,
duration, output/artifact references and stable failure categories; human output
shows the failure message and source first. JSON schema versioning is an ordinary
tooling contract, not a language syntax rule.

Unit mode compiles the selected crate with test enabled. Integration tests are
separate crates depending on the normal library with test disabled. Dependencies
never inherit test. A default run checks production-selected declarations too,
so cfg(test)/cfg(not(test)) cannot silently hide a broken normal build. Narrow
commands select targets, not exemptions from checking active bodies in them.

Worker process reuse is deferred. A fresh process costs more startup than a thread.
Measure that cost before adding
an explicitly weaker shared-process mode or worker reuse. On systems without a
process execution adapter, checking and no-run remain usable; running diagnoses
unsupported execution rather than silently switching to threads. Remote/device
runners are future tooling and must report their actual isolation guarantee.

### Compilation and the edit/run loop

1. Parse changed files; select cfg and collect module declarations/impl indices.
2. Build signatures independently of runtime bodies, including across module cycles.
3. Recheck only changed items and dependents of changed declarations/logical bodies.
4. Generate changed objects using the direct development backend; reuse unchanged
   code and metadata. Dev inlining/specialization is bounded and records dependencies.
5. Relink only affected test executables, then run the selected tests in fresh children.

A watch service keeps compiler/query state warm. Discovery has its own cache and
need not rerun after a body-only edit. Module-private declarations can occur in
internal signatures needed by descendants without becoming public API. Do not
hash an entire crate body as the dependency of each item. Lookups, negative
lookups and impl choices require index dependencies in addition to textual
signature dependencies.

Configuration and target identity are always part of artifact validation. Identical
unaffected items can share work after relevant dependencies are established equal;
blind reuse across test/non-test is unsound. An inline edit still reparses its file,
but need not reprove unchanged items. An out-of-line excluded test module need not
be read at all. Execution filtering never means unchecked active test bodies, and
cached successful runs are not presented as fresh runs.

Performance acceptance measures separate parse/check/proof/codegen/link/startup/run
costs for: one test-body edit, one helper-body edit, one public-signature edit, one
cfg change, no-op warm rerun and cold build. Compare one large module with many
small modules at fixed item count. Report recomputed item counts and dependency
reasons alongside times; no speedup number is claimed in this RFC.

### Scope::Needs companion change

The agreed API is a call-scoped permission requirement:

```proverb
trait Scope {
    type Needs;                       // a permission, or empty ()
    type Key: Logical;
    type Inside<k: Key>;
    type Token<k: Key>;

    fn enter(&self) -> (k: Key, x: Inside<k>)
        needs(&mut Needs)
        gives(Token<k>);
    fn exit<k: Key>(&self)
        needs(&mut Needs, Token<k>);
}
```

Needs is available before entry and again at every inserted exit.
The requirement is resolved from the current permission context at each call;
it does not pin an entry-time binding or assume its old snapshot. Missing or
ambiguous implicit lookup rejects. A library needing one specific store indexes
both its scope type and Needs by that stable identity, rather than capturing
self or a runtime local in an associated type. Each mutable
borrow lasts for the call only. The body can borrow it between those calls; the
scope's descriptor itself remains shared-held. No mutation through a shared
receiver and no stored second-class borrow is authorized. The entered token
remains separately pinned until exit. Empty Needs = () keeps ordinary lending
unencumbered; the companion patch must explicitly define empty mutable requirement
discharge rather than accidentally generalizing shared tuple decomposition.

Two motivating library sketches are enough; broader benchmarks/profiles are out
of scope. BlockTimer keeps an immutable clock/handle descriptor and runtime
snapshots/reports in separately owned stable storage governed by TimerAccess.
Entry and exit borrow that permission to read a monotonic clock and mutate the
report. Timestamp bytes are runtime data, never hidden inside an erased token.
The implementation needs an ordinary checked clock API backed by a platform
adapter; this record adds no trusted clock declaration.

The allocation scope similarly governs stable storage containing an actual
TrackingAllocator<A>. It exposes a scoped accessor yielding an ordinary mutable
view of that wrapper through AllocationAccess. Existing allocator operations
update wrapper counters. No Allocator trait change is needed and no permission
by itself contains runtime counters. Count successful allocations, their requested
bytes, and frees through the wrapper only; no RSS, foreign allocations or
OS-wide hooks are claimed. Preserve the underlying allocator/block identity.
Entry snapshots cumulative counters; exit computes deltas. Nesting uses distinct
snapshots, never counter resets, and reports inclusive activity. Allocation size
and counter overflow need explicit checked/widened representation in the library.

The intended caller shape, with setup/ownership and clock/allocator types omitted,
is a library sketch rather than executable source:

```proverb
using _ = timer {
    using alloc = allocations {
        do_work(&mut alloc.allocator());
    }
}
let elapsed = timer.result();
let counts = allocations.result();
```

The allocator borrow ends before exit borrows AllocationAccess again. Result
accessors use the same ordinary permission rules. Outer timing includes inner
instrumentation overhead. Reports are stored, not returned from exit; the using
block continues to return its body's value. Fallible initialization happens
before entry. An exit that cannot obtain a measurement records that condition
for later result inspection; it cannot replace the body's result or propagate
an error through the fixed exit signature. Abort need not produce a report.

## Rules

| Rule | Examples |
|---|---|
| `mod.module` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json` |
| `mod.names.collision` | `litmus-packages/code-organization/namespaces.accept.json`, `litmus-packages/code-organization/namespaces.reject.json` |
| `mod.no-declaration` | `litmus-packages/code-organization/out-of-line.accept.json`, `litmus-packages/code-organization/out-of-line.reject.json`, `litmus-packages/code-organization/nested-directory.accept.json`, `litmus-packages/code-organization/directory-root.accept.json` |
| `mod.vis` | `litmus-packages/code-organization/descendant-private.accept.json`, `litmus-packages/code-organization/descendant-private.reject.json`, `litmus-packages/code-organization/ancestor-restriction.accept.json`, `litmus-packages/code-organization/ancestor-restriction.reject.json`, `litmus-packages/code-organization/crate-privacy.accept.json`, `litmus-packages/code-organization/crate-privacy.reject.json` |
| `mod.vis.default` | `litmus-packages/code-organization/descendant-private.accept.json`, `litmus-packages/code-organization/descendant-private.reject.json` |
| `mod.vis.fields` | `litmus-packages/code-organization/descendant-private.accept.json`, `litmus-packages/code-organization/descendant-private.reject.json` |
| `mod.vis.method` | `litmus-packages/code-organization/method-private.accept.json`, `litmus-packages/code-organization/method-private.reject.json` |
| `mod.names.lookup` | `litmus-packages/code-organization/parent-path.accept.json`, `litmus-packages/code-organization/parent-path.reject.json` |
| `mod.use.file` | `litmus-packages/code-organization/parent-path.accept.json`, `litmus-packages/code-organization/parent-path.reject.json` |
| `mod.use` | `litmus-packages/code-organization/module-import.accept.json`, `litmus-packages/code-organization/module-import.reject.json` |
| `mod.use.namespaces` | `litmus-packages/code-organization/module-import.accept.json`, `litmus-packages/code-organization/module-import.reject.json` |
| `mod.use.clash` | `litmus-packages/code-organization/module-import.accept.json`, `litmus-packages/code-organization/module-import.reject.json` |
| `mod.vis.local` | `litmus-packages/code-organization/re-export.accept.json`, `litmus-packages/code-organization/re-export.reject.json` |
| `mod.vis.signature` | `litmus-packages/code-organization/public-contract.accept.json`, `litmus-packages/code-organization/public-contract.reject.json` |
| `mod.prelude` | `litmus-packages/code-organization/prelude-shadow.accept.json`, `litmus-packages/code-organization/prelude-shadow.reject.json`, `litmus-packages/code-organization/bang-namespace.accept.json`, `litmus-packages/code-organization/builtin-import.reject.json` |
| `mod.vis.trait` | `litmus-packages/code-organization/trait-visibility.accept.json`, `litmus-packages/code-organization/trait-visibility.reject.json` |
| `mod.package` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/crate-privacy.accept.json`, `litmus-packages/code-organization/crate-privacy.reject.json`, `litmus-packages/packaging/one-library.accept.json`, `litmus-packages/packaging/one-library.reject.json` |
| `mod.package.name` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/crate-privacy.accept.json`, `litmus-packages/code-organization/crate-privacy.reject.json` |
| `org.targets` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/targets.reject.json` |
| `mod.cycles` | `litmus-packages/code-organization/targets.accept.json`, `litmus-packages/code-organization/crate-cycle.reject.json`, `litmus-packages/code-organization/module-cycle.accept.json` |
| `mod.impl.package` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json`, `litmus-packages/code-organization/foreign-inherent.reject.json` |
| `mod.coherence` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json` |
| `gen.impl.coherence` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json` |
| `mod.method.own` | `litmus-packages/code-organization/impl-placement.accept.json`, `litmus-packages/code-organization/impl-placement.reject.json` |
| `mod.method.outside` | `litmus-packages/code-organization/outside-method.accept.json`, `litmus-packages/code-organization/outside-method.reject.json` |
| `logic.fn.opaque` | `litmus-packages/code-organization/logic-opacity.accept.json`, `litmus-packages/code-organization/logic-opacity.reject.json` |
| `mod.check` | `litmus-packages/code-organization/logic-opacity.accept.json`, `litmus-packages/code-organization/logic-opacity.reject.json`, `litmus-packages/code-organization/module-cycle.accept.json` |
| `mod.signature` | `litmus-packages/code-organization/logic-opacity.accept.json`, `litmus-packages/code-organization/logic-opacity.reject.json`, `litmus-packages/code-organization/module-cycle.accept.json` |
| `cfg.predicate` | `litmus-packages/code-organization/cfg-predicate.accept.json`, `litmus-packages/code-organization/cfg-predicate.reject.json` |
| `cfg.inputs` | `litmus-packages/code-organization/cfg-predicate.accept.json`, `litmus-packages/code-organization/cfg-predicate.reject.json` |
| `cfg.placement` | `litmus-packages/code-organization/cfg-placement.accept.json`, `litmus-packages/code-organization/cfg-placement.reject.json`, `litmus-packages/code-organization/cfg-unopened.accept.json` |
| `cfg.selection` | `litmus-packages/code-organization/cfg-selection.accept.json`, `litmus-packages/code-organization/cfg-selection.reject.json`, `litmus-packages/code-organization/cfg-unopened.accept.json` |
| `cfg.identity` | `litmus-packages/code-organization/cfg-cache.accept.json` |
| `test.declaration` | `litmus-packages/code-organization/test-signature.accept.json`, `litmus-packages/code-organization/test-signature.reject.json`, `litmus-packages/code-organization/wrong-result.reject.json`, `litmus-packages/code-organization/termination.accept.json` |
| `test.inclusion` | `litmus-packages/code-organization/test-inclusion.accept.json`, `litmus-packages/code-organization/test-inclusion.reject.json`, `litmus-packages/code-organization/result-normal-code.accept.json` |
| `test.result` | `litmus-packages/code-organization/test-result.accept.json`, `litmus-packages/code-organization/result-normal-code.accept.json`, `litmus-packages/code-organization/expect-failure-fact.reject.json` |
| `test.permissions` | `litmus-packages/code-organization/test-entry-needs.accept.json`, `litmus-packages/code-organization/test-entry-needs.reject.json` |
| `test.cleanup` | `litmus-packages/code-organization/test-cleanup.accept.json`, `litmus-packages/code-organization/test-cleanup.reject.json`, `litmus-packages/code-organization/linear-error.accept.json`, `litmus-packages/code-organization/linear-error.reject.json` |
| `test.isolation` | `litmus-packages/code-organization/process-isolation.accept.json`, `litmus-packages/code-organization/report-abort.accept.json` |
| `test.integration` | `litmus-packages/code-organization/integration.accept.json`, `litmus-packages/code-organization/integration.reject.json` |
| `test.selection` | `litmus-packages/code-organization/workflow.accept.json` |
| `test.cache` | `litmus-packages/code-organization/workflow.accept.json` |
| `test.termination` | `litmus-packages/code-organization/termination.accept.json`, `litmus-packages/code-organization/wrong-result.reject.json`, `litmus-packages/code-organization/linear-error.accept.json`, `litmus-packages/code-organization/linear-error.reject.json` |
| `test.report` | `litmus-packages/code-organization/report-abort.accept.json`, `litmus-packages/code-organization/test-result.accept.json` |
| `ops.abort` | `litmus-packages/code-organization/report-abort.accept.json`, `litmus-packages/code-organization/assert-evaluation.accept.json` |
| `builtin.syntax` | `litmus-packages/code-organization/bang-namespace.accept.json`, `litmus-packages/code-organization/bang-namespace.reject.json` |
| `mod.std.builtin` | `litmus-packages/code-organization/bang-namespace.accept.json`, `litmus-packages/code-organization/builtin-import.reject.json` |
| `logic.forms` | `litmus-packages/code-organization/logical-capture.accept.json`, `litmus-packages/code-organization/logical-held.accept.json`, `litmus-packages/code-organization/logical-held.reject.json` |
| `logic.capture` | `litmus-packages/code-organization/logical-capture.accept.json`, `litmus-packages/code-organization/logical-capture.reject.json` |
| `logic.prove` | `litmus-packages/code-organization/logical-prove.accept.json`, `litmus-packages/code-organization/logical-prove.reject.json` |
| `ops.assert` | `litmus-packages/code-organization/assert-library.accept.json`, `litmus-packages/code-organization/assert-library.reject.json` |
| `builtin.assert` | `litmus-packages/code-organization/assert-evaluation.accept.json`, `litmus-packages/code-organization/assert-borrow.accept.json`, `litmus-packages/code-organization/assert-borrow.reject.json`, `litmus-packages/code-organization/assert-message-escape.reject.json` |
| `text.debug` | `litmus-packages/code-organization/debug-elision.accept.json`, `litmus-packages/code-organization/debug-elision.reject.json`, `litmus-packages/code-organization/debug-proof.reject.json`, `litmus-packages/code-organization/debug-format.reject.json` |
| `mod.dependency.exposure` | `litmus-packages/dependency-visibility/private-interface.reject.json`, `litmus-packages/dependency-visibility/private-result.reject.json`, `litmus-packages/dependency-visibility/public-interface.accept.json`, `litmus-packages/dependency-visibility/public-result.accept.json`, `litmus-packages/dependency-visibility/transitive-private.reject.json`, `litmus-packages/dependency-visibility/transitive-public.accept.json`, `litmus-packages/packaging/re-export.accept.json`, `litmus-packages/packaging/re-export.reject.json`, `litmus-packages/packaging/sibling-exposure.accept.json`, `litmus-packages/packaging/sibling-exposure.reject.json` |
| `mod.dependency.identity` | `litmus-packages/dependency-visibility/distinct-identities.reject.json`, `litmus-packages/dependency-visibility/same-identity.accept.json`, `litmus-packages/packaging/re-export-consumer.accept.json`, `litmus-packages/packaging/re-export-consumer.reject.json` |
| `mod.dependency.import` | `litmus-packages/dependency-visibility/direct-import.accept.json`, `litmus-packages/dependency-visibility/inferred-result.accept.json`, `litmus-packages/dependency-visibility/transitive-import.reject.json`, `litmus-packages/packaging/re-export-consumer.accept.json`, `litmus-packages/packaging/re-export-consumer.reject.json`, `litmus-packages/packaging/re-export.accept.json`, `litmus-packages/packaging/re-export.reject.json` |
| `mod.dependency.logical` | `litmus-packages/dependency-visibility/private-contract.reject.json`, `litmus-packages/dependency-visibility/private-model.reject.json`, `litmus-packages/dependency-visibility/private-proof.accept.json`, `litmus-packages/dependency-visibility/public-contract.accept.json`, `litmus-packages/dependency-visibility/public-model.accept.json` |
| `mod.dependency.representation` | `litmus-packages/dependency-visibility/private-abi.reject.json`, `litmus-packages/dependency-visibility/private-storage.accept.json`, `litmus-packages/dependency-visibility/public-abi.accept.json`, `litmus-packages/dependency-visibility/public-field.reject.json` |
| `mod.dependency.visibility` | `litmus-packages/dependency-visibility/default-private-result.reject.json`, `litmus-packages/dependency-visibility/default-private.accept.json`, `litmus-packages/dependency-visibility/non-boolean.reject.json`, `litmus-packages/packaging/sibling-exposure.accept.json`, `litmus-packages/packaging/sibling-exposure.reject.json`, `litmus-packages/packaging/catalogue-public.reject.json` |
| `pkg.cache` | `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/cache-boundaries.accept.json` |
| `pkg.check` | `litmus-packages/packaging/dependency-check.accept.json`, `litmus-packages/packaging/dependency-check.reject.json`, `litmus-packages/packaging/no-hooks.reject.json` |
| `pkg.compatibility` | `litmus-packages/packaging/compatibility.accept.json` |
| `pkg.crate.dependencies` | `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/explicit-edge.accept.json`, `litmus-packages/packaging/explicit-edge.reject.json`, `litmus-packages/packaging/missing-catalogue.reject.json`, `litmus-packages/packaging/reserved-alias.reject.json` |
| `pkg.dev-dependencies` | `litmus-packages/packaging/development-edge.accept.json`, `litmus-packages/packaging/development-edge.reject.json` |
| `pkg.discovery` | `litmus-packages/packaging/authorized-domain.accept.json`, `litmus-packages/packaging/authorized-domain.reject.json` |
| `pkg.fetch` | `litmus-packages/packaging/binary-only-fetch.accept.json`, `litmus-packages/packaging/git-path-snapshot.accept.json`, `litmus-packages/packaging/multi-package-repo.accept.json` |
| `pkg.git` | `litmus-packages/packaging/exclusive-selectors.reject.json`, `litmus-packages/packaging/moved-tag.accept.json` |
| `pkg.git.releases` | `litmus-packages/packaging/multi-package-repo.accept.json`, `litmus-packages/packaging/release-metadata.reject.json` |
| `pkg.identity.nominal` | `litmus-packages/dependency-visibility/same-identity.accept.json`, `litmus-packages/dependency-visibility/distinct-identities.reject.json` |
| `pkg.identity` | `litmus-packages/packaging/identity-mismatch.reject.json`, `litmus-packages/packaging/multi-package-repo.accept.json` |
| `pkg.identity.declaration` | `litmus-packages/packaging/authorized-domain.accept.json`, `litmus-packages/packaging/authorized-domain.reject.json`, `litmus-packages/packaging/identity-mismatch.reject.json` |
| `pkg.import` | `litmus-packages/packaging/explicit-edge.accept.json`, `litmus-packages/packaging/explicit-edge.reject.json` |
| `pkg.lock` | `litmus-packages/packaging/lock-modes.accept.json`, `litmus-packages/packaging/moved-tag.accept.json` |
| `pkg.lock.locked` | `litmus-packages/packaging/lock-modes.accept.json` |
| `pkg.lock.offline` | `litmus-packages/packaging/lock-modes.accept.json` |
| `pkg.manifest` | `litmus-packages/packaging/manifest-version.accept.json`, `litmus-packages/packaging/manifest-version.reject.json`, `litmus-packages/packaging/no-hooks.reject.json`, `litmus-packages/packaging/unknown-key.reject.json` |
| `pkg.override` | `litmus-packages/packaging/root-override.accept.json`, `litmus-packages/packaging/root-override.reject.json` |
| `pkg.path` | `litmus-packages/packaging/git-path-snapshot.accept.json`, `litmus-packages/packaging/relative-path.accept.json`, `litmus-packages/packaging/remote-path-escape.reject.json` |
| `pkg.resolve` | `litmus-packages/packaging/exact-diamond.accept.json`, `litmus-packages/packaging/exact-diamond.reject.json`, `litmus-packages/packaging/multi-package-repo.accept.json` |
| `pkg.root` | `litmus-packages/packaging/root-selection.accept.json`, `litmus-packages/packaging/workspace-root.accept.json` |
| `pkg.source` | `litmus-packages/packaging/nested-source.accept.json`, `litmus-packages/packaging/nested-source.reject.json` |
| `pkg.target` | `litmus-packages/packaging/binary-dependency.accept.json`, `litmus-packages/packaging/binary-dependency.reject.json`, `litmus-packages/packaging/one-library.accept.json`, `litmus-packages/packaging/one-library.reject.json` |
| `pkg.version` | `litmus-packages/packaging/stable-range.accept.json`, `litmus-packages/packaging/stable-range.reject.json` |
| `pkg.workspace` | `litmus-packages/packaging/workspace-members.accept.json`, `litmus-packages/packaging/workspace-members.reject.json`, `litmus-packages/packaging/workspace-root.accept.json` |
| `ops.using` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json` |
| `ops.using.needs` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json`, `litmus-packages/scope-needs/entry-shared.reject.json`, `litmus-packages/scope-needs/exit-present.accept.json`, `litmus-packages/scope-needs/exit-missing.reject.json`, `litmus-packages/scope-needs/exit-return.accept.json`, `litmus-packages/scope-needs/exit-return.reject.json`, `litmus-packages/scope-needs/nested.accept.json`, `litmus-packages/scope-needs/break.accept.json`, `litmus-packages/scope-needs/continue.accept.json`, `litmus-packages/scope-needs/propagate.accept.json`, `litmus-packages/scope-needs/indexed-need.accept.json`, `litmus-packages/scope-needs/indexed-need.reject.json`, `litmus-packages/scope-needs/ambiguous-need.reject.json`, `litmus-packages/scope-needs/returned-provider.accept.json` |
| `core.syntax.statements` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json` |
| `core.check.enter` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json`, `litmus-packages/scope-needs/entry-shared.reject.json`, `litmus-packages/scope-needs/nested.accept.json` |
| `elab.table` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json` |
| `elab.hold` | `litmus-packages/scope-needs/body-reborrow.accept.json`, `litmus-packages/scope-needs/entry-missing.reject.json`, `litmus-packages/scope-needs/exit-missing.reject.json`, `litmus-packages/scope-needs/exit-return.accept.json`, `litmus-packages/scope-needs/exit-return.reject.json`, `litmus-packages/scope-needs/break.accept.json`, `litmus-packages/scope-needs/continue.accept.json`, `litmus-packages/scope-needs/propagate.accept.json` |
| `core.check.enter.token` | `litmus-packages/scope-needs/exit-present.accept.json`, `litmus-packages/scope-needs/exit-missing.reject.json` |
| `perm.tuple` | `litmus-packages/scope-needs/empty.accept.json`, `litmus-packages/scope-needs/empty-call.accept.json`, `litmus-packages/scope-needs/nonempty-tuple.reject.json` |
| `life.lend` | `litmus-packages/scope-needs/empty.accept.json`, `litmus-packages/scope-needs/lending-held.reject.json` |
| `ops.using.storage` | `litmus-packages/scope-needs/lending-held.reject.json`, `litmus-packages/scope-needs/receiver-stable.reject.json`, `litmus-packages/scope-needs/separate-storage.accept.json` |
| `core.dyn.steps` | `litmus-packages/scope-needs/separate-storage.accept.json` |

The packaging root/fetch/lock/cache scenarios describe observable operations,
not fabricated source-rejection verdicts. pkg.root, pkg.fetch, pkg.lock and its
mode rules, pkg.cache and pkg.compatibility therefore use acceptance scenarios
with explicit forbidden observations. The future runner must demonstrate those
negative observations fail; no semantic execution is claimed here. Source and
manifest admission boundaries have ordinary accept/reject fixtures.

The fixtures are design cases. In particular cfg/cache, harness isolation and
selection cases include `scenario.txt` observations for a future runner; they
are accepted source programs even when a test execution is expected to fail.
This also applies to test.report and ops.abort: report-abort and assertion
scenarios require actual execution/fault injection. test.result supplies failure
values rather than a new rejection rule; test.cleanup provides the early-return
rejection boundary. For those operational rules a fabricated compile-time rejection would test the
wrong boundary. They intentionally have acceptance scenarios and explicit
negative runtime/cache observations rather than reject-source pairs. Every
other missing-pair warning must be resolved or explained before acceptance.

The Scope companion patch extends this table with its permission/call rules.
`core.dyn.steps` has an accepted runtime-observation scenario: the negative
boundary is erasing an effectful call, not a fabricated source rejection.
The Scope changes can be inspected separately from the code-organization base.

## Interactions

| Area | Effect |
|---|---|
| Types and traits | Nominal identities survive re-exports; owner-crate coherence and indexed lookup; Termination/IntoTestFailure are nominal checked protocols; TestResult remains an alias |
| Contracts, logic and proofs | Selected config only; no test exemptions; descendant visibility does not reveal logical bodies; proof dependencies recorded |
| Ownership and permissions | ? follows ordinary cleanup; entry roots follow accepted policy; Scope::Needs borrows are call-scoped in the companion change |
| Erasure/runtime | Inactive declarations absent from core; tests ordinary code with private generated dispatch; return values converted to owned reports; fatal assertions abort |
| Modules/compilation/cache | Module signatures and item artifacts; cycles resolved through declarations; explicit cfg/index fingerprints |
| C interop | Source pub/re-exports do not create C exports; cfg selects extern declarations as whole entities; foreign publication rules persist |
| Diagnostics | Show defining and use modules, inaccessible segment, cfg reason, test identity, missing cleanup permission; no unsupported diagnostic counts as a passing case |
| Trust/Lean | No new trust added by this proposal; audit always-enabled diagnostic adapter on acceptance; checked wrappers add no proof axiom; model resolver/privacy/coherence before compiler builds |

## Alternatives

- Keep directory modules and file privacy: cheap discovery, but file movement
  changes access and grouped child tests do not naturally match privacy.
- Adopt source organization but compile whole crates: unnecessary coupling and
  contrary to the existing performance decisions.
- Keep only canonical public paths: simpler alias resolution, but public API
  structure forces implementation layout. Explicit re-exports bound the work.
- Adopt all conditional syntax: flexible field/statement changes but many partial
  entities and harder diagnostics. Whole modules already provide grouping.
- Check every cfg combination: stronger claim, exponential/config-dependent work;
  not the selected-program contract the owner chose.
- Threads or recycled worker processes: lower startup cost, but abort containment
  or clean process state is lost. Keep as a measured opt-in future proposal.
- TestResult-only returns or a raw exit-code protocol: simpler harness entry, but
  excludes unit/custom return types or loses structured diagnostics. A consuming
  report protocol keeps extensibility without silently disposing of linear errors.
- Ordinary functions for every built-in: hides non-moving capture and lazy messages;
  fixed bang forms make those semantics explicit without a general macro engine.
- Mandatory Test context and soft expectations: useful for injected services or
  collecting failures, but not required for discovery or ordinary early-return
  assertions. Library helpers can supply explicit aggregation later.

## Prior art

[Rust modules](https://doc.rust-lang.org/reference/items/modules.html) and
[privacy](https://doc.rust-lang.org/reference/visibility-and-privacy.html) supply
the source forms, descendant access and explicit re-exports. Its
[package/crate distinction](https://doc.rust-lang.org/book/ch07-01-packages-and-crates.html)
is retained. Its crate invocation boundary is not a requirement of that syntax;
[rustc queries](https://rustc-dev-guide.rust-lang.org/query.html) already cache
finer computations. Proverb explicitly requires module signatures/item reuse.

[Rust cfg](https://doc.rust-lang.org/reference/conditional-compilation.html) is
the predicate syntax precedent, not a commitment to Cargo feature unification.
[Rust test attributes](https://doc.rust-lang.org/reference/attributes/testing.html)
already permit result-returning tests; this is not a novel error-propagation trick.
[Zig tests](https://ziglang.org/documentation/master/#Zig-Test) likewise use ordinary
fallible control flow. [Go testing](https://pkg.go.dev/testing) provides integrated
selection and benchmarks but uses testing context methods and test-specific file
organization. [pytest assertions](https://docs.pytest.org/en/stable/how-to/assert.html)
show the value of detailed operand/location diagnostics; Proverb proposes checked
library values plus fixed assertion wrappers that capture expressions and locations.
[Swift Testing](https://developer.apple.com/documentation/testing) and
[Kotlin tests](https://kotlinlang.org/api/core/kotlin-test/) illustrate annotation
metadata and explicit test discovery across tooling. None determines Proverb's
process isolation or linear cleanup rules.

## Unresolved questions

The decision table in [code-organization](../../issues/code-organization.md)
records O1–O18. The recommendations above are complete choices for this RFC,
not silent acceptance of other package/root-capability proposals. The semantic manifest schema and crate-edge
model are specified here. Wire encodings and platform integrations still require
the decisions tracked in issues/package-formats.md before their implementation.

Implementation sequence after acceptance:

1. Model module identities, descendant access, re-exports and impl-index semantics;
   migrate old name-binding/privacy fixtures explicitly with owner authorization.
2. Model package/crate identities, resolution inputs and the public exposure
   closure; validate manifest graphs before implementing Git/discovery/locking.
   Implement module/target discovery, complete signatures and selected cfg; extend
   the virtual-package runner and prove mutations fail relevant cases.
3. Implement the fixed bang grammar and checked lowering, with explicit migration
   of old spellings and a diagnostic-adapter trust audit. Implement std::test,
   Termination/IntoTestFailure, bounded owned reports and entry checking; local
   try cleanup follows RFC 0002.
4. Add harness dispatch, process protocol, abort/timeout/malformed-report tests and
   normal/unit/integration build selection. Never mark unsupported targets passing.
5. Add precise item/discovery caching, watch and timings; exercise cold/warm edits,
   cfg flips, impl additions and negative lookups. Measure process startup separately.
6. Build the Scope companion model/checker change before frontend lowering and
   then prototype the two collectors with real runtime storage and platform adapters.

Existing historical fixtures are not quietly reinterpreted by adding these new
ones. An implementation PR must list the old file-private/implicit-directory
expectations it migrates and preserve rejection reasons that still apply.
No compiler/model/library implementation, harness execution or compile-speed
measurement is included here. Validation results and fresh adversarial review
will be recorded in the PR; artifact checks alone do not validate semantics.


### Adversarial review

A fresh read-only reviewer examined the draft and affected rules. The review
found three fixture problems: tests were not explicitly selected in test mode,
the process scenario did not detect successful-worker reuse, and the re-export
rejection failed access before reaching visibility widening. The revised cases
select unit/integration modes explicitly, count actual child creation for two
successful tests, and re-export a crate-visible item publicly. These are paper
boundary corrections, not new execution claims. Repository checks are recorded
in the PR alongside the pending parser/harness limitations.


A second fresh read-only review covered the test-return and built-in refinement.
It found a Held fixture that abandoned its linear result, an assertion message
that could return out of a failed assertion, and a disabled-debug scenario that
did not detect skipping format checking. The fixtures now transfer Held, the
message rule rejects outward control transfers, and a missing-Display case must
reject with debug enabled or disabled. Additional cases exercise a linear Result
success payload and detect reversed/duplicated equality-operand evaluation.
The reviewer verified the three corrections and found no remaining semantic
blocker in that refinement. These remain paper boundaries, not executed semantics.

A third fresh read-only review covered packaging, manifests, independent Git
selections and the folded visibility rules. It found otherwise-unsatisfiable
inputs in two rejection scenarios, a cache scenario without a dependent client,
and a reserved-alias citation pointing at the wrong rule. The scenarios now
provide matching release/outside-source inputs, app calls the dependency whose
signature is mutated, and the alias case cites the reservation rule. The reviewer
verified those fixes and found no remaining blocker in this consolidation.
Concrete fixture manifests and RFC TOML blocks were syntax-audited separately;
no package resolution, fetching, semantic verdict or cache behavior was executed.

The separate fresh review of the Scope companion found no blocking semantic
contradiction. Its coverage recommendation added exact indexed Needs, a wrong
index, ambiguous lookup, and transfer of a provider through a helper before exit.
These distinguish Needs from a pinned token. The incidental provenance placement
that pr-check attributed to the preceding for-loop rule was also corrected.
