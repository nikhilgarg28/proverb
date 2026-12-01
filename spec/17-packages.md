# 17. Package management

A package's manifest describes its source and direct dependencies. Resolution
produces a graph of package instances; fetching obtains their source. The
compiler checks that source and uses package signatures as in
[chapter 16](16-modules.md). Publishing, discovery, resolution, and checking
are separate operations. No central registry is required.

This chapter specifies the package model, including the requirements on a
registry when one is supported. Git and local source are the initial delivery
mechanisms. A package name's authority is independent of the server that
stores its source. Protocol encodings and extensions still awaiting design
are listed in the [design record](../design/package-management.md#remaining-work).

## Manifest and source

r[pkg.manifest]
The manifest is declarative TOML in `Proverb.toml`, with an explicit manifest
format version. Reading a manifest does not execute code. An unsupported
format version is an error, not permission to interpret it as another version.

The package description contains a local source name, package version, source
root, library or executable kind, and publication policy. A distributed
package also declares its canonical identity. The package version, manifest
format version, and compiler compatibility requirement are different values.
An unpublished local package need not own a public name.

The local source name is used for self-imports; consumers choose their own
aliases. `mod.std` forbids an ordinary package's local name from being `std`,
as well as forbidding that dependency alias. In loose-source mode the
existing driver derives the self-name from the supplied package directory;
adding a manifest with a different explicit name therefore changes those
self-imports. A fixed self-import root or a derived default name is an
alternative tracked in the package-format issue, not an implicit rule here.

The following illustrates the manifest fields; it does not specify the
complete file grammar, defaults, or extension-key policy:

```toml
manifest-version = 1

[package]
name = "image_tool"
identity = "github.com/acme/image-tool"
version = "0.1.0"
source-root = "src"
kind = "executable"
publish = false

[dependencies]
parser = { package = "acme.dev/parser", tag = "v1.2.0" }
common = { path = "../common" }
```

r[pkg.root]
A package command selects its input directory explicitly, or `.` when none
is given, and reads the manifest there; it does not search parent directories.
Commands that edit or resolve a manifest require one at the selected root.

The existing loose-source forms of `build`, `check`, and `run` remain usable
when no manifest is present. Explicit source-file and `--core file.json`
inputs do not discover a manifest in an ancestor. A loose-source invocation
does not infer dependencies from import names or fetch missing packages.
Its explicitly supplied package roots provide its local input map instead
of manifest dependency discovery.

r[pkg.source]
A package has one explicitly selected source root relative to its manifest.
Its directories define its modules, without a manifest list of individual
modules or files. A nested package with its own manifest is a separate
package, not an additional module tree of the enclosing package.

r[pkg.target]
An executable package has one root entry satisfying
[the executable convention](../design/executable-entry.md), including its
original-signature eligibility checks. A library does not require an entry.
`run` requires an executable; requesting a library artifact does not
synthesize an entry.

Several executables can be separate workspace packages. A target/product
hierarchy within one package is not part of this model.
Whether an executable package may also supply imported modules is a
separate decision in the package-build interface issue.

## Identity and imports

r[pkg.identity]
A distributed package's canonical identity is an authority-qualified path,
written `authority/package-path`. The authority names the service or domain
that controls the namespace. A local import alias, selected version, content
digest, or download URL is not itself that identity. Different canonical
identities are not equated because their final names or source contents match.

`github.com/acme/parser` uses a hosting service's namespace;
`acme.dev/parser` uses an independently controlled namespace. A path may
contain several components, such as nested organization names or a package
within a repository. `provider/namespace/name` is a common form, not a
requirement that every identity contain exactly three components. A registry
may use its domain as the authority, or serve source for an independent
authority that delegates to it. Mirrors do not acquire naming authority.

r[pkg.identity.nominal]
The identity of a nominal type, interface, logical declaration, or permission
includes its defining package instance. Two different package identities do
not provide interchangeable declarations by matching spelling or layout.
Import aliases do not create new package instances, and edits to a local
package's bodies do not create a new nominal identity.

A selected package instance associates identity with a resolution, such as a
release or locked revision. The initial resolver admits one instance of each
identity. Internal representations must distinguish identity, selection, and
content so that this restriction is not built into nominal-name storage.
An unpublished local instance is identified within the root graph by its
package location, not by its short name or by a content hash.
The location identity's representation, path equivalence, and treatment of
identity-less siblings in fetched repositories remain explicit format
decisions. This statement does not select an absolute machine path as a
portable nominal identifier or symbol name.

r[pkg.identity.declaration]
A fetched package's manifest must declare the canonical identity requested
for it unless the root explicitly records an identity substitution. A
repository's self-declaration is not authorization to serve a name: the
authority's discovery mapping, hosting-provider mapping, or an explicit
root override must also authorize that source.

r[pkg.import]
Dependency-table keys are local package aliases usable at the start of an
import path. A package may directly import itself under its local source
name, `std`, and its declared direct dependencies; transitive dependencies
are not implicitly importable. Dependency aliases must not collide with the
package's own name or the reserved name `std`.

For the manifest above, `import parser::tokens;` refers to a module of
`acme.dev/parser`. Another package can choose a different alias for the same
dependency. Two different dependencies ending in `parser` can use distinct
aliases. The package's own `name` does not override its consumers' aliases.
This changes package-root lookup, not module visibility or the prohibition on
re-exports in [mod.vis.local](16-modules.md).

A transitive package's public type may still occur in a direct dependency's
public signature. A consumer can hold such an inferred value without having
an import alias for its defining package. It cannot spell a path into that
package or import an interface's module without declaring the direct edge;
method lookup still follows `mod.method.own` and `mod.method.outside`.
No implicit public-dependency or re-export mechanism is introduced. Error
messages use the local alias when available and otherwise identify the
declaration through its provenance as described in the diagnostics record.

## Sources and discovery

r[pkg.path]
A local dependency path is resolved relative to the manifest declaring it,
not the process's working directory. Fetching a remote package cannot use a
relative path to read arbitrary directories on the consumer's machine: its
relative dependencies must belong to the fetched source tree, or resolve
through an explicit root override.

Local development can use sibling paths outside the package directory. A
repository containing several packages can select them by package subdirectory
and include their local relationships within that fetched tree. Publication
imposes additional requirements below.

r[pkg.discovery]
An authority may delegate a package identity to a Git repository and package
subdirectory through authenticated HTTPS discovery metadata. A supported
hosting-provider mapping may locate its own packages directly. Discovery
must authorize the requested identity; neither an unrelated repository's
manifest nor an ordinary download redirect equates two identities.

A mapping can be a static document; it needs no database or running package
server. This is illustrative metadata, not the final endpoint or wire format:

```json
{
  "package": "acme.dev/parser",
  "git": "https://github.com/acme/parser.git"
}
```

The default GitHub mapping for `github.com/acme/parser` locates
`https://github.com/acme/parser.git`. Explicit Git sources support other
hosting services and private or self-hosted repositories without requiring
a public registry. Credentials belong to transport configuration, not to
package identities or committed manifests and lockfiles. Authentication
failure must not cause a search for a public package with the same short name.

r[pkg.git]
A Git dependency selects a tag, branch, or exact revision explicitly. A
resolved tag or branch is locked to its full commit identity and content
digest. An ordinary build does not follow a moved tag or advancing branch
when its existing lock selection satisfies the manifest.

Git selects source; the compiler and package manager still read the
package's own manifest, dependencies, and version. A tag's name alone is not
evidence that a package is checked or compatible with another release.

## Resolution and versions

r[pkg.resolve]
Resolution selects one instance per canonical package identity satisfying
all active dependency requirements. If no such selection exists, resolution
fails and identifies the conflicting dependency chains; it does not choose
one requirement arbitrarily or silently install a second instance of the
same identity. Package cycles are rejected by [mod.cycles](16-modules.md).

r[pkg.resolve.preference]
An existing lock selection that satisfies the active requirements is
preferred to newer candidates. New selections prefer newer eligible
releases subject to the whole graph's constraints rather than just one
edge; this does not prescribe a particular search algorithm. `update` explicitly permits
reselection in its requested scope, including necessary dependent
adjustments, and reports the changes.

r[pkg.version]
Release requirements distinguish an exact version from a compatible range.
For a stable major version, `=1.4.2` admits only `1.4.2`, and `^1.4.0`
admits stable releases at least `1.4.0` and below `2.0.0`; a resolver must
not substitute an out-of-range version to resolve a conflict.

Exact Git selections precede range resolution in the implementation plan.
Zero-major, prerelease, and other version grammar details need the separate
resolution design listed in the record; this example does not settle them.

r[pkg.compatibility]
A source-compatible release preserves valid uses of the public source
contract, including types, visibility, classes, models, required proofs,
returned guarantees, permission flows, and interface implementations,
together with promised extern layouts. A formerly valid caller or
implementation invalidated by a declaration change is a counterexample to
compatibility, even when the erased runtime signatures match.

Strengthening an ordinary function's `needs` or weakening its `gives` can
invalidate its callers. Semantic versioning is a publisher's promise of
compatibility, not an automatic compiler verdict. The resolver does not prove
arbitrary logical implication between releases. Consumers and dependencies
are checked against the declarations actually selected. Internal ABI choices
are not made public promises by package versioning.

The caller variance above describes an ordinary callable function. A public
interface also constrains downstream implementations: weakening a member's
`needs` can demand more inputs from implementations, and strengthening its
`gives` can demand stronger proofs from them. Compatibility must account for
both callers and implementers, not apply the caller test to interfaces.
Public class changes, type-model changes, and new variants of an exhaustively
matched public enum can also invalidate consumers. A future signature-diff
tool can expose declaration changes, but mechanically detecting a change is
not a general proof that changed propositions are compatible. The package
resolution issue tracks that tool and its treatment of unproved equivalence.

## Lockfiles, integrity, and offline use

r[pkg.lock]
`Proverb.lock` records the resolved dependency graph: canonical identities,
selected releases or exact revisions, source locations and subdirectories,
content digests for fetched immutable inputs, and dependency edges. A partial
record of only direct dependencies does not constitute a lock of the graph.

Local path packages are identified as mutable inputs with their locations and
dependency edges; a lockfile does not freeze edits to their source. Changes
to their manifests require the graph to be checked again. The file is
generated, versioned, and contains no credentials. Its precise encoding and
content-digest scheme remain separate format work.

Source locations are acquisition hints, distinct from the identity,
selection, contents, and dependency edges that determine a resolution.
Changing only an authorized acquisition location does not select a new
package instance. Local path locations must be recorded portably relative
to the root, not as machine-specific checkout or cache directory names;
path normalization and symlink equivalence remain format decisions.

r[pkg.lock.root]
One root lockfile governs a build's entire selected graph. A dependency's
own lockfile does not constrain its consumer. Packages intended as libraries
can commit lockfiles for their own development and tests just as executable
packages can; those files do not select versions for downstream users.

r[pkg.lock.locked]
`--locked` requires an existing lockfile sufficient for the requested graph
and rejects any operation that would change its resolutions. It may fetch
the exact locked inputs if they are not cached.

A hosting move may be followed through authorized discovery while keeping
the same locked identity, selection, contents, and edges. `--locked` leaves
the committed lockfile unchanged: refreshed location hints can be kept in
the local acquisition cache. If the preserved input is unavailable, the
operation fails. `--frozen` additionally forbids consulting the network to
discover or fetch it.

r[pkg.lock.offline]
`--offline` forbids network access during discovery, resolution, and source
fetching. It may resolve or update a lock using available local information;
if a required input is unavailable locally, it fails rather than fetching it.

An offline selection uses only the locally known candidates and must report
that scope. It must not claim to have selected the newest release available
from the authority when it has not queried that authority. The same
unlocked requirements can resolve differently with different cached data.

r[pkg.lock.frozen]
`--frozen` applies both `--locked` and `--offline`: the operation may neither
change the locked resolutions nor obtain missing inputs from the network.

r[pkg.integrity]
Fetched source must match the content digest recorded for the selected
immutable input. A mismatch is an error; a build must not accept it by
rewriting the lockfile, choosing another package, or treating the changed
content as the same locked release.

A digest binds selected bytes; it does not prove the publisher's identity,
the source's correctness, or the consistency of first-time resolutions for
different users. Existing locks and caches preserve prior selections, not a
global transparency log. Domain ownership and repository access govern new
resolutions until a stronger publication protocol is designed.

r[pkg.vendor]
Vendoring materializes the locked source graph for subsequent local builds
while preserving package identities and integrity checks. A vendor directory
does not implicitly authorize patched content or a different dependency
graph. Local source edits and explicit overrides are different inputs.

## Workspaces and overrides

r[pkg.workspace]
A workspace explicitly lists its member packages and uses a shared root
lockfile and build cache when selected as the root. Membership does not
itself add dependency edges or grant access to another member's names.

Workspace membership is declared at the workspace root. A command must select
that root to use its graph; membership does not introduce an implicit search
through parent directories. Member-selection flags and virtual-root syntax
are separate interface work. A root can also be a package.

r[pkg.override]
Only the selected root may override a dependency's source, with an explicit
mapping recorded in the resolution. Overrides inside dependencies do not
affect their consumers. A fork or patch that changes content is an override,
not a mirror; it must not reuse an unchanged content digest.

An override replaces the source for the named identity consistently across
the root graph; it is not an implicit equivalence between the replacement's
identity and every use of the original. Checks run against the replacement's
actual declarations. Overrides must be visible in dependency reports.
If a replacement declares a different identity, the root must explicitly
name that substitution and the resolution must record both identities;
the source locator alone cannot imply it.

r[pkg.dev-dependencies]
Development dependencies participate in the selected package's development
or test graph, not in the ordinary graph of consumers of that package. They
do not grant an ordinary library body access to undeclared dependencies.

## Toolchains, checking, and native dependencies

r[pkg.toolchain]
A package's minimum compiler requirement constrains whether a selected
compiler may build it. An exact root toolchain pin selects the toolchain for
that root; a dependency's pin cannot replace the consumer's compiler or
standard library. An incompatible minimum is reported, not bypassed.

Toolchain pinning is separate from package versioning and locking. A source
lock does not by itself pin the compiler, target, C compiler, linker, system
headers, or system libraries, nor promise identical machine-code outputs.
The standard library is toolchain-provided `std`, not an ordinary registry
dependency that can shadow the trusted standard library.

r[pkg.check]
Fetching source, verifying its digest, or obtaining it from a registry does
not exempt any selected package from normal elaboration, core checking, or
proof checking. A package signature describes declarations; it is not an
unchecked assertion that their implementations satisfy those declarations.

The initial distribution unit contains source compiled locally. Stored proofs
must be checked before use. Native artifact distribution and remotely supplied
verification caches require a separate design; they are not authorized by a
source checksum. Existing trusted standard-library rules and imported C
contracts remain the explicit trust boundaries.
Valid local checking results may be reused under the compiler's ordinary
dependency-based cache rules; this is different from trusting a publisher's
claim that its package has been checked.

Fetched packages can contribute new trusted C declarations to the program's
assumptions even when all checkable code passes. The build's trusted-contract
report covers the complete selected graph, grouped by canonical package
identity and selection, with each declaration's source location, contract,
frame assumption, and stated `trusted` reason. Dependency updates expose
added, removed, and changed declarations; graph metadata carries the same
inventory. An unchanged package name does not imply an unchanged trusted
base. This extends the reporting requirement of `assumed.c-contracts` to
the graph; root admission policy is a separate decision.

The special privileges of `mod.std.pending` and `mod.std.trusted` belong to
the selected toolchain's `std` instance, not to arbitrary source named `std`.
The existing `--std <dir>` option is an explicit root invocation choice;
a dependency manifest cannot select it or replace that privileged instance.

r[pkg.cache]
Dependency management must preserve declaration-based checking: changing a
local package's body without changing declarations used by its consumers
does not invalidate those consumers' checking results merely because the
package's source digest changed. Generated code and linking are invalidated
when their own inputs change.

The resolver supplies explicit package identities and edges to the compiler;
individual compiler workers do not perform network discovery. Package-level
fetching and hashing do not make the package the unit of checking. Cached
compiler results distinguish the relevant compiler, target, options, source,
and declaration dependencies. This does not authorize trusting foreign caches.

r[pkg.native]
A package requiring native headers or libraries must describe those build
requirements explicitly. A Proverb binding package alone does not supply or
install the native library. Package management must not silently install
operating-system packages or treat a matching library name as proof of a
matching C contract or ABI.

Header validation, imported contracts, and `extern` publication remain as in
[chapter 11](11-trust-and-c.md). Only extern interfaces promise the target C
ABI; neither a manifest nor a package boundary requires all internal code to
use it. Exact declarative native-build fields remain separate design work.

r[pkg.scripts]
Dependency manifests cannot arrange arbitrary install or build hooks to run
automatically. A root may invoke a generator explicitly, but fetching or
building a dependency must not execute a generator merely because the
dependency asks for it.

r[pkg.profile]
Build profile, code-generation backend, and emitted artifact are separate
choices. Selecting `dev` or `release`, or changing backend, must not disable
proof or package identity checking or change the specified overflow
behavior. Artifact selection must continue to apply the existing entry
and extern rules.

r[pkg.timings]
When build timings are requested, dependency discovery, resolution, and
fetching are distinguishable from compiler stages, including erasure and
each backend's code generation. External C compilation and linking costs
are reported when performed. Program execution is outside the build total.

Parallel-stage wall times need not sum to total elapsed time. Reports must
identify skipped or cached work rather than imply that it was executed.

## Hosting changes and ownership

r[pkg.migration.location]
An authority may change the authorized repository or download location while
preserving a package's identity. A previously locked immutable selection must
still have the same selected contents; a location change cannot substitute
a new release for it.

For example, `acme.dev/parser` can move from a repository on one host to
another by updating its discovery mapping. Previously locked commits must
remain obtainable through preserved history, a cache, or vendored source.
Discovery and lock metadata may need refreshing, but consumers need not
rename the package. A lockfile does not guarantee continued availability.

r[pkg.migration.identity]
Changing the canonical authority or package path changes identity. A
migration notice may recommend a successor but does not automatically alter
builds or equate the two packages. Adoption requires an explicit root change
and rechecking the resulting graph, including transitive uses of the old name.

Local aliases can stay unchanged during such a migration. A root that needs
all edges redirected must record that replacement explicitly; changing one
direct edge does not merge the old and new declarations. Seamless renaming
through an opaque permanent identifier or signed identity handoff is deferred.

r[pkg.ownership]
A package's namespace is not the list of its current maintainers. A registry
can transfer publication or administration rights without renaming the
package, but must authorize and record the transfer and must not allow it to
rewrite existing releases.

Transfers known to the registry are visible in metadata and dependency-update
reports. Arbitrary Git hosting does not necessarily expose equivalent
ownership events; tooling must not claim to detect all of them. An independent
domain must remain controlled to retain its naming authority. A domain-based
name is not a permanent cryptographic publisher identity.

## Registry distribution and publishing

r[pkg.registry]
A registry stores immutable release source archives and metadata for scoped
package identities, not merely mutable repository links. Resolution preserves
the explicitly selected authority: a missing or inaccessible private package
must not fall back to an unrelated public namespace with the same name.

Public, private, and self-hosted registries can coexist with direct Git
distribution. An official registry, package search index, or mirror is
optional infrastructure. Discovery can delegate downloading to a registry
without changing the canonical authority. A search index does not allocate
names merely by indexing them.

r[pkg.publish]
Publication must honor the package's publication policy. An official-registry
release must be buildable from its inspected source archive and declared
registry runtime dependencies, without the publisher's local paths or root
overrides. A publication dry run must check that packaged input, not just the
publisher's working directory. An already published release cannot be replaced.

The initial official-registry policy requires the runtime dependency closure
to consist of registry releases. Git-only distribution remains supported
separately. A source archive retains any identity whose authority authorized
that registry; publishing the same code under a new registry-qualified name
instead is an identity migration. Development dependency and native-platform
publication details remain part of the registry design.

r[pkg.yank]
Yanking a registry release excludes it from new selections without deleting
the bytes required by existing locked graphs. A locked build may keep using
that release; a normal update may not newly select it.

## Command surface

The command families below describe the interface. Flags for protocol
credentials, workspace selection, toolchain configuration, and native
dependencies need their own interface design; the table is not a complete
CLI grammar. Commands whose prerequisites are not implemented report that
limitation rather than silently ignoring a manifest or option.

| Command | Operation |
|---|---|
| `proverb init` | Create a manifest and source layout |
| `proverb add parser --git URL --tag v1.2.0` | Declare a direct Git dependency under a local alias |
| `proverb add common --path ../common` | Declare a local dependency |
| `proverb check` / `proverb c` | Check the selected source graph |
| `proverb build` / `proverb b` | Check and build it; `--profile`, `--backend`, and `--emit` select independently |
| `proverb run` / `proverb r` | Build an executable and forward its process status |
| `proverb update parser` | Reconsider the named dependency's locked selection and report graph changes |
| `proverb tree` | Show the selected dependency graph, identities, aliases, and overrides |
| `proverb metadata --json` | Expose the same graph as versioned machine-readable data |
| `proverb build --locked` | Fetch if needed, but preserve locked resolutions |
| `proverb build --offline` | Use only local discovery data and source |
| `proverb build --frozen` | Preserve the lock and prohibit network access |
| `proverb vendor` | Materialize the locked source graph |
| `proverb publish --dry-run` | Inspect and check the packaged registry input without uploading it |

`--core` remains an explicit checked-core input mode, not a manifest field
or package source kind. Package builds are source builds. The exact spellings
of additional migration and registry commands are not specified here.
