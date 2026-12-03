# 17. Packages, manifests and dependencies (proposed)

Proposed by [RFC 0006](../design/rfcs/0006-code-organization.md), consolidating
the earlier package design and RFC 0001. These rules describe source
distribution and checked crate edges; no package manager is implemented here.
The RFC specifies the manifest tables and identifies remaining wire formats.

## Manifests and crate selection

r[pkg.manifest]
A package has one declarative Proverb.toml, with manifest-version = 1 and
a package table. Its name is a source identifier other than std or a reserved
path keyword. Distributed packages declare a canonical identity and version;
unpublished local packages may omit them. Unknown semantic keys, wrong value
types and unsupported format versions are errors; metadata is uninterpreted
user data. Reading a manifest executes no code. Proverb.lock is a separate
generated graph. Filename casing is exact; lowercase files are not aliases.

r[pkg.root]
A package command reads the manifest in its explicitly selected directory,
or the current directory, without searching parents. A virtual workspace root
may instead have only a workspace table. Existing explicit loose-source/core
commands remain separate: they neither discover manifests in ancestors nor
fetch imports inferred from source names. A manifest-editing command requires
a manifest at its selected root.

r[pkg.source]
Each crate has one root relative to its package manifest; explicit mod
declarations determine its source tree. An undeclared file is not a module.
Crate roots and module files must remain inside their package and may not
cross a nested package's manifest boundary, including through symlinks.
Another package is accessed through a dependency on its library, never by
loading its source as a child module. Repository co-location grants no access.

r[pkg.target]
A package contains at most one library crate, plus any number of binary and
integration-test crates. Conventional roots follow org.targets. Explicit
crates entries name kind and root; an explicit library replaces the inferred
library, and an explicit binary/test with the same name replaces that inferred
target. Two explicit libraries, duplicate target identities or two inferred
roots for one target are errors. Unit tests are a test-configured build of
their owning crate, not an additional published library. External source
dependencies select the sole library; a binary-only package is not importable.
Only selected binaries require executable-entry eligibility. A library build
does not build unrelated sibling binaries or tests.

r[pkg.crate.dependencies]
The package dependencies table declares source requirements. A crate's
dependencies table maps local source aliases to those requirements, or to
its package's library using local-crate. Only requirements named by selected
crate edges participate in the build graph; bodies and runtime reachability
do not determine whether a declared edge exists. An alias must be unique in that crate and may
not shadow std, crate, self or super. A table's presence, even empty, disables
default edges for that crate. With no explicit table, the library inherits
the package dependencies as shorthand; a sole binary in a package without a
library does likewise. Other binaries inherit no external catalogue entries.
Absent an explicit table, binaries and integration tests get a private edge
to their own package's library under package.name. There is no implicit
dependency between workspace members. A missing requirement or an attempt to
target a sibling binary is an error. The checked crate graph must be acyclic.

r[pkg.dev-dependencies]
The package dev-dependencies table declares additional direct library edges
available only while checking that package's unit/integration tests. An alias
colliding with a normal edge is rejected rather than shadowing it. Normal
library artifacts and downstream consumers do not inherit these edges. Test
builds retain normal crate edges; integration targets use the normal library
artifact and cannot make its cfg(test) declarations visible. Development edges
are private and cannot authorize normal API exposure. Test filters do not
exclude active bodies or their declared dependency requirements from checking.

r[pkg.import]
Source paths use the consuming crate's direct aliases, not repository URLs,
the provider's package name or all fetched transitive packages. Each external
edge resolves to the selected package's sole library. crate:: names the current
crate; a binary reaches its library through its library edge. Re-exports
preserve the defining identity and follow ordinary visibility rules. A package
catalogue entry alone does not insert an alias into an explicit crate table.

## Identity, discovery and acquisition

r[pkg.identity]
A distributed package identity is authority/package-path, distinct from its
local alias, selected release/revision, digest and acquisition URL. For the
GitHub provider, github.com/OWNER/REPO names the repository-root package;
additional components name the exact package subdirectory within that repo.
The repository prefix is exactly OWNER/REPO, not a boundary found by probing.
An independent domain may authorize an explicit repository and subdirectory.
Different identities are not merged because their suffixes or contents match.

r[pkg.identity.nominal]
A declaration's identity retains its resolved package instance, defining crate
and declaration identity. Sibling crates remain distinct; aliases and public
re-exports do not clone declarations. Moving a checkout or editing a body does
not create a new nominal type. Local identity-less packages are graph locations,
not short names or source-content hashes. Canonical local path equivalence must
be determined before graph construction; symbol names never include a user's
absolute checkout/cache path. Digests and target/configuration belong to the
appropriate artifact dependencies, not a substitute nominal-name scheme.

r[pkg.identity.declaration]
A fetched manifest must declare the requested identity. Its source must also
be authorized by the hosting-provider mapping, authenticated authority discovery
or an explicit root source override. Self-declaration and an ordinary redirect
do not establish naming authority. Credentials stay in transport configuration,
never in identities or committed manifests/locks. Authentication failure never
falls back to an unrelated public package with the same short name.

r[pkg.path]
A path source is relative to the declaring manifest. A local checkout may use
sibling paths. Inside a fetched repository, a path edge selects a package from
that same repository snapshot, including its declared distributed identity;
it cannot escape to the consumer's filesystem. The path imposes that exact
snapshot on the selected sibling. A separate identity/version edge may select
a different revision from the same repo. If both require the same package
identity at incompatible snapshots, resolution reports the conflict.

r[pkg.discovery]
GitHub identities use the fixed repository/subdirectory mapping. Other Git
providers require an explicit authorized source or their specified mapping.
Independent authorities may use authenticated HTTPS metadata naming the exact
identity, Git repository and package subdirectory; a static document suffices.
A locator is not a new identity. Conflicting authorized mappings are errors,
not a choice made by fetch order. No central registry or global short-name
search is required. The versioned discovery wire format is separate work.

r[pkg.git]
A remote dependency has exactly one selector: version requirement, exact tag,
branch or full revision. Optional explicit Git URL/subdirectory fields constrain
its authorized location; they cannot override identity authority. Tag and branch
names resolve to locked commits and source digests. An ordinary build preserves
a satisfying lock even when a tag moves or a branch advances. Tag/rev selectors
are never silently reinterpreted as compatible version ranges.

r[pkg.git.releases]
A version requirement discovers Git release tags using vVERSION for a package
at the repository root, or SUBDIRECTORY/vVERSION for a nested package, with
the exact slash-separated package subdirectory. The manifest at the selected
commit must match both requested identity and tag version. Irrelevant tags
are not candidates; a candidate with mismatching metadata is diagnosed.
Version ranges are available over Git without waiting for a registry.

r[pkg.fetch]
Initial acquisition materializes the repository source tree at each required
commit in a shared Git cache; it need not download the repository's entire
history. Package selection and versioning remain independent of this acquisition
unit. Packages sharing a repository/commit reuse source; packages selecting
different commits use distinct immutable snapshots without forcing lockstep
versions. Fetching a tree neither adds graph edges nor resolves/builds every
package, binary or test found in it. Filtered fetching or package archives may
later optimize acquisition while preserving selected inputs and path semantics.

## Resolution, locking and workspaces

r[pkg.resolve]
One root graph selects at most one instance of each canonical package identity
and one explicit user-cfg set for it. Every active edge's selector and cfg
requirements must be satisfied; conflicting chains are diagnosed. Public/private
visibility does not permit a second instance or unify types. A satisfying lock
is preferred; otherwise new selection prefers newer eligible releases subject
to the whole graph. update permits explicit reselection and reports necessary
changes. Root target selection determines active edges, not directories fetched.

r[pkg.version]
The initial release grammar supports stable MAJOR.MINOR.PATCH versions with
MAJOR >= 1, exact =VERSION and compatible ^VERSION requirements. A caret admits
versions at least that version and below the next major. Zero-major releases
may still be selected by exact tag/revision; zero-major ranges, prereleases and
additional range operators require a later grammar decision. Version promises
are not proofs of compatibility; every selected implementation is checked.

r[pkg.lock]
One root Proverb.lock records all selected package instances, selectors resolved
to immutable commits/releases, digests, package subdirectories, crate edges,
user cfg and source-location hints. Dependencies' own lockfiles do not constrain
their consumers. A selected target graph must be covered; unused records may
remain without activating their dependencies. Local path inputs are mutable,
and their manifest changes revalidate the graph. A digest mismatch fails rather
than rewriting the lock. Local locations are portable root-relative references,
not absolute cache paths. The exact lock/digest wire encoding is separate work.

r[pkg.lock.locked]
--locked requires an existing sufficient lock and forbids resolution changes;
it may fetch missing locked inputs. A newly selected target missing required
edges from that lock is an error. Authorized hosting-location refreshes may be
kept in a local acquisition cache without changing locked identity, selection,
contents or edges. A lock does not guarantee availability of those contents.

r[pkg.lock.offline]
--offline forbids network discovery and fetching. It may resolve from local
candidate metadata and sources, reporting that only locally known candidates
were considered. Missing required inputs are errors. --frozen combines offline
and locked: no changed resolution and no network acquisition.

r[pkg.workspace]
A workspace explicitly lists member package directories and, when selected
as root, shares one lockfile and cache. It may be a virtual root or also a
package. Membership adds no source aliases, visibility or dependency edges.
Members retain separate manifests, identities and versions. Selecting a member
directly uses that member as root; parent workspace discovery is not implicit.
Selecting a workspace member flag from the explicit workspace root retains the
workspace resolution context. Target selection does not silently select all
other members. Independently named packages may share a repository.

r[pkg.override]
Only the root may explicitly replace a dependency's source, consistently for
that identity across the graph. Override tables in dependencies are ignored by their consumers.
The root override supersedes source selectors while retaining version/cfg
requirements. A path edge does not implicitly override another
edge's remote requirement. An override records replacement provenance and must
declare the same identity; cross-identity substitution is deferred. All resulting
declarations are checked and changed contents receive a new digest. A mirror
with unchanged contents is an acquisition location, not a source patch.

r[pkg.check]
Fetching, checksums and publication do not exempt any selected dependency from
normal source, contract, ownership or proof checking. The resolver passes an
explicit graph to the compiler; compiler workers do not perform network lookup.
No dependency install/build scripts run automatically. Trusted foreign contracts
from the entire selected graph remain visible in the trust inventory. Source
distribution does not authorize trusting remote proof caches or machine code.

r[pkg.cache]
Repository fetches, package instances, crate signatures, module signatures and
item artifacts are separate cache units. A changed package digest alone cannot
invalidate all dependent type/proof checks when their semantic inputs remain
equal. Layout, impl lookup (including absence), proof replay, generated code and
linking retain their own actual dependencies. A private edge does not remove
these requirements. Target facts, cfg and toolchain identity remain cache inputs.

r[pkg.compatibility]
Compatibility includes runtime types, public classes, models, contracts,
permission flows, published laws, client-visible trait implementations and
promised C layouts. Both existing callers and downstream trait implementers
must remain valid; caller variance alone is insufficient for trait contracts.
Release metadata is a publisher claim, not an automatic proof of logical
equivalence. Local aliases may stay unchanged across a source-location move;
changing canonical identity requires an explicit migration and rechecking.

## Dependency visibility

r[mod.dependency.visibility]
Every direct crate edge has a Boolean public attribute, false by default.
Non-Booleans are rejected. std is an implicit public dependency. A private edge
permits internal use of visible declarations but does not authorize exposure.
In explicit mode public belongs to crate edges, not the shared source catalogue;
in shorthand mode a catalogue public field belongs to its single implicit edge.

r[mod.dependency.exposure]
Every external declaration identity in a crate's semantic public surface must
belong to that crate, std or a crate reached through public edges only. Check
all unrestricted pub declarations, including unused ones: runtime types, public
fields, aliases/re-exports, bounds, associated types and client-visible trait
implementations. Another all-public path can authorize the same resolved crate
even if a direct edge is private. A sibling crate's public edges do not grant
authority to this crate. Traverse declaration identities with a visited set.

r[mod.dependency.logical]
The semantic public surface also includes exported models, logical signatures,
contracts, permission types and published laws. Those external identities need
a public path. Ordinary runtime calls and proof-helper uses in bodies do not
expose a dependency. Logical definitions remain opaque outside their defining
module under logic.fn.opaque; checked bodies remain proof-replay metadata.

r[mod.dependency.representation]
A private runtime field and its equally private structural-model field do not
alone expose the field type's dependency. Representation and proof-replay
metadata still retain it. Public class properties and model types remain part
of the semantic surface. External types required by a published C signature
or its complete C layout require a public path even if their source fields
are private. Dependency visibility does not change C publication eligibility.

r[mod.dependency.import]
A direct alias permits naming its target crate's public items regardless of
edge visibility. A transitive public path authorizes metadata exposure, not
an implicit transitive source alias. Inferred external values need no additional
import. A public re-export supplies a usable path through a direct dependency:
a consumer may use codec::Bytes without its own bytes alias. Writing bytes::Bytes
requires that direct alias. Private declarations remain inaccessible.

r[mod.dependency.identity]
Visibility and re-exports preserve the resolved defining crate and package
instance of every type, logical declaration and permission. Equal names or
layouts do not equate identities; aliases to the same instance preserve equality.
The one-instance resolver can reject version conflicts before type checking;
visibility is not an exception to that policy. Distinct local package locations
or distinct distributed identities can still provide noninterchangeable types.
