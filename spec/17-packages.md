# 17. Packages, manifests and dependencies (proposed)

Proposed by [RFC 0006](../design/rfcs/0006-code-organization.md), consolidating
the earlier package design and RFC 0001. These rules describe source
distribution and checked crate edges; no package manager is implemented here.
The RFC specifies the manifest tables and identifies remaining wire formats.

## Manifests and crate selection

r[pkg.manifest]
A package has one declarative Proverb.toml, with optional manifest-version = 1 and
a package table. A nonempty package name starts with a Unicode XID_Start
character or underscore; later characters may be Unicode XID_Continue,
hyphens or underscores. Distribution names are distinct
from source identifiers: hyphens become underscores in inferred crate names
and dependency aliases. A resulting source name must be a valid non-reserved
identifier; otherwise an explicit valid target name or alias is required.
Distributed packages declare a canonical identity and version;
unpublished local packages may omit them. A declared package version is a full
SemVer version under pkg.version, including permitted prerelease/build metadata.
Omitting manifest-version selects version 1. Unknown or unused keys produce a
warning and have no semantic effect. Wrong types or invalid values for known
fields, unsupported format versions, and recognized but unsupported behavioral
forms are errors; in particular arbitrary build hooks, local-crate and dependency catalogue
references and the retired overrides table are not enabled by ignoring their keys. package.metadata and
workspace.metadata are uninterpreted user tables, without unused-key warnings.
Reading a manifest executes no code. Proverb.lock is a separate
generated graph. Filename casing is exact; lowercase files are not aliases.

r[pkg.metadata]
Package authors, keywords and categories are string lists. Description, license,
license-file, repository, homepage and documentation are strings; readme is a
string path or Boolean. False disables README discovery; true selects README.md. An omitted readme
discovers README.md, README.txt, then README if present, without requiring one. license-file and an explicit
readme path are relative to the declaring package, except when inherited under
pkg.workspace.inheritance. These descriptive fields create no dependency,
permission or executable action. Package publish is Boolean, default true:
false opts out of future publication commands, without prohibiting Git acquisition.
True never publishes automatically, supplies missing distributed identity/version,
or defines a registry protocol. Registry allowlists and archive include/exclude
rules remain deferred; unsupported behavioral fields are diagnosed.

r[pkg.root]
A package command accepts --manifest-path to select an exact Proverb.toml file;
a relative path is relative to the invocation directory. A missing, unreadable or
invalid explicitly selected manifest is an error, with no fallback. Otherwise,
starting from the current directory (or an explicitly selected package directory),
search ancestors for the nearest Proverb.toml. Stop at the first manifest; an
invalid or unreadable nearer manifest is an error, not permission to skip to an
outer project. No manifest found is an error. Exact filename casing still applies.
A virtual workspace root may have only a workspace table. Determine the owning
workspace separately under pkg.workspace.root; manifest selection does not detach
a member from that workspace.

Manifest-editing package commands use the same discovery and edit the selected
package manifest. At a virtual workspace with no selected package, a command
requiring a package reports that a member must be selected; it does not choose an
arbitrary member or an outer package. Existing explicit loose-source/core modes
remain separate: they neither discover package manifests nor fetch imports inferred
from source names. Reading a dependency manifest does not restart command-root
discovery or replace the consuming command's resolution context.

r[pkg.source]
Each crate has one root relative to its package manifest; explicit mod
declarations determine its source tree. An undeclared file is not a module.
Crate roots and module files must remain inside their package and may not
cross a nested package's manifest boundary, including through symlinks.
Another package is accessed through a dependency on its library, never by
loading its source as a child module. Repository co-location grants no access. Explicitly task-owned generated modules
are admitted only through the provenance-preserving output-reference mechanism
under pkg.build-task.outputs, not ordinary file-based module discovery. That
exception cannot designate arbitrary external files or another package's source.

r[pkg.target]
A package contains at most one library crate, plus any number of binary and
integration-test crates. Conventional roots follow org.targets. Explicit
targets use [lib], [[bin]] and [[test]], with name and path fields. An explicit
library replaces the inferred library; a binary/test entry replaces the inferred
target of the same kind and name; an inferred target whose source path is already
used by an explicit target of that kind is not added again. Target identity is (kind, name): a library,
binary and integration test may share a name. Duplicate identities and two
inferred roots for one identity are errors; a second [lib] is invalid TOML.
The library and src/main.prvb binary default to the package name (hyphens are
normalized for the library's source name); other names come from filenames.
Explicit library names must be source identifiers. Each [[bin]] and [[test]]
requires name; the [lib] name is optional. An omitted path requires a unique
conventional source for that target; otherwise path must be supplied.
Package autolib, autobins and autotests are Boolean, default true; false disables
inference for that kind without disabling explicitly listed targets. Unit tests are a test-configured build of
their owning crate, not an additional published library. External source
dependencies select the sole library; a binary-only package is not importable.
Only selected binaries require executable-entry eligibility. A library build
does not build unrelated sibling binaries or tests.

r[pkg.crate.dependencies]
The package dependencies table declares ordinary external requirements shared by
every crate in that package. lib.dependencies, bin.dependencies and test.dependencies
add requirements only for their owning crate, using the same source-entry syntax
(path, or package and a source selector). A crate's external requirements are the
union of shared and crate-local declarations. An absent or empty crate table adds
nothing; neither suppresses shared requirements. There is no subtraction or
replacement mode. Requirements for an unselected sibling crate do not enter the
selected build merely because they share a manifest. Selecting a crate still
includes its transitive library dependencies. Bodies and runtime reachability
do not determine whether a declared edge exists. Features and exact cfg requests
apply only through active build edges under their rules. Platform and optional
selection further constrain activation, without changing declaration scope.

An entry may instead inherit a workspace source definition under
pkg.workspace.inheritance; expansion occurs before dependency scope validation.
Entry keys are source aliases; hyphens normalize to underscores before lookup.
Distinct keys that normalize to the same alias are errors, and aliases cannot
shadow std, crate, self or super. Every external entry contains its source
requirement directly or explicitly inherits it with workspace=true;
dependency="CATALOGUE_KEY" is not supported. Shared/local
repetition is rejected under pkg.crate.dependency-keys; platform-qualified
repetition follows pkg.target-dependencies.unique. Workspace source definitions
are not shared package edges. Entries never silently override one another.

The own-library dependency is automatic under pkg.crate.own-library; local-crate
entries are not supported, including entries introducing an additional alias.
Use the library target name in source. An ordinary source requirement resolving
to the consuming package instance is also rejected as explicit own-library
configuration, including a crate-local path back to that package. This is an
identity check, not a claim that a binary-to-library edge forms a crate cycle.
Report the source entry and suggest removing it and using the automatic library
alias (or crate paths within the library itself). A different resolved release
instance of the same canonical package remains an external dependency. There is
no implicit dependency between workspace members. The checked crate graph is
acyclic independently of this same-instance restriction.

r[pkg.crate.dependency-keys]
An unconditional package dependencies table and an unconditional lib.dependencies,
bin.dependencies or test.dependencies table in that package must not declare the
same key. This is a manifest error even for identical entries, disabled optional
requirements or an unselected crate; there is no source, feature, cfg, optionality
or visibility merge for that repeated key. The diagnostic identifies both
declarations and suggests moving the shared requirement into each crate that
needs a crate-specific declaration. Different crate-local tables may use the same
key independently when it is absent from the shared table. Distinct keys may
refer to the same package, subject to existing normalized-alias rules. Version
resolution, exact cfg agreement and feature union still apply to the resulting
graph: per-crate requests do not create independent configurations of one
dependency instance in the same build context. Platform-qualified repetition
follows pkg.target-dependencies.unique. Collisions with the automatic own-library
alias follow pkg.crate.own-library.alias. Normal/dev composition follows
pkg.dev-dependencies.alias.

r[pkg.crate.own-library]
When a package has a library, each selected binary or integration-test crate
automatically has a direct dependency on that library, under its library target
name. There is no manifest entry or public/feature/cfg setting for this edge.
Explicit, empty and absent crate dependency tables do not remove or
change this edge; there is no opt-out. A package without a library gets no such
edge, and the library itself, including its unit-test build, gets no self-edge.
The library and its active transitive requirements are included in the selected
build and checked even when the consuming source never uses the library alias.
This edge supplies only the library alias, not direct aliases for its dependencies.
It grants access through the library's public API, never private or pub(crate)
items; shared package membership grants no additional item visibility. Public
signatures in the consuming executable require no public-dependency authorization
under mod.dependency.exposure. The library's own API is checked independently;
its private dependencies do not become direct aliases in the consumer.
The dependency is the normal library build with test unset, even when the consumer
is a binary unit test or integration test. Same-package feature/cfg rules apply;
the edge adds no independent default-feature request. The normal library and its
unit-test build remain distinct configuration artifacts. An explicit external
requirement cannot replace the automatic edge under pkg.crate.own-library.alias.

r[pkg.crate.own-library.alias]
In each selected binary or integration-test crate with an own-library edge, the
normalized library alias is reserved. An external declaration with that alias is
an error before body checking, even if the alias is unused or the declaration is
optional and disabled. Count declarations whose platform selectors match and
whose dependency kind is directly available to that consumer, including inherited
shared declarations. Report the library and conflicting declaration and suggest
renaming the external alias or the library target. An off-platform declaration,
an unavailable dev declaration or a declaration confined to an unselected crate
does not collide in this selected graph. A library's own normal/unit-test build
has no own-library alias to reserve. Existing unconditional shared/local duplicate
validation still applies independently. Ordinary normal/dev alias composition
follows pkg.dev-dependencies.alias and cannot replace the own-library edge.

r[pkg.optional-dependencies]
An ordinary source requirement may set the Boolean optional field, default false.
An optional requirement contributes a build edge only when activated by its
consuming package's features under cfg.feature-forwarding. Activation conjoins
with crate-edge and platform selection: it neither inserts an omitted crate edge
nor overrides a platform predicate. An inactive optional edge adds no alias,
dependency defaults, explicit feature requests, exact cfg inputs or source/proof
checking. Ordinary non-optional edges do not require feature activation. Source
cfg alone does not activate or deactivate requirements. Dependency activation is
additive within the existing feature context, not a per-caller choice. Development
requirements cannot set optional=true; optional=false is permitted. Optionality
does not change public/private authorization. Whether disabled optional edges
also participate in a broader resolution/lock closure is a separate decision.

r[pkg.target-predicate]
A target table selector is either an exact target identifier or cfg(predicate).
An exact identifier matches the selected target identifier, not a substring or
wildcard. A predicate uses cfg.predicate's Boolean grammar but may read only unix,
windows and its listed target_* facts, with values supplied by the selected
target/toolchain configuration. It cannot read feature, test, debug_assertions,
proc_macro, panic or arbitrary user cfg. Unknown facts/values, unsupported inputs
and malformed predicates are errors even in tables inactive for this build.
Predicates describe the platform of the consuming crate, not the platform running
the command; any target-feature options used are explicit selected inputs.

r[pkg.target-dependencies]
The package tables target.<selector>.dependencies and
target.<selector>.dev-dependencies contain shared source requirements with the
same fields as their unconditional counterparts. A crate may add platform-specific
ordinary requirements in lib.target.<selector>.dependencies or the corresponding
bin.target/test.target table belonging to its target entry. Platform selection
conjoins with crate ownership and optional-dependency activation and, for dev
requirements, test selection. A nonmatching requirement contributes no import
alias, compiled dependency or feature/default request in this build context.
An empty crate table cannot suppress a shared platform requirement.
Matching tables add eligible requirements with distinct keys; repeated keys must
satisfy pkg.target-dependencies.unique. They do not replace unconditional tables
or change visibility. Source cfg does not itself remove a manifest edge.
Platform-inactive requirements still participate in resolution and lock coverage
under pkg.resolve.platforms; acquisition may be needed to obtain their metadata.
This does not activate them for compilation. Repeated aliases must retain one
package/source family under pkg.dependency.sources, even across inactive entries.

r[pkg.target-dependencies.unique]
Platform-qualified declarations may repeat a dependency key for the same package
and source, but for each crate selected in a build/check graph and each dependency
kind available directly to that crate, at most one declaration of the key may
match its selected target. Count declarations inherited from shared tables and
from that crate's own tables; an unconditional declaration always matches.
Evaluate cfg predicates and exact target identifiers under pkg.target-predicate.
Count matching declarations before optional-feature activation, so disabling an
optional dependency cannot hide an overlap. More than one match is an error even
when all entry fields are identical; there is no override, field merge or preferred
table. Identify the crate, selected target and conflicting declaration locations,
and suggest complementary predicates or distinct aliases. No matching declaration
provides no build edge or alias; one provides that complete entry, subject to
ordinary optional/kind selection. The existing normalized-alias rules still apply.

This is a selected-graph check, not a requirement to prove predicate disjointness
for every possible target. An overlap only on another target or in an unselected
crate is not rejected by this rule. Metadata admission and the unconditional
shared/local ban under pkg.crate.dependency-keys still apply independently.
Resolution-only packages are not thereby selected for this build-graph check.
Version resolution and lock coverage retain applicable resolution requirements
across platforms under pkg.resolve.platforms; that retention is not simultaneous
build applicability and may still cause a resolution error despite no overlap.
Development-table overlaps are checked where development edges are directly
available. This rule checks each dependency kind separately. Cross-kind reuse
follows pkg.dev-dependencies.alias; own-library collisions follow
pkg.crate.own-library.alias. Changing package/source behind a key across platform
configurations remains an identity/source decision.

r[pkg.dev-dependencies]
The package dev-dependencies table declares additional direct library edges
available only while checking that package's unit/integration tests. A normal and
development entry may share a key under pkg.dev-dependencies.alias; neither
shadows the other. A normal library's direct alias environment and downstream
consumers do not inherit development edges.
Test builds retain normal crate edges; integration targets use the library with
test unset and cannot make its cfg(test) declarations visible. Active development
requests can nevertheless contribute to that library's dependency feature union
within the test graph under cfg.feature-contexts. A dependency's own development
edges are inactive unless its own tests are selected. Development edges
are private and cannot authorize normal API exposure. Test filters do not
exclude active bodies or their declared dependency requirements from checking.

r[pkg.dev-dependencies.alias]
In a selected crate's test environment, a normal requirement and a development
requirement with the same manifest key may supply one direct alias when they
identify the same package, source and resolved instance. Keep their declaration
origins and kinds: each active entry contributes its own feature/default and
exact cfg requests under their ordinary rules; neither entry overrides the other.
A default opt-out cannot cancel the other entry's default request. Exact cfg
requests must agree. Version requirements follow ordinary resolution, and one
alias cannot bind different selected instances even when their incompatible
release lines may otherwise coexist. Report conflicting origins and selected
identities/configurations. Suggest compatible requirements or distinct aliases
when the conflict is binding otherwise valid different instances. For an exact
cfg conflict on one instance, align the requests; renaming aliases cannot separate
its configuration. Ordinary version-resolution failures retain their own repair
rules, including the compatible-line unification constraint.
Different keys colliding after normalization remain errors under
pkg.crate.dependencies; this permission is for reuse of the same key.

Determine shared/local ownership, platform matching, within-kind uniqueness and
optional activation before composing active normal/dev aliases. A development
edge is non-optional and may supply the alias even when the normal entry is
optional and disabled. It does not activate that normal entry, its associated
local feature or its explicit features/defaults/cfg requests. Eligible feature
forwarding follows cfg.feature-forwarding per declaration. Source/identity
consistency also applies to inactive entries under pkg.dependency.sources; a key
cannot switch package or source family between configurations. The existing unconditional shared/local ban and
platform overlap checks remain in force before optional activation within each
kind. An own-library alias cannot be replaced by normal/dev composition.

Normal production graphs and downstream uses do not activate the development
entry; test-graph requests still join the existing per-instance feature union.
Independent production validation during tests is unchanged. Public authorization
belongs to the normal library edge where required; a private development edge
neither grants nor revokes that authorization. This rule does not widen crate
scope, bypass API checking or change resolution/lock coverage for inactive kinds.

r[pkg.dependency.sources]
For each crate, declarations retained by pkg.resolve.scope which supply the same
raw dependency key, including retained normal/dev and platform alternatives, must
name the same canonical package and source family before build selection. This
includes all root-crate kinds and optional/platform declarations; it does not
acquire or compare excluded nonmember binary/test/dev sources. Ordinary manifest
syntax and shared/local duplicate-key validation still apply to those tables. A local path family is its
canonical package directory; a remote release family is the canonical package's
authorized release source. A Git snapshot family also includes its selector kind
and value (branch, tag, revision or default branch); differing version assertions
are constraints, not new families. Normalize equivalent paths, authorized mirror
locations and revision abbreviations before comparison; a missing git locator is
not a different family from the authorized location it denotes. An explicit Git
locator constrains acquisition, not an alias's authority. Different families need
different aliases even on disjoint platforms. Independently declared same-named
aliases in separate crates need not share a family. This check does not merge
requirements or weaken within-kind uniqueness or normal/dev compatibility rules.

r[pkg.import]
Source paths use the consuming crate's direct aliases, not repository URLs,
the provider's package name or all fetched transitive packages. Each external
edge resolves to the selected package's sole library. crate:: names the current
crate; a binary reaches its library through its library edge. Re-exports
preserve the defining identity and follow ordinary visibility rules. Active
shared requirements provide aliases in every crate, including crates with
additional dependency tables. A sibling's crate-local entry provides no alias.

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
re-exports do not clone declarations. Different selected versions or distinct selected Git snapshots of one
canonical package have distinct nominal declarations, including logical types
and permissions, under pkg.git.instances. Reaching the same selected instance through different edges
preserves identity. Moving a checkout or editing a local body within the same
package instance does not create a new nominal type; selecting a different immutable
Git snapshot follows pkg.git.instances. Local identity-less packages are graph locations,
not short names or source-content hashes. Canonical local path equivalence must
be determined before graph construction; symbol names never include a user's
absolute checkout/cache path. Digests and target/configuration belong to the
appropriate artifact dependencies, not a substitute nominal-name scheme.

r[pkg.identity.declaration]
A fetched manifest must declare the requested identity. Its source must also
be authorized by the hosting-provider mapping, authenticated authority discovery
or an identity-preserving candidate patch authorized by the resolution root. Self-declaration and an ordinary redirect
do not establish naming authority. Credentials stay in transport configuration,
never in identities or committed manifests/locks. Authentication failure never
falls back to an unrelated public package with the same short name.

r[pkg.path]
A path source is relative to the declaring manifest (the workspace root for an
inherited source definition). A local checkout may use
sibling paths. Inside a fetched repository, a path edge selects a package from
that same repository snapshot, including its declared distributed identity;
it cannot escape to the consumer's filesystem. The path imposes that exact
snapshot on the selected sibling. A separate identity/version edge may select
a different revision from the same repo. A coexisting version does not retarget
the path edge: it still selects the sibling from the containing snapshot.
Release-instance coexistence follows pkg.resolve and snapshot identity follows
pkg.git.instances. A path never drifts to another snapshot because its declared
version matches a different release or patch candidate.

r[pkg.discovery]
GitHub identities use the fixed repository/subdirectory mapping. Other Git
providers require an explicit authorized source or their specified mapping.
Independent authorities may use authenticated HTTPS metadata naming the exact
identity, Git repository and package subdirectory; a static document suffices.
A locator is not a new identity. Conflicting authorized mappings are errors,
not a choice made by fetch order. No central registry or global short-name
search is required. The versioned discovery wire format is separate work.

r[pkg.git]
A remote entry names its canonical package and may contain at most one of branch,
tag or rev. A version requirement without those selectors searches release tags
under pkg.git.releases, including when an explicit git locator is present. With a
branch/tag/rev selector, version is an assertion on the selected manifest, not a
request to search a different release. With neither version nor selector, select
the authorized repository's default branch. Optional git/subdirectory fields
constrain the authorized location; they cannot override naming authority.
rev accepts a full commit identifier or an unambiguous hexadecimal abbreviation
in that repository; missing or ambiguous matches fail. Resolve tags to commits,
record full commits and source digests for every snapshot, and retain a satisfying
lock when a tag/default branch/branch advances. Explicit update may resolve moving
selectors again. A failed version assertion reports the selected revision and
actual manifest version; it never falls back to another commit or release.

r[pkg.git.releases]
A version requirement without a branch/tag/rev selector discovers Git release
tags using vVERSION for a package
at the repository root, or SUBDIRECTORY/vVERSION for a nested package, with
the exact slash-separated package subdirectory. The manifest at the selected
commit must match both requested identity and tag version. Irrelevant tags
are not candidates; a candidate with mismatching metadata is diagnosed.
Version ranges are available over Git without waiting for a registry.

r[pkg.git.instances]
Distinct immutable snapshots of one canonical package may coexist even when they
declare the same version; each has its own nominal declarations and permissions.
An unpatched acquisition of the same identity, repository snapshot and package
subdirectory through equivalent selectors shares one instance. An authorized
mirror with identical locked contents changes acquisition only. A fetched path
selects its containing snapshot; it is not unified with another snapshot merely
by matching the version string. Release-range requirements still obey one release
per compatibility line under pkg.resolve; explicit snapshot requirements do not
force that release to move, and do not bypass exact cfg consistency within their
own selected instance. Different feature/cfg requests alone never create instances.
An existing lock's source digest may not be replaced by a moved tag. On fresh
resolution, equal-precedence release candidates with different contents and no
applicable patch preference are ambiguous and diagnosed instead of selected by
fetch order. Explicit snapshot selection or a root patch can resolve that choice.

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
One root resolution graph may select incompatible versions of the same canonical
package as separate instances. Each edge in that graph selects one instance that
satisfies its requirement; a shared eligible version is preferred when requests
can be unified. For version requirements from one canonical package's release
source, each compatibility line must select at most one release. The line key
is (major) when major > 0, (0, minor) when major = 0 and minor > 0, and (0, 0, patch)
otherwise. Prerelease/build suffixes do not change that key; candidate eligibility
still obeys pkg.version. If no graph satisfying this restriction exists, report
the conflicting requirement chains instead of selecting two releases in that
line. Consider permitted alternative releases before reporting a conflict;
broad ranges may select another compatibility line. Private edges and distinct
aliases do not bypass this rule. Explicit snapshot and fetched-path requirements
retain their selected snapshots under pkg.git.instances, independently of release
range unification.
A satisfying lock is retained; otherwise new selection prefers
newer eligible releases subject to graph constraints and compatible-version
unification. A requirement with no eligible instance is an error showing its
dependency chain. Public/private visibility neither forbids coexistence nor
equates types across instances. Feature availability participates in candidate
selection, including requirements retained under pkg.resolve.platforms. Enabled
build features combine only on active requests under cfg.features. Each instance
in a selected build graph has one exact user-cfg set under cfg.inputs; cfg
disagreement alone cannot create another instance. Feature differences combine within a build
context rather than creating per-caller instances.
update permits explicit reselection and reports changed and duplicate versions.
pkg.resolve.scope and pkg.resolve.platforms determine the resolution inputs;
crate, platform, feature and test selection determine the build-active projection,
not directories fetched.

r[pkg.resolve.scope]
The resolution root includes every member of its workspace, or the standalone
package when it has no workspace. Seed requirements from every declared crate of
those packages, including development requirements, optional dependencies and all
platform tables. Expand all root-package feature groups for resolution, retaining
their dependency activation and forwarding requirements. This validates available
feature names and resolves candidates, without enabling those features in a build.
For reached nonmember dependencies, follow only their library's ordinary shared
and crate-local requirements, including optional edges activated by resolution
feature requests and their transitive forwarding. Do not seed their own dev,
binary/test or workspace-member requirements. A path package that is a member of
the consuming workspace is independently a root and therefore has the broad scope.
Unused workspace source definitions create no requirements. Invalid metadata,
missing candidates and incompatible release pins fail even when originating in
an unselected root member/crate/feature; diagnostics identify that origin. Exact
cfg selections and platform overlap are checked only for selected build graphs,
not by pretending all retained declarations are simultaneously active. No body or
proof is checked solely because its package participates in resolution.

r[pkg.resolve.platforms]
Version resolution follows the requirements retained by pkg.resolve.scope
transitively without filtering platform predicates or exact-target selectors.
Platform-qualified requirements constrain shared release selection even when
inactive on the current platform. No predicate-satisfiability analysis removes
them. Source/version requirements and requested-feature availability must be
satisfied by candidate metadata; missing candidates or incompatible same-line pins
are resolution errors showing the requirement chains, including off-platform
ones. This does not activate features, apply exact user-cfg requests, add aliases
or check bodies through inactive build edges. Build features and cfg consistency
follow selected build graphs. The retained requirements are not counted as
simultaneously matching declarations under pkg.target-dependencies.unique.
The lock covers this resolution closure. Required metadata may need acquisition
for inactive platforms or unselected root crates/features; without sufficient
locked or local metadata, offline resolution fails rather than dropping those
requirements. Resolution alone never selects an implementation for proof checking.

r[pkg.version]
Package versions use SemVer: three nonnegative decimal components without
leading zeros, optional dot-separated prerelease identifiers after -, and
optional dot-separated build identifiers after +. Identifiers are nonempty
ASCII alphanumeric/hyphen strings; numeric prerelease identifiers have no leading
zeros. Numeric major/minor/patch components fit an unsigned 64-bit integer.
Requirements
accept bare/caret, tilde, wildcard, exact and ordered comparison operators
(^, ~, *, =, >, >=, <, <=), partial numeric versions, and comma-separated
conjunctions, with at most 32 comparators. A bare numeric requirement means caret,
not exact. Wildcards x and X are aliases for *. A bare *, x or X must stand alone.
A numeric-prefix wildcard without an operator uses wildcard matching; with an
explicit operator it omits the remaining numeric components, as in ^1.4.*.
Prerelease/build suffixes require a full numeric triple. ASCII spaces may surround
operators and commas, not split a version; tabs and newlines are invalid.
Disjunctions, hyphen ranges and empty requirements are invalid. Every comparator
must match. Additionally, a
prerelease candidate is eligible only if at least one comparator explicitly
names a prerelease with that candidate's same major/minor/patch triple; the
other comparisons still apply. Build metadata is permitted but ignored for
requirement matching and precedence; it does not replace locked source identity
or integrity. Invalid syntax is a manifest error; a valid requirement with no
eligible release is a resolution error. Version promises are not proofs of
compatibility; every implementation selected for the build is checked.

The comparator predicates below apply before the separate prerelease opt-in
test. M, m and p are the comparator's major and optional minor/patch numbers;
q is its prerelease suffix, empty when absent. Suffix order is SemVer prerelease
order, with the empty (stable) suffix greater than every nonempty one. Matching
never examines build metadata.

| Comparator | Candidate predicate |
|---|---|
| Bare * | No comparator constraint; the opt-in test still excludes prereleases |
| Exact or numeric-prefix wildcard | Every written number equals the candidate's corresponding number, and its suffix equals q; omitted numbers impose no equality |
| Strict > or < | Compare written numbers from major onward; the first unequal pair decides. If all written numbers agree and any component is omitted, return false. Otherwise compare suffixes strictly |
| >= or <= | Exact predicate or the corresponding strict predicate |
| Tilde | Major equals M, and minor equals m if written. If p is written and the candidate patch differs, accept only a greater patch. Otherwise require candidate suffix >= q |
| Caret, no m | Major equals M |
| Caret, m but no p | Major equals M; minor >= m if M > 0, otherwise minor equals m |
| Caret, full triple, M > 0 | Major equals M; a greater minor succeeds, a lesser one fails. At equal minor, a greater patch succeeds, a lesser one fails; at equal patch require suffix >= q |
| Caret, full triple, M = 0 and m > 0 | Major is 0 and minor equals m; greater patch succeeds, lesser patch fails; at equal patch require suffix >= q |
| Caret, full triple, M = m = 0 | Numeric triple equals 0.0.p and suffix >= q |

Thus an opt-in supplied by another comparator cannot make =1 or 1.* match a
prerelease: their empty suffix still has to equal the candidate's suffix.
For stable candidates the following equivalent expansions are useful; they
must not be substituted for the predicates when matching prereleases.
+1 increments the indicated numeric component mathematically; no parser integer
overflow is implied when expressing an exclusive upper bound.

| Form | Numeric bounds / match |
|---|---|
| M.m.p or ^M.m.p, M > 0 | >=M.m.p, <(M+1).0.0 |
| 0.m.p or ^0.m.p, m > 0 | >=0.m.p, <0.(m+1).0 |
| 0.0.p or ^0.0.p | >=0.0.p, <0.0.(p+1) |
| M.m or ^M.m | >=M.m.0; upper bound (M+1).0.0 if M > 0, otherwise 0.(m+1).0 |
| M or ^M | >=M.0.0, <(M+1).0.0 |
| ~M.m.p; ~M.m; ~M | >=M.m.p and <M.(m+1).0; >=M.m.0 and <M.(m+1).0; >=M.0.0 and <(M+1).0.0 respectively |
| *; M.*; M.m.* | Any stable version; major M; major M and minor m respectively |
| =M.m.p; =M.m; =M | Exact full version; major/minor prefix; major prefix respectively |
| >M.m; >M | >=M.(m+1).0; >=(M+1).0.0 respectively |
| >=M.m; >=M | >=M.m.0; >=M.0.0 respectively |
| <M.m; <M | <M.m.0; <M.0.0 respectively |
| <=M.m; <=M | <M.(m+1).0; <(M+1).0.0 respectively |
| Full-version comparisons | SemVer precedence, ignoring build metadata |

r[pkg.lock]
One Proverb.lock at the root selected by pkg.workspace.root records the complete
resolution closure under pkg.resolve.scope and pkg.resolve.platforms: selected
package instances, full commits/releases, digests, subdirectories, requirement
edges and their selected instances, source hints and patch provenance. Preserve
feature/optional/platform/target-kind conditions and declared cfg requests so each
selected build graph can be derived from those records and the locked manifests.
Effective feature unions and exact cfg belong to the derived build contexts;
switching existing members, crates, features or platforms does not require adding
resolution records merely because that context has not been built before. Any
cached derived graph is nonauthoritative and may be recomputed without lock edits.
Dependencies' own lockfiles do not constrain consumers. Unused historical records
may remain without activating dependencies. Local path inputs are mutable; changes
to their resolution-relevant manifests revalidate the closure, even for unselected
root members/crates/features. A digest mismatch fails rather than rewriting locked
contents. Local locations are portable root-relative references, not absolute
cache paths. Exact lock/digest wire encoding is separate work.

r[pkg.lock.locked]
--locked requires an existing sufficient lock and forbids changes to resolved
selections, requirements or provenance; missing immutable inputs may be fetched.
Switching among existing root members/crates/features/platforms derives a new build
graph without lock mutation, provided the complete closure is already covered.
Missing required off-platform, optional or unselected-member resolution records
are errors even if the current build would not activate them. Changed manifests
which require a new selection or graph record also fail. Target/toolchain support,
source/proof errors and selected exact cfg conflicts remain possible; a sufficient
lock guarantees neither build success nor availability. Authorized hosting-location
refreshes may be cached locally without changing locked identity, selection,
contents or edges.

r[pkg.lock.offline]
--offline forbids network discovery and fetching. It may resolve from local
candidate metadata and sources, reporting that only locally known candidates
were considered. Missing required inputs are errors. --frozen combines offline
and locked: no changed resolution and no network acquisition.

r[pkg.workspace]
A workspace shares one lockfile and build-cache context under pkg.workspace.root.
It may be a virtual root or also a package; a root package is a member. The members
list names package directories relative to the root and accepts filename globs
(*, ?, character classes and ** directory traversal); non-directory matches are
ignored. exclude contains literal directory paths, not glob patterns, and excludes
those subtrees. A literal members entry takes precedence over an exclusion of its
subtree; a glob does not. Starting from the root package
and listed members, path dependencies residing within the workspace directory
automatically become members, recursively, unless excluded. A path dependency
inside the directory that declares another workspace must be explicitly excluded;
otherwise conflicting ownership is an error. This covers declared optional/platform/dev path dependencies regardless
of current activation; unused workspace.dependencies definitions create no edges
and do not enroll packages. Membership is a set, not a filesystem ordering.
After exclusions, listed paths and matched directories must name packages. An
unmatched glob is treated as its literal path and fails if that package is absent. Members may reside outside the root directory when
explicitly listed and linked back through package.workspace. Conflicting workspace
ownership and invalid member manifests are errors. Fetched workspace metadata and
inherited files must stay within the acquired repository snapshot; local workspaces
may reference sibling directories. Membership adds no source aliases, visibility
or dependency edges. Members retain separate manifests, identities and versions.
Selecting one member does not itself select unrelated members for compilation.

r[pkg.workspace.selection]
Package selectors (-p/--package) select the named members; --workspace selects all
members. Without a package selector, a selected member manifest selects that
package. A selected workspace-root manifest instead uses default-members if
present, otherwise its root package, or all members for a virtual workspace.
default-members is a list of paths/globs relative to the workspace root. It may
match excluded directories also present in the unfiltered members expansion;
those are skipped. Any other nonmember default is an error. Selection is independent of which manifest
was reached by cwd or --manifest-path. Package-editing commands still require one
package under pkg.root; default-members does not make a virtual workspace into a
package. Selection changes build subjects and root feature requests, not workspace
ownership, aliases or the separately specified lock resolution closure.

r[pkg.workspace.inheritance]
workspace.package supplies version, publish and the descriptive fields from
pkg.metadata. A member opts in per field with field.workspace=true; unset fields
are not inherited, and missing definitions or workspace=false are errors. Name,
identity, target definitions, feature/cfg declarations and workspace membership
are not inherited. Inherited license-file/readme paths are workspace-root relative.
workspace.dependencies supplies named source definitions with the ordinary source,
feature, default-features and exact cfg fields. optional/public must be omitted or
false there; activation and exposure belong to consuming declarations. A definition
alone creates no edge or alias. Any supported dependency table may opt in with
alias={workspace=true}, using that exact key. The consuming entry may add features,
set default-features, optional and public, subject to that dependency kind's rules.
Features union with the definition's features; an explicit default-features value
overrides the definition's value for that entry only. It cannot subtract explicitly
listed features or requests from other active edges. Source/version/location come from the definition; unused source fields on the
inheriting entry are ignored with a warning, never used as an override. Exact cfg
also comes from the definition; restating it is an error, rather than silently
ignoring a requested program configuration. Missing definitions are errors.
Expand inherited entries before applying shared/crate-local duplicate keys,
platform overlap, normal/dev compatibility, own-library alias, optional activation
and public-dependency rules. Inheritance never replaces a shared requirement or
waives those checks. A fetched dependency reads inheritance from its own snapshot's
workspace metadata; that workspace does not become the consuming command's root.

r[pkg.workspace.root]
If the selected manifest declares a workspace, that workspace is the resolution
root; it cannot also set package.workspace. Otherwise package.workspace, when
present, names the root directory relative to the package and overrides ancestor
search; that root must declare a workspace and include the package as a member.
With no explicit locator inspect ancestor manifests for the nearest enclosing
workspace and validate membership under pkg.workspace. An excluded package may
stand alone. Any other nonmember beneath that
workspace is an error identifying the package and workspace; do not silently join
it, skip that workspace or start a second member-local resolution. A package that
declares its own workspace establishes a separate root. Invalid workspace metadata
is an error. With no enclosing workspace, a standalone package is its own root.
Membership and package selection follow pkg.workspace and pkg.workspace.selection.

A selected workspace member uses the workspace-root Proverb.lock and build-cache
context whether selected from a subdirectory, by an explicit directory, by
--manifest-path, or by a member selector at the workspace root. The workspace is
also the root for candidate patches under pkg.override; member-local patch tables
cannot replace that root configuration. A standalone package uses its own root.
The selected package/crates remain the command's subjects, including the package
manifest edited by a package-editing command and the packages receiving root
feature flags. Sharing the root does not select all workspace bodies or feature
requests, or redirect those flags to the workspace root package. Lock resolution nevertheless
covers all members under pkg.resolve.scope.
Shared/content-addressed acquisition and artifact stores may still reuse equal
inputs under pkg.cache. Dependency-owned workspaces, locks and patches do not
replace the consuming invocation's root context.

r[pkg.override]
Only the resolution root may supply candidate patches using [patch."SOURCE"],
where SOURCE is the authorized original Git repository URL. Each named entry
supplies package="canonical/identity" and either a local path or replacement git
locator with optional branch/tag/rev and version assertion. A replacement Git
source supplies a snapshot (default branch if no selector); its version field is
always an assertion, not release-tag discovery. This candidate-source form does
not change pkg.git for ordinary dependency requirements. Local paths are root
relative; replacement packages must declare that identity. Patch entry labels do
not become import aliases. Different labels may supply distinct versions of the
same package; conflicting replacements for the same version are errors. A patch
adds candidates to that original release source, rather than forcibly replacing
all instances of the identity. Candidates must satisfy ordinary version/feature
constraints; public/private visibility and exact cfg rules do not change.
On fresh resolution a patch candidate replaces the original candidate with the
same full version; otherwise normal compatible-line unification and version
preference apply. Locked selections follow ordinary retention/update rules, and
any changed source selection must be recorded as a lock change, never treated as
the old record's bytes. An unused patch produces a warning; a newer patch need not defeat
a satisfying older lock, and an incompatible version cannot satisfy a pin.
Explicit snapshot selectors and fetched/local path requirements keep their selected
source; a release-source patch does not retarget them. Change that requirement
explicitly if a different snapshot is wanted. Member/dependency patch tables are
ignored by a consuming root, with a warning for ignored workspace-member tables.
The retired overrides table is rejected with migration guidance. Cross-identity
substitution is not supported. Replacements are checked normally and their full
source/provenance is recorded; mirrors with unchanged contents remain acquisition
locations, not patches. Source-key canonicalization and wire encoding follow P25.

r[pkg.check]
Fetching, checksums and publication do not exempt any build-active dependency
from normal source, contract, ownership or proof checking. The resolver supplies
the explicit build-active projection to the compiler; packages needed only for
resolution metadata are not thereby source/proof checked. Compiler workers do not perform network lookup.
Fetching and resolution execute no dependency code. Selected builds may schedule
only explicitly declared tasks under pkg.build-task; no arbitrary install/build
hook is discovered or executed. Trusted foreign contracts
from the entire selected build graph remain visible in the trust inventory. Source
distribution does not authorize trusting remote proof caches or machine code.

r[pkg.build-task]
A selected build may automatically schedule an explicitly declared host task for
generated source or native compilation. Its tool and dependency requirements must
be available as declarative resolution inputs before execution; a task cannot
rewrite the package graph or manifests, acquire packages, or inject undeclared
configuration. Fetching and metadata resolution never execute tasks. Required
tasks unsupported by the toolchain or its enforcement mechanism are errors, not
permission to skip their outputs or execute without the declared restrictions.
Host dependencies obey cfg.feature-contexts. The exact declaration and output-
reference protocol is deferred in package-formats; this rule does not enable
arbitrary build scripts or prescribe a new manifest table.

r[pkg.build-task.inputs]
A build task executes only with its declared tools, file and environment inputs,
and declared outputs confined to its generated-output area. The executor enforces
that boundary, including subprocesses, with no ambient network. Clock, randomness
and other ambient state must be controlled or represented as explicit inputs;
untracked nondeterminism cannot justify reusing a cached output. A reusable task
result is keyed by task/toolchain identity, declared input contents and environment
values, relevant cfg/features and host/target facts. Changing a relevant input
invalidates it; an unrelated source edit alone does not. Native SDK, compiler,
linker and header inputs are explicit build configuration/cache provenance, not
guarantees implied by the source lock. No task installs system packages.

r[pkg.build-task.outputs]
Generated Proverb source has an explicit producing-task/output identity and enters
normal source, type, ownership, contract and proof checking in its selected
context. Output references must preserve that provenance; an ordinary source path
or #[path] cannot bypass pkg.source to import an arbitrary external file. Task
execution confers no proof or foreign-ABI trust. Native outputs retain normal
link, C-eligibility and trusted-contract requirements. Only declared generated
outputs may be published by a successful task; partial or failed task outputs
cannot be consumed as a completed result.

r[pkg.native.providers]
Native dependencies declare link identities separately from Proverb package
identities. Each selected linked artifact has at most one provider for a declared
native link identity across its transitive link inputs; repeated edges to that
same provider do not conflict. Distinct artifacts may select different providers,
so resolution-only entries and unrelated workspace artifacts do not impose a
workspace-wide singleton. Conflicts are diagnosed in the selected link graph
before linking. A native link identity does not prove ABI compatibility or bypass
headers, C eligibility or the existing trusted foreign-contract inventory. The
exact provider/declaration encoding is deferred in package-formats; this constraint
does not establish safety for arbitrary dynamically loaded libraries.

r[pkg.cache]
Repository fetches, package instances, crate signatures, module signatures and
item artifacts are separate cache units. A changed package digest alone cannot
invalidate all dependent type/proof checks when their semantic inputs remain
equal. Layout, impl lookup (including absence), proof replay, generated code and
linking retain their own actual dependencies. A private edge does not remove
these requirements. Target facts, cfg and toolchain identity remain cache inputs.
Declared task results are separate cache units under pkg.build-task.inputs;
sharing acquisition or a source lock does not equate task or target artifacts.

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
Every direct external source dependency has a Boolean public attribute, false by
default. Non-Booleans are rejected even on executable targets. std is an implicit
public dependency. A private edge permits use of visible declarations but does
not authorize exposure from a library API. The automatic own-library edge has no
configurable public attribute and is consumed by executables, whose ordinary pub
signatures do not require this authorization under mod.dependency.exposure.
For explicitly published C signatures/layouts it supplies fixed public-path
authorization to the own-library instance under mod.dependency.representation;
it has no configurable public field.
A shared requirement's public field applies to each crate edge inherited from
that declaration. A crate-local requirement's public field applies only to its
owning crate's edge; it does not authorize a sibling's independently declared
edge. Table presence does not change the visibility of shared edges. Shared/local
key repetition is rejected under pkg.crate.dependency-keys, not a way to augment
or revoke public authorization. Platform alternatives supply at most one complete
entry under pkg.target-dependencies.unique.

r[mod.dependency.exposure]
Every external declaration identity in a library build's semantic public surface
must belong to that crate, std or a crate reached through public edges only.
Compute the effective client-visible surface from declarations to a fixed point.
Start with externally accessible exports/re-exports and client-selectable trait
implementations; a private enclosing module does not hide an implementation usable
with public types/traits. Follow runtime parameter/result types, public fields,
aliases, bounds, associated types/constants and the logical surface in
mod.dependency.logical. A type reached through a signature or associated result
counts even when callers use inference rather than a writable name; include its
accessible methods and client-visible implementations. Public declarations hidden
behind private modules count only when reached by this semantic surface, including
through a re-export or implementation. Unused but externally usable exports still
count; runtime call graphs and function bodies do not decide API reachability.
Private representation and proof-replay bodies follow mod.dependency.representation.
Violation is a hard error identifying the originating API and missing dependency
path. Another all-public path can authorize the same resolved crate even if a
direct edge is private; authorization for another instance is insufficient. A
sibling crate's public edges do not authorize this library. Traverse declaration
identities with a visited set, retaining the exposure path for diagnostics.

Binary and test executables do not undergo this public-dependency exposure check
merely for pub declarations, including cfg(test) declarations in a library's
unit-test executable. Their items still obey ordinary name visibility, typing,
contracts and ownership rules. A normal library built as their dependency retains
its API check with test unset; independent production validation required by the
test command remains in force. This exemption does not authorize publishing a C
interface or waive the existing obligations on an explicitly published C signature
or layout under mod.dependency.representation. Its fixed own-library C authorization
is specified there independently of this ordinary executable exemption.

r[mod.dependency.logical]
The semantic public surface also includes exported models, logical signatures,
contracts, permission types and published laws. Apply the effective-surface closure
from mod.dependency.exposure; reachable external identities need a public dependency
path even when they occur only in needs/gives, an associated declaration or a law.
A pub logical declaration in an otherwise unreachable private module does not
alone make its dependencies public. Missing authorization is a hard error. Ordinary runtime calls and proof-helper uses in bodies do not
expose a dependency. Logical definitions remain opaque outside their defining
module under logic.fn.opaque; checked bodies remain proof-replay metadata.

r[mod.dependency.representation]
A private runtime field and its equally private structural-model field do not
alone expose the field type's dependency. Representation and proof-replay
metadata still retain it. Public class properties and model types remain part
of the semantic surface. External types required by a published C signature
or its complete C layout require a public path even if their source fields
are private. For a binary or test executable's explicitly published C interface,
its automatic own-library edge supplies public-path authorization to that exact
library instance. Continue only along the library's public dependency edges; its
private edges are not thereby authorized. An independently declared private edge
in the executable may be authorized by that all-public route, as for ordinary
public-path closure. This grants neither C publication eligibility nor source
visibility, field access, permissions or a different layout; check those normally.
Publishing a C signature/layout is an exposure root even when its source declaration
has no public module path. Ordinary pub alone does not request C publication.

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
Coexisting versions of one canonical package have noninterchangeable nominal
types and permissions even if names or layouts match. Cross-version values
require an explicit checked conversion or agreement on one selected instance.
The public exposure closure follows exact resolved instances, so a public path
to one version cannot authorize exposure of another. Distinct local package
locations and distinct distributed identities also remain distinct.
