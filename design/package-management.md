# Packages, identities, and distribution

- **Status:** accepted

The accepted package policies and their implementation stages are distinct.
The complete manifest/wire schemas, local-identity normalization, and
cross-identity substitution semantics remain in the issues below. The
acceptance record is in the package-management entries of
[the issue log](../issues/undesigned-areas.md#log); it includes the initial
package-management proposal as well as the later domain-identity refinement.
The narrower unresolved clauses are listed in
[provisional rules](../issues/provisional-rules.md), not implicitly decided
by this record's status.

## Problem

A source tree alone does not identify its dependencies, select their
versions, or state whether it builds a library or an executable. Two
dependencies can have the same short name while declaring different types
and permissions. Builds must preserve those identities before checking and
after erasure, while allowing short import names:

```proverb
import parser::tokens;
```

The manifest identifies which `parser` that means. A host name does not
appear in the source import, and a transitive dependency does not become an
importable root merely because its source was fetched.

## Chosen model

`Proverb.toml` is declarative configuration. `Proverb.lock` records the root
graph. The package manager is part of the `proverb` command family, and
hands an explicit graph to the compiler. The source root is explicit;
directories continue to define modules.

Identity is `authority/package-path`. `github.com/acme/parser` is a useful
direct-host form. `acme.dev/parser` can instead be discovered through HTTPS
metadata pointing at that repository. Both use the same Git selection,
fetching, and locking machinery. Neither requires an official registry.
The authority controls names; a download host supplies bytes. These roles
can coincide without being inseparable.

| Data | Example | Purpose |
|---|---|---|
| Local alias | `parser` | Import root within one consumer |
| Canonical identity | `acme.dev/parser` | Nominal identity and namespace authority |
| Selection | Release `1.2.0` or an exact Git revision | The instance chosen for the graph |
| Content digest | Digest of the selected source | Integrity and content caching |
| Source locator | Git URL and package subdirectory | Finding the bytes |
| Maintainers | Accounts permitted to publish | Administration, distinct from the name |

An unpublished local package is allowed without a public identity. Its
local graph identity must be stable under body edits. A digest of the whole
package is not a nominal type identifier or a reason to discard every
consumer's checking cache.

## Decisions and costs

| Decision | Reason and cost |
|---|---|
| Declarative TOML, separate lockfile | Reviewable inputs; arbitrary dependency build hooks are excluded |
| Domain-qualified identities from the beginning | No globally allocated short-name namespace; names are longer in manifests |
| Hosting-provider mapping plus independent-domain discovery | Immediate Git distribution; independent names require maintaining a domain |
| Local aliases and direct dependencies only | Short imports and explicit edges; differs from using a dependency's own source name everywhere |
| Git and paths before registry infrastructure | No Proverb-hosted service is needed to start; Git names do not provide hosting independence |
| One selected instance per identity initially | Simple nominal coherence and conflicts; independently incompatible versions cannot coexist yet |
| Prefer a compatible existing lock; otherwise newest eligible releases satisfying the graph | Reproducible ordinary builds with up-to-date new selections |
| Entire root graph locked; dependency lockfiles ignored by consumers | Repeatable library development without imposing its author's test graph downstream |
| Shared workspace lock and cache; explicit member dependencies | Related packages share resolution without sharing their namespaces |
| Only root overrides | A dependency cannot redirect unrelated packages behind its consumer's back |
| Source distribution, ordinary compiler checking | Registry provenance and checksums never become proofs of program correctness |
| Optional registries serving immutable archives | Release availability need not depend on a mutable repository URL; registry operation is later work |
| Registry runtime dependencies for an official-registry release | Preserve the full source closure without recursively archiving arbitrary remote Git services |
| Explicit identity migrations | No silent merging of nominal types; changing names may require coordinated dependency changes |
| Independent backend, artifact, and profile selection | Development and release can use different backends with the same checking obligations |

## Alternatives

A flat global namespace is shorter but requires one authority to allocate
names and resolve collisions. A two-component namespace plus an implicit
registry is concise, but the registry still participates in interpreting
the name. An explicit authority keeps private and public identities apart.

Always identifying a package by its repository is sufficient for direct
Git distribution, but changes to hosting then change identity. Independent
domain discovery generalizes that case. It does not make a domain permanent
or eliminate the need to retain old release contents.

Opaque permanent package identifiers could survive domain and namespace
changes, with names becoming aliases. That requires a discovery and
authenticated transfer protocol beyond the initial model. Plain HTTP or
Git redirects are insufficient to establish such equivalence.

Allowing several versions of one identity may avoid dependency conflicts,
but requires rules for interactions between their nominal declarations and
interfaces. The initial resolver rejects those conflicts. Its representation
still separates identity from selected instance so this restriction can be
revisited without assuming short names identify all declarations.

Minimum-version selection is an alternative resolution policy. With
minimum-only requirements it selects the highest declared minimum for each
identity, avoiding a general search for compatible upper bounds and making
selection depend on the manifests rather than the newest releases available
at resolution time. It costs a different requirement language: exact pins,
upper bounds, and incompatible majors need explicit treatment. The accepted
proposal instead permits exact and compatible-range requirements, preserves
the root's lock, and prefers newer compatible releases for new selections.
This specifies the selection policy, not a required backtracking algorithm.
Minimum selection also does not authenticate first-time source bytes or
make mutable Git tags immutable; integrity remains a separate property.

Executable manifests and dependency build scripts can express arbitrary
configuration. They also make fetching a dependency an execution boundary.
Explicit root generators and declarative native requirements are the initial
scope; a general script facility is deferred.

## Hosting and maintenance

Moving source while keeping the authority and path preserves identity.
Changing maintainers need not change that name. Changing the authority or
path does change identity unless a separately designed identity protocol
provides stronger continuity. Registry-known transfers are recorded and
reported; arbitrary Git ownership changes are not claimed to be observable.

Mirrors reproduce selected contents. Overrides deliberately replace them.
A lockfile guards previously selected immutable bytes, but cannot guarantee
that a source host remains available or that first-time users receive the
same release bytes without a separate release-integrity service.

Source locations are acquisition hints. Following an authority's hosting
move preserves the locked identity, selection, content, and edges. A locked
build can refresh hints in its local cache without rewriting the committed
lock. Frozen builds can use only already available discovery data and source.

## Compiler and trust boundary

The package manager supplies source and an explicit graph. Package signatures
and declaration dependencies remain the basis for item checking and caching.
No package can acquire trusted standard-library status by calling itself
`std`. Registry signatures, checksums, or ownership metadata do not discharge
proof obligations or authorize unchecked native artifacts.

The core checker, kernel, erasure, and backend keep their existing roles.
Imported native libraries keep their existing contract and header
assumptions. This design adds no trusted primitive or assumption that remote
publishers obey Proverb contracts. Source provenance and availability are
separate properties of dependency acquisition.

The amount of assumed foreign behavior can change even though its kind does
not: dependencies can add trusted C imports. The build and update reports
enumerate them per package with their contracts, frame assumptions, and
written reasons; machine-readable graph metadata carries the inventory.
Root admission policy is a separate decision from displaying that inventory.

## Delivery order

1. Manifests, explicit source roots, local dependency graphs, and workspace
   support once the remaining manifest/workspace interface is settled.
2. Git and domain discovery, locked graphs, content caching, offline and
   frozen modes, and vendoring once their protocol formats are settled.
3. Release-range resolution and registry publishing, including immutable
   archives, dry runs, and yanks. Direct Git distribution remains supported.

These are required behaviors, not an assertion that the stages are
implemented. The current source/core CLI has its documented limited fragment.
Package timings augment compiler timings; timing fetching must not hide C
compilation or linking.

An exact-selector Git prototype must not be confused with a complete library
ecosystem: differing pinned commits in a dependency diamond conflict under
the one-instance policy. The proposed next step is explicit Git release
ranges before registry infrastructure, preserving exact tag/revision
semantics. That ordering and convention are recorded for decision in the
resolution issue.

## Remaining work

Accepted constraints do not settle every encoding or interface detail. These
issues record the boundaries instead of making illustrative syntax a protocol:

- [Manifest, discovery, and integrity formats](../issues/package-formats.md):
  complete TOML schema, name canonicalization, discovery endpoint/delegation,
  lock and vendor encodings, and the hashed source representation.
- [Resolution details](../issues/package-resolution-details.md): version
  grammar outside stable-major examples, update scopes, and Git/range
  interaction. Multiple selected instances remain a later extension.
- [Workspace and build interfaces](../issues/package-build-interfaces.md):
  member selection without ancestor search, toolchain pin file/fields,
  native requirements, explicit generators, and development/test contexts.
- [Registry service](../issues/package-registry.md): authentication,
  immutable archives, transfers, publication checks, and operation.
- [Trusted-import admission](../issues/package-trust-policy.md): whether
  graph-wide assumption reporting is accompanied by root per-package opt-in.
- [Implementation and conformance](../issues/package-management-implementation.md):
  the compiler boundary and a scenario runner with package-artifact coverage.

## Rules

| Rule | Requirement |
|---|---|
| `mod.package` | The manifest selects the module-tree root |
| `mod.import` | Dependency aliases participate in package-root lookup |
| `pkg.manifest` | Declarative, explicitly versioned manifest |
| `pkg.root` | Explicit input or current directory, no ancestor search |
| `pkg.source` | One source root; directories define modules |
| `pkg.target` | Library/executable distinction and existing entry requirements |
| `pkg.identity` | Identity distinct from selection and location |
| `pkg.identity.nominal` | Package instances distinguish nominal declarations |
| `pkg.identity.declaration` | Declared identity and authorized source match |
| `pkg.import` | Local aliases, direct edges, and reserved `std` |
| `pkg.path` | Manifest-relative paths and remote source boundaries |
| `pkg.discovery` | Authorized HTTPS or hosting-provider discovery |
| `pkg.git` | Explicit selections pinned to commit and contents |
| `pkg.resolve` | One compatible instance per identity |
| `pkg.resolve.preference` | Preserve compatible locks; report explicit updates |
| `pkg.version` | Exact versus stable-major compatible release requirements |
| `pkg.compatibility` | Proof and permission contracts participate in compatibility |
| `pkg.lock` | Lock the entire selected graph |
| `pkg.lock.root` | Root lock governs consumers |
| `pkg.lock.locked` | No resolution changes |
| `pkg.lock.offline` | No network |
| `pkg.lock.frozen` | Both restrictions together |
| `pkg.integrity` | Reject changed immutable contents |
| `pkg.vendor` | Preserve identities and integrity while storing source locally |
| `pkg.workspace` | Shared graph without implicit edges |
| `pkg.override` | Explicit root-only source replacements |
| `pkg.dev-dependencies` | Development dependencies do not leak to consumers |
| `pkg.toolchain` | Compiler minimum and root pin are distinct from source locking |
| `pkg.check` | Normal checking applies to every dependency |
| `pkg.cache` | Declaration-based incremental checking survives packaging |
| `pkg.native` | Explicit native requirements, no implicit system installation |
| `pkg.scripts` | No automatic dependency install/build hooks |
| `pkg.profile` | Backend/profile/artifact choices preserve checking |
| `pkg.timings` | Acquisition, compiler, and external compilation costs are visible |
| `pkg.migration.location` | A move preserves locked contents and identity |
| `pkg.migration.identity` | A name change requires explicit graph migration |
| `pkg.ownership` | Maintenance transfer is separate from naming and immutable releases |
| `pkg.registry` | Optional registries preserve authority and release archives |
| `pkg.publish` | Check actual distributable input and publication policy |
| `pkg.yank` | Exclude new selections without breaking existing locks |
