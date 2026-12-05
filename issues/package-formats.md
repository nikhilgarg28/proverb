# Consolidated packaging implementation boundaries

- **Kind:** decision
- **Status:** open
- **Blocks:** interoperable package acquisition and manifest/lock implementation
- **Rules:** `pkg.manifest`, `pkg.identity`, `pkg.path`, `pkg.discovery`, `pkg.git.releases`, `pkg.lock`, `pkg.override`, `pkg.build-task`, `pkg.build-task.inputs`, `pkg.build-task.outputs`, `pkg.native.providers`, `cfg.target-contexts`

## Question

RFC 0006 specifies the initial semantic manifest schema, one library per package,
multiple packages per repository, per-crate exposure and Git range selection.
Which exact portable encodings implement those rules? These remaining choices
do not authorize an implementation to infer a wire format from paper fixtures.

| Remaining decision | Recommendation | What it blocks |
|---|---|---|
| Canonical local locations | Root-relative graph paths with explicit symlink equivalence; reject escape/alias collisions | Portable local identity, cache and lock encoding |
| Identity spelling | Restricted portable ASCII first, explicit domain/path case rules | Provider/discovery interoperability |
| Discovery | Versioned exact-identity HTTPS records, bounded authenticated delegation/redirect rules | Independent-domain discovery implementation |
| Source integrity | Algorithm-tagged SHA-256 of a canonical tree; specify file inclusion, modes, symlinks and submodules | Mirror verification, digest and vendor schema |
| Lock encoding | Versioned package selection records plus named crate edges and cfg | --locked/--frozen interoperability |
| Build-task protocol | Concrete declarations, generated-output references, controlled inputs and platform enforcement; declare dependency metadata without execution and define its host/resolution closure | Safe task scheduling, portable caching and generated-module provenance |
| Native/toolchain fields | Per-artifact provider identities and declarative requirements; root-owned SDK/compiler/linker pins distinct from source lock | Native builds and exact toolchain reproducibility |
| Targets and outputs | Target/toolchain capability schemas, artifact kinds, compatibility versioning; follow Cargo conventions for future examples/benches | Advertising additional target/artifact support; no implied no_std, editions or benchmark harness |
| Registry/publishing | Preserve prior immutable-release, authority and closure policies; define separate APIs | Optional future registry |

Cross-identity patch substitution is unsupported. P01 now permits
incompatible versions of one canonical identity to coexist, and P02 adopts
Cargo-compatible version requirements and prerelease matching. Identity-preserving
root candidate patches and independently versioned packages in one repository
follow the accepted group-1 direction. P02b now requires unification within a compatible
line; P17 now keeps distinct same-version snapshots nominally distinct and
diagnoses ambiguous equal-precedence fresh release inputs. Exact Git selectors
remain exact; ranges do not require a central registry. P11 covers the whole
workspace resolution closure while deriving selected build contexts separately.
The accepted P19/P24 direction adds declared tasks, per-artifact native providers
and independent target contexts. Exact protocols, enforcement and platform/artifact
capability schemas remain open; none may be inferred from synthetic fixture data.

## Log

### 2026-12-01, package-management specification

Recorded the remaining format choices while specifying the owner-approved
domain identity and decentralized distribution model. The owner requested
a specification PR covering the package-management discussion.

### 2026-12-01, PR #36 review

Added the omitted self-name alternatives, local identity/path equivalence,
fetched sibling requirements, and host-specific repository/subdirectory split.
The review exposed these as open choices, not implementation details that
the first resolver should guess.

### 2026-12-02, owner consolidation request

Collected remaining wire/platform decisions from PR #36 while incorporating
packaging and dependency visibility into RFC 0006. The earlier issue and design
history remain at https://github.com/nikhilgarg28/proverb/pull/36. No registry,
transport, package-manager implementation or new trust was added.

### 2026-12-02, owner decisions P01 and P02

The owner chose incompatible-version coexistence and then Cargo-compatible
version requirement syntax/prerelease matching. Removed the obsolete release-
grammar deferral and blanket multiple-version deferral from the current queue.
Wire formats, exact-source reconciliation and other listed choices remain open.

### 2026-12-02, owner decision P02b

The owner chose mandatory unification within each compatibility line. Conflicting
exact version requirements are now specified as errors; exact-source and
same-version revision reconciliation remain open in P17.

### 2026-12-03, accepted resolution/distribution direction

The owner accepted P11/P16/P17/P18 together. Updated the current boundary summary:
workspace closure and Git/patch semantics are no longer open choices here. Discovery,
source-key canonicalization, digest/lock encodings and transport/offline protocols
still need concrete implementation records; no format was inferred from paper data.

### 2026-12-03, final audit bundle

The owner approved declared/enforced host tasks, per-artifact native provider
constraints and independent multi-target contexts. Added concrete protocol and
platform prerequisites rather than implying a task API, sandbox, source-lock ABI
guarantee, benchmark harness or new runtime target already exists.
