# Consolidated packaging implementation boundaries

- **Kind:** decision
- **Status:** open
- **Blocks:** interoperable package acquisition and manifest/lock implementation
- **Rules:** `pkg.manifest`, `pkg.identity`, `pkg.path`, `pkg.discovery`, `pkg.git.releases`, `pkg.lock`, `pkg.override`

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
| Release extension | Explicit zero-major/prerelease semantics; no implicit widening of tag/rev | Broader range resolution |
| Native/toolchain fields | Declarative requirements; root-owned pins distinct from source lock | Native builds and exact toolchain reproducibility |
| Registry/publishing | Preserve prior immutable-release, authority and closure policies; define separate APIs | Optional future registry |

Cross-identity override substitution and multiple versions of one canonical
identity remain deferred. Same-identity root patches and independently versioned
packages in one repository are already specified by this proposal. Exact Git
selectors and stable-major ranges are not blocked on a central registry.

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
