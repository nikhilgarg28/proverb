# Manifest, identity, discovery, and integrity formats

- **Kind:** decision
- **Status:** open
- **Blocks:** interoperable manifest parsing, domain discovery, and source locking
- **Rules:** `pkg.manifest`, `pkg.identity`, `pkg.identity.declaration`, `pkg.discovery`, `pkg.lock`, `pkg.integrity`, `pkg.vendor`

## Question

Which exact encodings implement the accepted package model? Chapter 17
settles the authority/path identity, declarative TOML, authorized discovery,
and integrity constraints, but its examples are not complete wire schemas.

| Decision | Options | Recommendation for the next design |
|---|---|---|
| Manifest schema | Fixed versioned schema; extensible keys interpreted by plugins | Fixed schema with explicit extension/metadata space; reject misspelled semantic keys |
| Self-import name | Explicit `name`; fixed source root word; identity tail by default | Keep the explicit local name for the first manifest format; reserve `std` and document the loose-source transition |
| Identity spelling | Restricted portable ASCII initially; Unicode/IDNA and provider-dependent normalization | Restricted initial form, with explicit domain/path case rules and tests; no heuristic lowercasing of repository paths |
| Local package identity | Root-relative location; canonical filesystem location; explicit local IDs | Root-relative graph identity, with path-equivalence rules specified before symbol/cache formats |
| Identity-less fetched sibling | Allow repository-relative local identity; require a declared distributed identity | Require a declared identity for every package reached through a fetched source edge |
| Hosting-provider path split | Fixed provider-specific repository prefix; probing for repository boundaries | For GitHub, owner/repository then the package subdirectory; specify other hosts separately |
| Discovery endpoint | Per-package static JSON; one domain-wide map; HTML metadata | Versioned per-package static JSON with exact identity matching |
| Delegation and redirects | Exact-name mappings only; prefix delegation; arbitrary chains | Exact-name mappings first, with an explicit redirect policy and bounded traversal |
| Content identity | Raw archive bytes; canonical source tree | Canonical source-tree digest so equivalent archives can be mirrors |
| Digest algorithm | Standard cryptographic digest; faster specialized digest | SHA-256 initially; include the algorithm in the format |
| Lock and vendor schemas | One selection format reused; separate formats | Reuse the selection record, with versioned graph and source-location fields |

The source-tree design must settle file inclusion, executable bits, symlinks,
path traversal, nested package boundaries, submodules, and generated content.
The manifest must specify required fields, defaults, publication-policy
values, and the distinction between local source name and distributed identity.
Private discovery must authenticate without putting credentials into names
or committed metadata. Conflicting authorized sources for one identity must
be diagnosed rather than selected by nondeterministic fetch order.

These are recommendations for a later decision, not additions to chapter 17.
Implementation must not invent incompatible encodings for the open cases.

## Local identity and source-name examples

Two checkouts `/home/alice/work/app` and `/build/worker/app` must not use
their absolute cache or checkout paths as distributed identity strings.
The exact local identity scheme still needs to decide `../common` versus
`../links/common`, symlinks, two direct aliases of one directory, and
identity-less path siblings inside a fetched monorepo. Merely saying
"location" does not answer these cases. A path representation in the lock
is relative to its resolution root; filesystem equivalence is a separate
decision from that portable representation.

For `github.com/acme/mono/parser`, the proposed provider mapping is repository
`https://github.com/acme/mono.git`, package subdirectory `parser`. This is a
proposal for that provider's format, not a license to guess the split by
probing arbitrary domains. A custom authority supplies its explicit mapping.

With `name = "scan"` and identity `acme.dev/parser`, self-import currently
uses `scan::...` while a consumer may bind the dependency as `parse`. A
fixed word for self-import would remove one name, but would change the source
path rules. Deriving the name from the identity tail needs a mapping for
tails that are not source identifiers. The explicit-name design also means
adding a manifest can change a directory-derived loose-source self-name.
The schema must make that transition visible; it must not silently invent
two equivalent self-import roots.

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
