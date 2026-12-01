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
| Identity spelling | Restricted portable ASCII initially; Unicode/IDNA and provider-dependent normalization | Restricted initial form, with explicit domain/path case rules and tests; no heuristic lowercasing of repository paths |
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

## Log

### 2026-12-01, package-management specification

Recorded the remaining format choices while specifying the owner-approved
domain identity and decentralized distribution model. The owner requested
a specification PR covering the package-management discussion.
