# Optional package registry and publication service

- **Kind:** design
- **Status:** later
- **Blocks:** registry-backed release distribution and publication
- **Rules:** `pkg.discovery`, `pkg.registry`, `pkg.publish`, `pkg.yank`, `pkg.ownership`, `pkg.migration.identity`

## Scope

Design a registry protocol implementing chapter 17 without making a public
registry necessary for Git or path distribution. It must cover:

- Immutable release source archives and metadata, scoped names, public and
  private registries, and explicit authority selection without public fallback.
- Discovery delegation that can preserve an independent domain identity.
- Authenticated publishing and recorded administrator/maintainer transfers.
- Archive inspection and dry-run checking from packaged bytes, excluding
  accidental local files, root overrides, and undeclared runtime dependencies.
- The initial official-registry restriction to registry runtime dependency
  closures; treatment of dev dependencies and native platform requirements.
- Yanks that affect new resolution while preserving locked release bytes.
- Source retention, mirrors, and a possible integrity/transparency service;
  a checksum alone does not make first-time resolutions globally consistent.
- Migration notices that do not automatically equate distinct identities.

Account administration, registry URL/API format, signatures, ownership
verification, and archive storage are not selected by the illustrative
manifest or discovery document. A central search index is a separate service
and does not become a naming authority by indexing packages.

## Log

### 2026-12-01, package-management specification

Recorded the registry phase after local/Git package management, with the
publication and identity constraints already captured in chapter 17.
