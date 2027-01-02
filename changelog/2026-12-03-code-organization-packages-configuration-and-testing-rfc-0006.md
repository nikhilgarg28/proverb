# Code organization, packages, configuration and testing (RFC 0006)

2026-12-03

- Adopt explicit modules and descendant privacy, with crate identities and
  module signatures for separate compilation.
- Add registry-free package identities, workspace manifests, crate dependency
  scopes, platform request composition and proof-aware public exposure.
- Select cfg before semantic checking and define checked built-ins, test
  discovery and process-isolated execution.
- The owner accepted the RFC on PR #57 for implementation on PR #72.
  Portable package and build-task protocols remain separate decisions.
