# Portable Git source and lock formats

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's Cargo-compatible versioned lockfile decision for PR #72

## Question

Which interoperable formats should implement the agreed Git distribution
semantics? This is the concrete source-distribution part of the
[open package formats decision](https://github.com/nikhilgarg28/proverb/blob/codex/code-organization-rfc/issues/package-formats.md)
for [RFC 0006](https://github.com/nikhilgarg28/proverb/pull/57).

## Proposed wire formats

| Input | Proposed format |
| --- | --- |
| Canonical identity | Lowercase DNS authority and an exact, case-sensitive slash-separated package path in portable ASCII. Reject empty, dot and parent components. GitHub identities spell owner and repository in lowercase and use exactly those two components for the repository boundary. The remaining components name the package directory. |
| Independent discovery | GET `https://AUTHORITY/.well-known/proverb/v1/PACKAGE.toml` over HTTPS. The record contains `version = 1`, the exact `identity`, an HTTPS `git` URL and `subdirectory`. The response from the naming authority authorizes that exact locator. Reject redirects and cross-identity substitutions in the first format. Credentials stay outside manifests, discovery records and locks. |
| Selected Git source | Record the authorized repository, selected package directory, full Git commit, declared identity and version, and an algorithm-tagged source digest. Preserve the original authorized source and replacement provenance for a selected patch. |
| Source digest | SHA-256 over the selected directory's tracked files in bytewise path order. Begin with the ASCII bytes `proverb-tree-v1` followed by a NUL. For each entry, feed its raw package-relative path length as a big-endian u64, path bytes with slash separators, one byte for the executable bit, the raw blob length as a big-endian u64, and blob bytes. Include tracked manifest and dotfile entries. Begin with regular files and reject links and submodules in the selected tree. Fetched sibling packages have their own records. |
| Local source | Canonicalize aliases and symlinks and serialize local manifest paths relative to the owning workspace directory using slashes. Permit relative parent components for explicitly named sibling development packages. Relocate those files with the workspace to replay the graph. |
| Root lock | Versioned TOML with `lock-version = 1`, a sorted package-instance array, and a sorted declared-edge array. Edge origins encode consumer package, crate selector, normal or development kind, platform predicate and original dependency key. Each edge records the exact selected instance and its version, feature, default, cfg, optionality and visibility requirements. Default and feature projection still operate on selected build contexts. |

For example, `github.com/acme/toolkit/codec` and
`github.com/acme/toolkit/parser` share the stored Git repository. Their
release tags and source digests follow their respective directories. A moved
`codec/v1.2.3` tag leaves a recorded commit and digest intact. A locked
offline build can verify those cached bytes without consulting GitHub.

An alternative is to serialize Git tree object IDs. That keeps the first
encoding smaller and ties verification to the origin's Git object format.
An independent source digest also supports verification of future vendored
or mirrored source bytes.

Host task input enforcement, SDK and native provider pins, target capability
descriptions, and publication protocols need their own approved interfaces.
A source lock establishes source selection and integrity. Reproducing linked
artifacts also depends on those build and toolchain inputs.

## Log

### 2026-12-04, PR #72

Prepared exact proposals for the open source-acquisition and lock formats.
The build PR implements Git ref selection and object reading, release
matching and manifest validation independently of a portable lock format.

### 2026-12-04, owner decision for PR #72

The owner chose to use as much of Cargo.lock as fits and delegated the remaining
format choices. The implementation uses `version = 1`, `[[package]]`, `name`,
`version`, `source` and `checksum` as in Cargo's layout, with Proverb's own
semantics. Git `source` values use `git+HTTPS-URL#full-commit`. Proverb adds
`identity` and `subdirectory` for distributed packages, workspace-relative
`path` and `metadata-checksum` for local packages, and `[[package.dependency]]`
records naming the declaration table, alias, request and exact selected package.
The other portable formats follow the proposal above. Toolchain and host-input
protocols remain part of the separate package-formats decision.
