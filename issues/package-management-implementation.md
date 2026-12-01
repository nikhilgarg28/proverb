# Implement package management and its conformance scenarios

- **Kind:** task
- **Status:** open
- **Blocks:** manifest-aware source builds and package-manager CLI commands
- **Rules:** `pkg.manifest`, `pkg.import`, `pkg.lock`, `pkg.check`, `pkg.cache`, `pkg.timings`

## Goal

Implement [chapter 17](../spec/17-packages.md) in stages after the relevant
format and interface decisions. No manifest implementation is included in
the design PR. Existing source/core commands retain their documented behavior.

## Required behavior

1. Parse manifests; select source roots; provide the compiler with package
   identities and direct dependency alias maps. Update the resolution/type
   references where those boundaries affect Lean and Rust behavior.
2. Add local/workspace resolution, then authorized Git/domain fetching,
   exact locks, source integrity, caching, offline/frozen modes, and vendoring.
3. Add release ranges and optional registry operations after their designs.
4. Preserve checking of all selected source and declaration-based incremental
   invalidation. Report package stages separately from erasure, each backend,
   external C compilation, linking, and program execution.
5. Treat publication policy, explicit root overrides, native dependencies,
   and ordinary/development graphs as distinct inputs.

## Verification

[Package scenarios](../litmus/packages/README.md) state accepted and rejected
operations without disguising manifests or network histories as Proverb
source. They are normative examples, not executable tests today. Build a
fixture runner that materializes local files and controlled Git/discovery/
registry services and tests both sides of every rule. Use no live service
for deterministic conformance tests. Observe requested network operations
to verify offline/frozen cases; compare complete graphs and bytes.

Extend `xtask check`, coverage, context, and expectation-change guards to
understand these artifacts. Today those tools count only `.prvb` litmus;
TOML scenario fields must not be mistaken for executed tests or proof that
package-manager implementation exists. Port scenarios into concrete fixtures
without weakening their outcomes. Mutate each implemented check and confirm
that its rejecting neighbor fails. Include missing inputs, moved refs,
identity mismatches, graph conflicts, unauthorized overrides, migrations,
and private-to-public fallback attempts.

The existing compiler/backend tests are not substitutes for these checks.
The fixture format is a design-example container, not the manifest wire schema.

Rule citation counts are not clause coverage. Port each decided scenario
into a directory fixture with concrete manifests, source files, discovery
responses, and a fixed command, and vary one input at a time. Required gaps
include self-name/alias collisions, reserved package name `std`, loose-source
fallback without parent search, cached offline resolution, hosted moves in
locked/frozen modes, and the workspace-root and substitution cases once
their decisions are made. Compatibility examples should compile a concrete
consumer or interface implementation against both declaration versions;
they do not test what a publisher says in release metadata.

The package resolver owns dependency-cycle and selection-conflict diagnostics
at manifest entries; source name resolution owns inaccessible import paths.
Add codes and rendered fixtures with the implementation, using the common
diagnostics standard, rather than assigning placeholder codes in design data.

## Out of scope

No automatic trust in downloaded native artifacts, no arbitrary dependency
build scripts, no multiple selected versions of one identity, and no silent
cross-authority identity merging. Registry infrastructure follows its own
design issue.

## Log

### 2026-12-01, package-management specification

Recorded the implementation contract and the coverage-runner gap for the
design-only package-management PR requested by the owner.

### 2026-12-01, PR #36 review

Clarified that schema/citation checks establish neither clause coverage nor
behavioral conformance. Recorded concrete fixture requirements and diagnostic
ownership, including compatibility counterexamples in both caller and
interface-implementer directions.
