# RFC 0095: Retire loose source loading

- **Status:** proposed
- **Issue:** issues/explicit-source-inputs.md
- **Supersedes:** none

## Summary

Retire the prototype directory loader and its flag. This changes only the
loose-source clause of RFC 0006's package discovery decision. Preserve
single-file packages, explicit module selection and Core JSON input.

## Motivation

A crate root declaring `pub mod math;` can load `math.prvb`. The old
loader treated the same file as part of the package root. A directory
named `math` meant yet another thing, grouping all source files beneath
it by directory. A compiler test could pass with imports that a normal
program could never resolve. The standard library even needed generated
copies of paired spec and implementation modules for that loader.

## Design

- Run `proverb run demo.prvb` for one file. The script rules select the
  package, including any manifest frontmatter. No ancestor manifest is consulted.
- Run `proverb check demo/` for a directory. Use the nearest manifest,
  its crate roots and the modules those roots declare. An unreferenced
  file cannot inject a declaration. A manifest-free tree cannot fall
  back to recursive source discovery.
- Reject `--loose` as an unknown option on source commands, including
  parsing and formatting. Retain raw-file syntax tools. Parsing a file
  does not imply creating a package from its siblings.
- Keep `--core` separate. A JSON file never causes manifest discovery.
- Use explicit module roots for the bundled library and replacements.
  Keep spec and implementation pairing intact. Do not synthesize a
  concatenated module to simulate the old loader.

Migrate runtime clients to scripts or manifest packages. Where a frozen
fixture used implicit imports, provide explicit declarations and imports
in its test harness and preserve the original bytes and assertions.
An in-memory test may supply its own crate tree directly. It must specify
the boundaries explicitly. A migration cannot count a different rejection
as evidence that the original rule was enforced.

## Rules

| Rule | Examples |
|---|---|
| `pkg.root` | `litmus-packages/packaging/explicit-tree.accept.json`, `litmus-packages/packaging/implicit-tree.reject.json`, `litmus-packages/packaging/retired-source-option.accept.json` |

The RFC 0006 scenario in
`litmus-packages/packaging/root-discovery-missing.accept.json` remains
unchanged. Its no-discovery guarantee holds for a retired flag because
option validation fails before discovery. Core input continues to work.
The package fixtures are paper examples. The CLI option boundary belongs
in driver tests because rejecting a retired option happens before any file
is opened.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | One set of import, visibility and coherence checks. |
| Contracts, logic and proofs | The public spec and its implementation are checked together. |
| Ownership and permissions | No changes to moves, loans or root grants. |
| Erasure and runtime behavior | Preserve results and entry validation. |
| Modules, compilation and caching | Use existing script and package cache identities. No compatibility lookup for old entries. |
| C interoperability | Keep header lookup relative to the program under test. |
| Diagnostics | Migrate fixture path prefixes while preserving diagnostic codes and source locations. |
| Trust model and Lean model | No new trust, Core forms or proof rules. |

## Alternatives

Keeping a test-only directory loader would preserve the discrepancy for
compiler tests. Giving every sample a manifest would complicate single-file
tests without adding module boundaries.

## Prior art

Rust uses explicit module declarations both when invoked through Cargo
and when compiling a crate root directly.

## Unresolved questions

None for source selection. Directory layout within std can change separately.
