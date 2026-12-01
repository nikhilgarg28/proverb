# Implement the accepted name-binding rules across the pipeline

- **Kind:** task
- **Status:** open
- **Rules:** `mod.names.namespace`, `mod.vis.signature`, `mod.impl.package`, `mod.import.forms`, `mod.package.name`

## Goal

Implement the accepted N1-N16 decisions in
[resolution-choices](resolution-choices.md), whose closure records owner
decisions rather than completed implementation. Preserve declaration
identity, namespaces, visibility, scope and package ownership through
parsing, Rust and Lean resolution, type checking and elaboration.

## Required work

- Represent independent type/value lookup and multi-namespace imports,
  retaining unique declaration identities through aliases.
- Implement direct declaration imports and per-entry aliases, rejecting
  whole-list aliases and duplicate imports, including identical targets.
- Check signature/contract dependencies, field and ordinary method
  visibility, inherited interface visibility and implementation location.
- Enforce patterns, generic/value/contract scopes, declaration scope and
  binding-group uniqueness without silently accepting unsupported forms.
- Reconcile changed references in elaboration and backend entry paths;
  preserve resolved identity instead of reconstructing it from spellings.
- Extend independent Lean frontend checks and comparison coverage. The
  resolver comparison currently omits P0105-P0107/P0109; the type
  comparison omits P0204. A successful comparison of other codes does not
  validate these rules.
- Update diagnostics, litmus outcomes, stage descriptions and fixtures.
  Run meaningful rejection/mutation checks, Lean comparisons, repository,
  Rust and core/backend regression checks, and relevant performance checks.

## Package naming boundary

N16 requires manifest-supplied names for normal packages and permits
explicitly named frontend test inputs. The accepted package-management
work in [PR #36](https://github.com/nikhilgarg28/proverb/pull/36) supplies
the broader model but leaves exact format choices in its package-formats
issue. Implement the naming policy against that agreed input boundary;
do not silently choose an incompatible manifest schema or conflate short
source names with canonical package identities. Report any remaining
format decision as a concrete blocker, completing independent work first.

## Verification and publication

Keep implementation in a build PR separate from the name-binding design
PR. Report actual covered checks and unsupported surfaces. Do not merge
or push to main. Compiler slowdown may be accepted when required, but
measure and report it and use the repository's existing performance gate.

## Log

### 2026-12-01, owner-authorized background reconciliation

The owner completed N1-N16 and requested a specification PR followed by
compiler/Lean/litmus synchronization in the background while interactive
type-checker review proceeds. Opened this task to separate implementation
completion from the closed decision record.
