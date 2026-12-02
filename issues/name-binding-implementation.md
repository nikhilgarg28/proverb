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
- Extend independent Lean frontend checks and comparison coverage to
  include the formerly omitted resolver P0105-P0107/P0109 and type P0204
  checks. A successful comparison of other codes does not validate these
  rules.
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


### 2026-12-01, pipeline reconciliation

Implemented namespace-aware Rust and independent Lean resolution, direct
and per-entry imports, visibility/scope/pattern checks, interface-member
rules, package ownership through type/import aliases, inherited method
visibility in both type checkers, and declaration-preserving core naming.
Added noncapturing block-local function collection/lowering and scalar-call
rejection. Added frontend verdict tests and backend execution coverage.
Resolver comparisons now include P0105-P0107/P0109, and type comparisons
include P0204; multi-namespace imports no longer discard one compared binding.
These comparisons are not source-to-core preservation proofs.

The task stays open. Exact manifest encoding remains in the existing
package-formats decision of PR #36. `read_named` tests relocation and
invalid explicit metadata, but the CLI compatibility loader is not a
normal manifest build and does not satisfy the missing-manifest requirement.
The separate proposition-namespace-qualification decision records the
competing logical-family prefix that N1/N12 do not settle. P0114 marks that
case unsupported without selecting a meaning. Existing unsupported logical,
generic, closure/capture and full interface-default elaboration remain
reported by their stages; the name-binding work does not claim that those
language fragments are executable merely because name resolution succeeds.

### 2026-12-01, validation and remaining coverage

All 62 name-binding litmus cases (30 accepted, 32 rejected) have explicit
frontend verdict checks. Of the 30 accepted cases, 17 elaborate completely;
13 still report P0300 for existing unsupported logic functions, generics,
interfaces, tuples, proof-result expressions, constants or scalar matches.
Those outcomes have not been weakened. The new execution test combines
imports and aliases, same-spelled type/value declarations, file-private
helpers, forward block-local functions and an aliased Copy class; it returns
44 through sanitized optimized C and both Cranelift profiles.

The Rust workspace passed 90 tests, formatting and clippy. The repository
check reported 496 rules, 247 examples and 81 issues, with zero errors and
two existing warning categories. The build-only PR check against the design
commit reported zero errors and zero expectation changes.

The independent Lean resolver compared 399 of 400 programs (6,615 names,
144 errors) with zero disagreements; one C-header program remains omitted.
The type reference compared all 400 programs (4,904 types, 105 errors), with
zero disagreements, but still omits function bodies containing ProveExpr
(14), UsingExpr (1), UsingStmt (11), WithPerms (8) or WitnessExpr (3).
Mutation checks detected disabled signature visibility, package ownership,
method privacy and Lean P0105 checks; all mutations were restored.

Lean's 190 core litmus cases and 20,000 random checks passed with no accepted
undefined behavior. Rust/Lean core comparison found no disagreements in
those fixtures and random programs. Runtime comparison checked 200 random
programs and executed 138 through sanitized C and both native profiles,
with zero disagreements. These core regressions do not establish a proof
that source elaboration preserves meaning.

The isolated instruction gate against the design parent `ea423a5` measured
resolution at +5.48%, types at +14.81% and elaboration at +4.31%. Resolution
and types therefore fail its 5% threshold; the owner authorized necessary
compiler slowdown, which is reported with the `compile-time-change` label.
Core checker counts were effectively unchanged and parser counts fell 0.26%.
An earlier overlapping benchmark regenerated the gate's inputs midway;
that invalid gate result was discarded and the gate rerun alone.

### 2026-12-01, remove avoidable compile-time overhead

Profiling the implementation found that rediscovering block-local functions
with a recursive body walk consumed 12.49% of type-checking instructions.
Resolution now retains those declaration nodes while visiting their scopes,
and type signature collection reuses the index. Name lookup also avoids
temporary candidate vectors, and successful signature visibility checks no
longer clone the diagnostic owner's name.

The instruction gate against `ea423a5` now passes: resolution is +4.59%,
types +0.31%, and elaboration +2.80%. The earlier figures were +5.48%,
+14.81%, and +4.31%, respectively. Parser and core checker measurements
remain within the gate. No accepted rule or rejection was removed.

All 91 Rust tests, clippy, repository checks, core regressions and the
independent Lean frontend comparisons passed; comparison omissions are
unchanged. The execution test now exercises sibling local declarations
after an inner block. A new test verifies that an unused local function's
body is checked; disabling declaration indexing made that test fail, and
restoring it made it pass.

### 2026-12-01, resolution hot paths

On the owner's request to speed resolution further, removed heap allocation
for single-segment paths and deferred generic-argument declaration lookup
until a segment actually has arguments. Typo-distance calculation rotates
references to its three rows instead of copying two 64-cell rows for every
character; its results are unchanged. An exhaustive comparison of short
ASCII/Unicode names against a full distance table checks that representation.

The final gate against `ea423a5` passes: resolution -7.44%, types +0.31%,
elaboration +2.79%, parser -0.18%, and both core programs effectively
unchanged. On an additional error-free input of 32 modules and 3,200
functions, resolution fell from 43,214,331 to 37,656,747 instructions
(-12.86%) relative to the initial implementation; both runs reported zero
errors. The separately profiled mixed corpus fell 12.06%. These are stage
instruction counts, not a claim about total application build wall time.

All 92 Rust tests, formatting, clippy and both Lean frontend comparisons
passed after these changes. Name bindings, diagnostic snapshots and the
previously reported comparison omissions are unchanged. The implementation
no longer needs a compile-time regression waiver.

### 2026-12-01, restack after the specification merge

Rebased the single implementation commit onto `c6592da`, retaining the
upstream core-checker and alias-lowering changes. Resolved the sole text
conflict by retaining all 22 common, 3 upstream and 6 name-binding benchmark
records, and regenerated the question index's decision count.

Post-rebase validation passed: 92 Rust tests, formatting, clippy, repository
checks (496 rules, 251 examples, 81 issues; zero errors and two warning
categories), and the PR guard against main with zero expectation changes.
Lean resolution compared 413 of 414 programs (one C-header omission), and
types compared all 414; both reported zero disagreements. Type-body omissions
are now UsingExpr (1), UsingStmt (11) and WitnessExpr (3). The 190 core litmus
cases, 20,000 random core comparisons and 138 runtime executions out of 200
checked programs also passed without disagreements or accepted undefined
behavior in the model.

The instruction gate against current main passed: resolution -7.40%, types
+0.53%, elaboration +3.32%, parser +0.03%, and both core programs slightly
below the baseline. The PR is ready for review with the existing owner
decisions and unsupported surfaces still tracked above.
