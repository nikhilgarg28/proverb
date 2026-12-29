# CI helpers

`validation_scope.py` keeps design proposals separate from implementation
regressions. A design-only range may change spec/design, surface fixtures,
documentation, `spikes/` and CI tooling. Any compiler (including xtask), Lean, std,
core-fixture or unrecognized path selects the full proposed corpus.

For a design-only range, a detached worktree retains the proposed code but
restores surface litmus, package fixtures and diagnostic examples from the
merge base. New semantic expectations are listed explicitly as pending in
the job summary. When such a range also leaves `.github/` alone, its compiler,
model and regression corpus are exactly the base's, which main has already
checked, so CI skips the jobs that only run them (`skip_implementation`):
the tests in `repository`, and `model`, `reproducible-linux-c` and
`compile-time`. A range that changes CI itself still runs them. On a push to main the pre-push commit is the base; on a PR or restack
run it is the merge base with the target branch. The
original checkout retains every proposed fixture for repository, syntax and
expectation checks. An implementation PR always tests its complete corpus.
This does not establish semantic support for the design or waive failures in
existing regressions. No decided fixture is removed or weakened in Git.

`python3 .github/scripts/test_validation_scope.py` checks the classification
boundary and actual worktree isolation. CI runs these tests before selecting
a validation root. `restack.sh` moves dependent branches after their base PR
lands; it does not merge them.

`compile_time_policy.py` lets a restack `workflow_dispatch` honor the current
open PR's `compile-time-change` label, just as a pull-request event does. It
requires the same repository, branch, commit and main base; absent approval
runs the gate and a failed API read fails the job. Tests reject missing labels,
stale commits, other branches/repositories and closed PRs.

## Reproduce a Linux C executable

After building `proverb-driver`, run the check on an x86-64 Linux Docker host.

```sh
python3 .github/scripts/reproduce_linux_c.py compiler/target/debug/proverb
```

The check writes a `Proverb.toolchain.toml` pinning the compiler and the
Linux/amd64 GCC image, then selects it with `--toolchain release`. It uses
one `Proverb.lock` to build a small two-package program in two clean source
trees at different paths. The native compiler and linker run with networking
disabled, the package builds use `--frozen`, and an invalid ambient `CC`
would catch a fallback. The check executes both programs and compares their
executable bytes and lockfiles. The result records the toolchain image,
compiler, lockfile and executable digests.

## Lean coverage

Run `python3 .github/scripts/lean_coverage.py --base origin/main` on committed
changes and `python3 .github/scripts/test_lean_coverage.py` for its controls.
The scope job checks the proposed tree even on design-only changes.

* In `lean/Reference/`, `lean/Proverb/` and `lean/SourceRunMain.lean`,
  precede new named Lean definitions with `-- spec: types.primitive` (one
  or more space-separated rule IDs) or `-- plumbing: encode a JSON result`
  (explain the nonsemantic work). Existing unannotated definitions are
  grandfathered outside the new source path. The lint recognizes ordinary
  `def` lines. It cannot detect a new choice inside an existing definition
  or tell whether a citation justifies the code. Reviewers should check
  these choices against the linked English and examples.
  Pass `--declarations declarations.json` to get the reverse index by
  file and line, including untagged entries. It also lists ordinary
  inductive and theorem declarations. CI saves this in
  `declarations-coverage.json`. A name can occur in several namespaces.
  Counts include examples and helpers in the audited directories.
* The [validity modules](../../lean/Reference/Validity/README.md) require
  citations on all recognized semantic definitions, inductives and theorems.
  `Stage` and `Traversal` supply generic proof infrastructure. List each
  module in `lean/Reference/Validity.lean` so that `ElabTests` builds it and
  checks the axiom dependencies of the named validity declarations.
  The inventory rejects the loss of the last validity theorem citation for
  a previously linked ID. It counts theorem declarations and distinct rule
  IDs separately. A citation alone gives no credit for an entire rule.
* For each rule a validity theorem cites, include the theorem in a part
  of [clauses.json](../../lean/Reference/Validity/clauses.json). Quote
  a unique passage verbatim, state the actual scope including assumptions
  and list the open obligations for the rule. A single theorem can serve
  several parts. The quotes within one rule must be disjoint. Whitespace
  is normalized. The source audit checks both directions of this mapping.
  The Lean audit resolves each cited theorem in the compiled module.
  A changed chapter can invalidate an existing quote. The report marks
  that rule stale, excludes its claims and exposes its entire text until a
  build updates the record. An edit introducing an invalid quote fails.
  For a superseded clause, `revisedBy` names the current rule. Those
  claims and their proofs remain auditable in `prior` and are excluded
  from the count of current claims. A reviewer must identify revisions.
* In `interactions.json` use `"result": "conflict"` on a joint theorem
  when the requirements it formalizes cannot hold together. This must
  be an incompatibility of the requirements themselves. An example with
  a stale expected verdict or a rejected alternative interpretation
  alone does not establish that. The report lists each such theorem
  with all the affected rules and excludes them from positive joint
  coverage while its anchors are current.
* A clause can cite a governing passage under `authority` when an accepted
  amendment changes the meaning of the original quote or syntax in an
  illustration. The audit checks the chapter's link to the named accepted
  RFC and the exact passage. In accepted RFCs with a separate
  `Rules revised when built` table, every row also enters `--surrounding`.
  An authority of the form `{"rfc": "0128", "revision": "..."}` cites the
  complete revision cell for an ID named in the rule column. Losing the
  ID, amending the quoted revision or withdrawing acceptance invalidates
  the claim. These rows are independent of the ordinary RFC Rules tables.
* A reviewed rule can carry a `witnesses` map from decided files in
  `litmus/` and `litmus-packages/` to its cited semantic theorems. The
  audit requires an entry for every accept or reject file directly tagged
  with that rule, including packages awaiting parser support. Record a
  source rejection that stops in name resolution before reaching the rule
  under `resolutionRejections` with its exact expected error. The audit
  checks that this is the only diagnostic and that the file is absent
  from the semantic witness map. Review the translation when a program
  changes. Executing a program against
  the checker is tracked separately.
* When a companion RFC replaces disputed package examples, pin the old
  inputs under `replaces` and the new inputs under `sha256`. Each map
  uses paths and SHA-256 digests. Before acceptance the old files stay
  disputed and the review stays open. After acceptance the old paths must
  be absent and every replacement needs its own theorem mapping. A mixed
  set, a changed input or an RFC that omits the rule fails the audit.
* The model job adds the output of `cargo xtask rfcs --rules-json` via
  `--provenance`. The spec ID sets must agree. A proposal alone does
  not justify a proof claim about the current language. Each row includes
  its English text, unmatched passages, applicable RFC history and pending
  changes. Unmatched text can include punctuation, examples or explanation.
  The separate `--surrounding` report records sections outside rule markers
  and the trust model. It cross-references literal mentions of IDs so that
  unnumbered revisions can be found. Classifying those passages, checking
  decisions and finding unstated assumptions still require human review.
* [Retirements](../../lean/Reference/Validity/retirements.json) preserve
  the English and history of markers that an accepted amendment explicitly
  removes from the target language. Each record names the governing passage
  or revision row and lists all accepted RFC numbers that xtask still
  attributes to each old marker. A new accepted basis, a changed passage
  or a competing revision requires review. These rules count as historical
  with `--provenance`. They earn no credit for a proof. Only record a
  whole-rule removal after checking its effective date and replacements.
  For example, chapter 80 explicitly keeps the old rules in force until
  their replacements land.
* A clause can use `"rfc": "0072"` to anchor its quote in the Design section
  of an accepted RFC whose Rules table names the same rule ID. These quotes
  carry their own proof links and preserve all unmapped text in the marked
  specification paragraph. A changed or withdrawn design makes its affected
  claims stale. Quotes from different sources have independent text spans.
* New rules need an explicit pending note in the log of a relevant file
  in `issues/`. This allows a design PR to precede the build PR. Changed
  rules need a new pending note or a review note explaining why the model
  already agrees. New single-source rejection files and new run lines
  must enter the source comparison or get a pending note. Use the full
  path for an example. For instance, a log could contain

  ```text
  - Lean pending `some.rule` — model the new form of call
  - Lean reviewed `existing.rule` — the clarified scope is checked by resolveBlock
  - Lean pending `litmus/topic/case.reject.prvb` — needs package loading
  ```

  Each note must be new in the range. A pending entry never grants coverage.
  Record the follow-up in the issue when adding the witness.
* The model job runs the [independent source comparison](../../compiler/xtask/README.md#from-source-through-both-pipelines)
  alongside the isolated comparisons. After full `lean-compare parse`,
  `resolve`, `types` and `source` runs, use
  `python3 .github/scripts/lean_coverage.py --runs --out rules.json`.
  Filtered runs cannot supply the full reports. CI publishes
  `lean-coverage` with per-case skipped regions, omitted diagnostic counts,
  source observations and a rule index that includes unlinked rules.
  The historical `lean/RULES.tsv` claims, linked definitions, instrumented
  translations and cited tests are separate. An absent link means missing
  inventory evidence. A link alone establishes neither implementation of
  the entire rule nor a proof.
* Place `-- spec: <rule IDs>` directly above a semantic `inductive` or
  `theorem` to index judgments and proofs separately. For example,
  `IntegerComparison` in `lean/Reference/Source.lean` specifies the
  mathematical result for evaluated integers. `comparison_valid` proves
  both directions for the operator selected by the translator. Review
  the statement and its assumptions against the English rules. It says
  nothing about operand evaluation, overloading or the rest of the stage.
  Prefer a small independent relation for each observable decision.
  Prove every emitted answer valid and account for missing answers
  separately, including rejection and termination where required.
* `lean/reference-gaps.json` bounds lexer exclusions, diagnostic gaps
  (including warnings in each stage's `ALL`) and type regions skipped per
  reason and target width. Whole skipped programs fail. The initial type
  limits come from the [main model run](https://github.com/nikhilgarg28/proverb/actions/runs/52038929620/job/160903077472).
  Changing file and node coordinates under the same reason is permitted.
  A new omission and a repaired one in the same category can cancel out.
  Inspect the per-case artifact, reduce limits as gaps close and explain any
  new exception in review. Parser cases left to the lexer include invalid
  generated input. Clean ASCII inputs must always reach the parser.

### Core rejection labels

CI emits `diagnostics-coverage.json` (locally use `--diagnostics FILE`).
This reverse lookup includes the file and line of each literal label
passed to `err`, set in a `rule :=` field, or supplied to the local
`bad` wrapper in `lean/Proverb/CoreSpec`. Computed arguments appear
separately. The source lint handles nested comments and ordinary quoted
strings. It is not a Lean parser. New wrappers, macros and generated
expressions can escape it. An exact ID gives a reviewer a starting point.
The scan cannot tell whether the rejection is reachable or justified.
It gives no credit in the rule coverage counts.

With `--base`, adding an unmatched label or computed argument in an
edited file fails the audit. Existing unmatched counts are compared
per file and label. Moving a site within the same file keeps the count.
A design edit that retires a rule exposes the mismatch without requiring
a simultaneous Lean change.

| Label without an exact rule ID | Where to review the behavior |
| --- | --- |
| `core.check.bind` | [Provisional bind decision](../../design/decisions/core-bind-names-place-value.md). An agent decision still needs owner review. |
| `core.check.clear` | [Consistency audit](../../issues/consistency-audit.md), CORE-7. Chapter 13 lacks this statement and its rule. |
| `core.check.const` | [Constants](../../spec/138-proposed-constants.md) and the [implementation issue](../../issues/constants.md). The current parameter path assumes `usize`. The distinct `core.check.const.item` concerns declared constants. |
| `core.check.place-tuple` | [Place tuples](../../spec/03-values-and-places.md) and [the proof component rules](../../spec/136-proposed-places-with-proofs.md). The latter cover only part of this label. |
| `fn.erase.signature`, `fn.erase.body` | Compare with [fn.erase](../../spec/80-proposed-permissions-as-structs.md). Review the checks individually, including the current restrictions on trait values, indirect calls and accessors. |

The one computed argument in the initial inventory is the label forwarded
by the local `bad` function in the implementation-foundedness checker.
The literal arguments to that wrapper are listed separately. No proposed
mapping above changes an emitted code or establishes the meaning of a rule.

### Rule transformation lookup

`transform_index.py --rule ID` lists the sites for one English rule across
stages and prints the current chapter and line in text mode. The generated
page links to the literal rule marker using a text fragment, so inserting
a paragraph in a design PR leaves the index current. In a viewer without
text fragments, search the linked chapter for the rule ID. `--transform ID` returns the owning rules, `--operation LEAN_NAME`
finds every registered view of one computation, and `--stage NAME` lists a
stage. Queries accept `--json`. Use `--write` to update the
[browsable index](../../lean/Reference/Validity/TRANSFORMATIONS.md) and
`--check` to verify the committed copy.
