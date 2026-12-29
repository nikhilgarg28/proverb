# Repository tooling

`cargo xtask check` validates repository artifacts; it does not establish
that a proposed source program compiles or runs. `repo.rs` reads rules,
single-source examples and issues. `rfc.rs` checks numbered RFC metadata,
provenance, package-case structure and the RFC-specific PR guards.

Use `cargo test -p xtask` for these checks' regression tests. Tests should
show both a valid artifact and the malformed/unauthorized variant that
must be caught. `cargo xtask context <rule>` includes package cases and RFC
status. `cargo xtask rfcs` lists the numbered records.
`cargo xtask rfcs --rules-json` emits the provenance of every current rule
ID. The report includes names inherited through renames, membership in the
frozen legacy inventory and the number and status of every applicable
non-rejected Rules row. Rewording alone grants no new authority. A proposal
can mention a rule that already binds. Legacy standing and open decisions
still require inspecting the original records.

RFC package cases may mark individual sources `unparsed` with a reason
while a proposed grammar awaits implementation. The checker reports these
as pending and rejects stale markers once the source parses. Metadata and
expectation-change guards still apply; this does not implement a grammar.

`pr-check` compares committed HEAD with its merge base. Its structural
errors always fail, even with `--allow-expectation-changes`. That flag
allows only the separately reported expectation changes; CI supplies it
when the owner's `expectation-change` label is present. The one structural
exception is `--allow-design-and-build`, which lets a branch change both the
design and the build; CI supplies it when the owner's `landing-step` label is
present, for steps that replay already reviewed history onto `main`.

Type-reference comparison runs the same corpus at pointer widths 32 and 64
in separate batches. Each input serializes the selected standard libraries
once, not once per program. Skip entries retain signature comparison by
default; an optional `include_root` flag reports a signature that is itself
unsupported. All omissions are counted. This comparison is not a proof of
source-to-core preservation.

Reference comparison retains diagnostic multiplicity: two independent errors
with the same code on one line must appear twice in each result. A set of code
and line pairs would hide a checker that silently drops the second error.

`diff-proof --fuzz N` checks the same typed proof request in the independent Rust
kernel and Lean's actual kernel, after `cd lean && lake build proof-kernel`.
It includes N generated derivations/mutations and N arbitrary dependent terms,
plus boundary cases. Input/output remain under `compiler/target/proof-kernel`
for diagnosis. Missing executables, truncated output and any disagreement fail;
no unsupported subset is silently dropped. The current vocabulary and remaining
source/core integration are documented in `crates/core/PROOF_KERNEL.md`.

`diff-unfolding` compares the frontend's module/receiver body-access policy with
`Reference.Unfolding`, after `cd lean && lake build reference`. It exhausts the
caller/owner combinations of a resolved module forest and distinct constructor
identities. Ordinary source name visibility, body typing and call elaboration
are separate checks; this policy comparison does not prove their preservation.
`diff-proof` also covers generated explicit-equation mutations and the actual
source certificates for required, default and supplied runtime trait members.

`diff-core` also compares the independent `comparison-certificate` generator.
It plants incorrect operands, operations, overwrite timing, returned results and
proofs in typed primitive comparison certificates; the existing four generators
remain separate. Lean exports the cases and both checkers must agree.

The separate `generic-witness` generator covers generic implementation evidence,
including dependent model/bound telescopes, merged actual arguments, declaration
arity, missing bounds, false witnesses and cycles. Actual-kernel source requests
include both supplied and inherited generic implementation laws.

The core proof-case exporter and proof-kernel reference run from `lean/`,
where Elan can find the pinned `lean-toolchain`. Neither command requires a
global/default Elan toolchain; output paths remain rooted in the repository.

`diff-proof-control --fuzz N` compares optional runtime-boundary/source-scope
metadata with the independent `proof-control` adapter. It checks exact kernel
contexts separately from source-visible facts and rewrites. The corpus covers
nested/empty scopes, terminal Boolean/enum branches, early returns, explicit proof
exports, generic moves, captured control dependencies, and binary conditional
value joins. Persistent join contexts retain proofs through later straight-line
assignments and calls; a fixed independently generated request checks that an
old value equation survives overwriting its runtime place. Invalid scope stacks,
forged proofs, unreachable/duplicate sites, later forks and loops are explicit
rejections in this adapter. The frontend also uses checked persistent contexts for proof statements, calls
and overwrites after continuing and nested joins; composed later-fork helpers
have separate fixed Rust/Lean tests rather than randomized adapter coverage. Source events grant no core evidence: final terms still check in the
ordinary kernels.

`diff-source-fact-scope --fuzz N` compares arithmetic source-scope overlays with
independent `source-fact-scope` checking. Cases include scoped call/assert/prove
facts, surviving actual control guards, joins, labeled loop transfers, duplicate
outer facts, malformed overlays, and generic functions/trait/impl members.
Generic preparation preserves declaration identity and exact structural overlays;
the selected function must support arithmetic source scopes. For the explicit-model
fixture, the ordinary caller now carries a typed requirement certificate. The
comparison checks that Core admits the original and rejects a forged certificate.
The arithmetic overlay also rejects the valid typed caller, whose source evidence
belongs to the typed checker.
Both comparisons count unsupported constructs as rejections. Neither establishes
source-map preservation, and unsupported shared-decoder forms remain outside the
compared fragment.

`diff-proof-loop --fuzz N` compares exact typed loop obligations with the
independent `proof-loop` adapter. The generated matrix includes scalar/unit and
arbitrary generic models, changed and read-only captures, actual calls, nested
labeled control, moved/unavailable carried places and malformed targets. This
entry derives obligations from actual core; it does not admit arbitrary callee
contracts or establish source-loop scope preservation. Whole-program kernel/
ownership checks and kept-template/source-exit tests run separately.


Named kept-proof joins have fixed independent Rust/Lean tests for changing
captured propositions and checked replacement. `diff-proof` rechecks their
actual source certificates in Lean, and `diff-source-fact-scope` admits the
whole source-produced generic program before its ordinary main overlay. The
randomized control adapter does not yet serialize these named join transitions;
its green result alone does not cover them or prove source-map preservation.


`diff-proof-loop` now compares actual trace reports as well as obligations:
source-representable boundary contexts, current models, frozen inputs, loop
signatures and labeled jumps. Static core shape maps Rust block indices to
Lean sequence paths; extra internal sequence nodes and duplicate equivalent
block boundaries are canonicalized. Every actual source boundary in that shape
must still agree. The matrix includes generic calls and primitive comparisons;
source kept/exit replay has separate fixed model and source integration tests.

Rust loop source/exit helpers have fixed tests against the independently written
Lean source/exit suites. They cover checked invariant substitution, explicit
current-version updates, lexical owners, dependent family binders, genuine
backedges and one shared exit proof transported to different break contexts.
Both sides admit the reconstructed generic certificates through ordinary core
checking. Source traversal invokes these helpers for represented source loops. Their
transitions are not yet serialized by `diff-proof-loop`; actual source certificates
are rechecked separately by `diff-proof`.


Historical compound capture recovery has fixed independent Nat/Bool, dependent
model and under-binder cases in `ProofCapturedTests.lean` and Rust join tests.
They cover different expression shapes on incoming edges, wrong models, invalid
witnesses and stale-current-value rejection. The source conjunction fixture is
additional integration coverage; it also accepts at the preceding baseline and
does not by itself test the new different-shape boundary. Native inferred types
round-trip through the represented vocabulary in `ProofContextTests.lean`,
including an opaque definition with dots in its name and invalid unused inputs.


Conditional proof exports compose the independent runtime trace/export helper
with the checked all-predecessor join in `ProofConditionalExportTests.lean`.
Missing and forged branch witnesses reject. Rust's source coverage separately
requires every explicit result leaf exactly once, and verifies lexical ownership
and early-return/loop composition. Actual source certificates are in `diff-proof`
and the source-scope corpus. The adapter does not itself establish preservation
of the source AST-to-boundary mapping.


Compound-condition integration combines fixed independent loop-exit tests for
checked alternative witnesses with actual source certificates in `diff-proof`.
The generic fixture includes short-circuit Bool and unsigned comparison paths,
zero/nonzero iterations and retained pre-loop proof values. Mutating the failure
connective is detected; explicit-break, stale-value and lexical-scope rejections
remain tested. Source predicate construction is still not independently parsed
by the Lean frontend reference.

The `signed-model` core comparison generator covers signed widths, exact
negative magnitudes, wrong-sign/successor certificates, invalid runtime ranges,
wrong model types and forged proofs. The fixed signed-model litmus also executes
all positive cases across the backend/profile matrix. Source signed-generic
certificates join `diff-proof` and source-scope comparison; this rechecks emitted
terms and does not prove source-to-core preservation.


The `aggregate-model` core generator plants changed field values, changed
nominal identity, malformed origin arguments, wrong model types and forged
certificates. Nonrecursive struct construction, generic model arguments and
field projection are decoded by the independent plan/control/loop adapter.
The struct and enum source fixtures contribute exact plan/loop comparisons and
actual kernel/source-scope requests. Nonrecursive enum models and constructors
preserve tags, payloads, nominal origins and generic model arguments. The
`enum-model` generator includes changed tags/payloads and malformed unused
metadata. The separate `enum-match` generator covers terminal and continuing
arms, exact payload binding, changed tags/values, incomplete coverage and forged
selected-variant premises. The control adapter compares terminal enum-arm
contexts from source; the ordinary certificate/kernel and source-scope corpora
include the complete source fixture. The control adapter also compares a source-produced continuing constructor match
under the persistent join mode. The loop adapter now compares enum matching and actual payload/constructor
telescopes, including source-produced terminal matches, backedges, breaks and
matches after loops. Its new `enum-loop` generator plants independent false
certificates under a loop cutpoint; every generated arm returns, so generated
cases alone do not cover backedges. The source fixture supplies that integration
coverage. Fixed native/Rust enum-arm transport tests reject wrong models and
arm scopes. Shared-value enum joins in loop-bearing source contribute actual kernel and
loop-trace requests, including generic and non-Copy payloads. Bare contracts on
whole generic/aggregate captures contribute actual kernel and source-scope
requests without an explicit proof statement. Wrong return values and constructor
tags reject at the source guarantee. The receiver fixture also promises its
returned field value, so replacing its body invalidates a real guarantee rather
than merely changing the body of a tautology. Source routing has no separate
Lean parser comparison. Logical match expressions and automatic routing for
contracts mentioning only calculated/projected aggregate values remain gaps.
`RuntimeModelTests.lean` and `RuntimeModelCoreTests.lean` cover nested/phantom
arguments, physical renaming, unused malformed metadata and checked source-point
type inference. Export/decode round-trip tests retain origin metadata.

`LogicalIfTests.lean` independently checks Boolean logical value selection and
the scoped equations used by proof-valued branches. Its wrong-tag and evidence
export controls reject. The source corpus also includes nested logical `if`,
generic/struct model values, explicit proof exports, trait defaults and runtime
result contracts. Actual source certificates reach the kernel and scope
comparisons and execute through the backend/profile matrix; this does not add
an independent Lean source parser for logical expressions. Proposition-valued
conditions and logical matches retain their explicit implementation gaps.

Generic replacement contributes source certificates, source-scope overlays and
actual typed loop traces through `generic-overwrite.prvb`. Native core tests
separately distinguish Copy, Discard and plain values, RHS-before-drop ordering
and stale equations. Dictionary and specialized backend executions check the
same fixture. General mutable/charter contracts, associated/projected replacement
and changing carried availability remain outside this increment.


Initializer-divergence source coverage enters the actual-kernel and source-scope
corpora. The independent frontend checks all functions of the new UI case at
both target widths, supplemented by native source-tree tests and mutation
controls. This adds represented frontend type coverage, not a general
control-flow inference algorithm or a source-to-core preservation theorem.

Explicit structural model reads contribute source certificates and source
scope checks through `generic-explicit-model.prvb`. Independent Lean plan
cases check readability and versioned values at exact core boundaries. The
source frontend comparison does not model the explicit capture's elaboration.

`generic-proposition-proofs.prvb` contributes exact emitted certificates
for multiple and single arms, abstract logical carriers and relation
parameters. The actual kernel checks each definition. The source-scope
comparison admits the complete fixture and checks a forged certificate.
The Lean source resolver compares named evidence after `@`. The type
comparison does not model proposition admission or proof elaboration.

`generic-recursive-proposition.prvb` adds certificates for a least closed
predicate family, indexed recursive premises, disjunction, and universal
premises. `diff-proof` rechecks those emitted terms, while
`diff-source-fact-scope` compares the fixture's represented runtime boundaries.
The native Lean fixed-point tests independently check the underlying logical
construction.

## Manifest comparison

From `compiler/`, build the CLI and give the resulting binary to the matrix.
Adjust the binary path if `CARGO_TARGET_DIR` is set.

```sh
cargo build --release -p proverb-driver --features jitter
cargo xtask package-matrix target/release/proverb > /tmp/packages.jsonl
cargo xtask package-matrix target/release/proverb fn-entry/main-
cargo xtask package-matrix target/release/proverb --script > /tmp/sources.jsonl
cargo xtask package-matrix target/release/proverb --test > /tmp/test-builds.jsonl
```

An optional prefix selects names under `litmus-packages/`. Each decided
fixture with an entry manifest and no HTTP(S) URL in a manifest gets fresh
directories for the two offline `check` commands. The `fn-entry/main-`
cases also select `--executable`. Each JSON line records both verdicts, error
codes and whether a single error matched the fixture's file and message
substring. A warning cannot satisfy a rejection.

Use `--script` before the prefix for a separate source-only comparison.
This selects fixtures containing just the entry manifest and its sibling
`main.prvb`. Both compilers check the original file as a script,
bypassing manifest resolution. The JSON field `script` distinguishes these
observations. A source success leaves the manifest result unchanged.

Use `--test` to build the test targets of fixtures citing a `test.*` rule.
Each driver runs `test --offline --no-run --json` with one job in a fresh
directory. The field `test_build` distinguishes these rows. A build event
cannot satisfy a diagnostic expectation. No guest tests run. Filters,
platforms and other steps described in a scenario are outside this check.

The command exits unsuccessfully for a Chapter 13 verdict or diagnostic
mismatch. The summary counts these and the skipped cases. A missing corpus,
malformed diagnostics or an abnormal exit also fails the command. Legacy
results are for comparison. Some fixtures require other commands, platform
settings, or test execution, so this survey is for triage. It cannot
establish parity for those scenarios.

## Chapter 13 erasure against Lean

Build `core-erase` with Lake in `lean/`, then run `cargo xtask lean-compare erase`
in `compiler/`. Use `--only <substring>` to select program names or `--verbose`
to show both results on disagreement. Each selected accepted fixture must
have exactly one model answer. The compiler admits it once and compares
canonical IR under all three policies. Equal errors with the same statement
path count as blocked policies. Different errors count as disagreements.
Either fails the command.

Add `--units` to pack and decode every function selected by an eligible
`main` and emit one Cranelift object per unit in each optimization mode.
The command reports missing bindings, unsupported closures and programs
without an entry separately. This checks emission even on untaken paths.
It does not run these objects or compare their behavior with Lean.

Duplicate, missing and unexpected results fail the comparison, as does an
empty selection. The fixtures share a sealed prelude. Each gets its own
term store, released after its three comparisons.

## From source through both pipelines

Build with `(cd lean && lake build source-run)` from the repository root.
Run `cargo xtask lean-compare source` in `compiler/` with the same native
backend dependencies as `diff-run`. For one side alone, from `lean/`,
`.lake/build/bin/source-run requests.json 3` reads a JSON array of objects
with string fields `name` and `source`. Give a successful program a
parameterless `main` returning a scalar. The number is the specialization
threshold.

The joined comparison complements the isolated stage tests. An isolated
test gives both implementations the same input to localize a difference.
The joined test sends no Rust trees, bindings, types or expected answers
to Lean. Each side lexes, parses, resolves and checks a single module.
Successful executions use standalone modules without implicit libraries. Compare
the selected program's name bindings, signatures, local and expression
types before execution. Each side elaborates its own Core program. Lean
checks its translation, runs it, erases it three ways and runs the IR.
Rust checks and erases its translation and executes each distinct IR with
C, Cranelift and LLVM in two profiles each. Compare all results with the
litmus result or the generator's independent expectation.

Rejections use the standard prelude. Lean receives the source of
`foundation` and `std`, the module and spec-block layout, and the list of
reserved names. It parses and resolves the libraries itself, then checks
the client against their declarations. The loader and name inventory
are shared inputs. This does not validate library bodies. Both sides must
reject at the same first stage and each must produce exactly the expected
multiset of error codes and primary lines. Wording, order and warnings
are ignored. A partial check, missing answer, panic, invalid Core or stuck
execution fails the selected case.

The first subset covers ordinary scalar functions, by-value parameters,
decimal integers, booleans, local declarations and assignments, discards,
unit returns, calls, comparisons, conditionals and short-circuit operators.
Expansion, std calls, generics, trait evidence, ownership translation and
contract translation remain outside the execution subset. The facts
compared here are the ones exposed by the resolution and typing
references. Comparing all typed
tree decisions, including implicit operations, and exact logical terms
remains work for the individual references.

### Find the next missing cases

After building `source-run`, run `cargo xtask source-census` in `compiler/`.
It surveys rejected files and accepted files with run instructions. The
report in `target/lean-compare/source-census.json` has one entry per file,
including rule IDs, expected diagnostics, observed stages and skipped
regions' reasons. Use `--only <substring>` for a smaller run in a separate
`source-census-selection.json`.

The survey checks the original files through typing with the prelude,
without synthesizing a call. It counts each file once. Separate multi-file
inputs first, then agreed rejections, then compiler errors that differ from
the fixture. Among incomplete checks, count logical type indices before
generic requirements, then other skips. Separate disagreements from cases
where both front ends finished. For those remaining cases use the expected
diagnostic family or report the need for translation and execution.
An earlier blocker can hide later ones. A difference may be a limitation
of the harness or the target configuration. Investigate before attributing
one to the language or a compiler. The survey never changes the manifest
or awards execution coverage. Rerun `cargo xtask lean-compare source` to
validate the selected files.

### Extend the comparison

* Add the relative path below `litmus/` to `lean/source.json`. For a
  successful file list the scalar return type of each `//~ run:` call in
  order, separated by spaces. Use `main` for a direct `main()` run to
  preserve the existing entry point. For other calls the harness appends
  a fresh `main` returning the actual call result. The expected value stays
  in the harness.
  For a rejected file use `reject`. Single-file cases with one
  `P00xx` error enter automatically.
* Link the definition to the rules it interprets. Record each new
  translation choice with `mark` and add its rule IDs to `steps`.
  The comparison requires the observed step set to equal the declared
  one. A step records translation, including branches a particular call
  may never take. Include inputs on both sides of the decision and
  deliberately weaken the translation to confirm the comparison fails.
* If the English rule leaves a choice open, raise a decision issue. Keep
  unsupported cases visible. Never silently use the Rust result to resolve
  the choice in Lean.

See [the coverage checks](../../.github/scripts/README.md#lean-coverage)
for CI reports and the process for changes landing in separate PRs.
