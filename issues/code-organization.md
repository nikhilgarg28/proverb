# Code organization, packaging, configuration and testing

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner acceptance of the revised RFC 0006
- **Rules:** `mod.module`, `mod.vis`, `mod.coherence`, `cfg.selection`, `test.declaration`, `test.termination`, `test.report`, `test.isolation`, `builtin.syntax`, `builtin.assert`, `text.debug`, `pkg.manifest`, `pkg.fetch`, `pkg.crate.dependencies`, `mod.dependency.exposure`

## Question

Adopt the complete recommendations in [RFC 0006](../design/rfcs/0006-code-organization.md)?
The owner requested the module/descendant-privacy direction, selected-program
cfg semantics, unit/custom/Result-returning tests, fast iteration, and one RFC.
This issue makes the remaining precise boundaries reviewable, not silently accepted.

| Decision | Recommendation | Alternative / consequence |
|---|---|---|
| O1: module roots | Explicit inline/out-of-line mod; lib.prvb, main.prvb, bin/ | Keep implicit directories/file privacy; moving tests changes access |
| O2: privacy and paths | Descendant privacy, crate/self/super paths, restricted pub, explicit re-exports | Keep package visibility and canonical-only paths; layout leaks into APIs |
| O3: compilation | Module signatures and separate compilation, item caches within them | Crate-sized body work would violate the compile-time goal |
| O4: proof opacity | Preserve RFC 0008 explicit opening and its module/receiver authority; track body dependencies | Implicit body visibility would hide proof dependencies |
| O5: implementation placement | Owner crate, declaration-only coherence index; trait methods require the trait in scope | Keep module-local impls, limiting source rearrangement; covered local trait-argument ownership adopted in P12 |
| O6: cfg | Declared predicates, Rust structural placements, cfg! and cfg_attr, selected program only | Whole-item-only gating duplicates declarations |
| O7: cfg composition | Additive features plus exact cfg; no per-caller duplicate instances | Defaults/local groups adopted in P03a; context boundaries and independent production validation adopted in P03b; optional activation/forwarding adopted in P05 |
| O8: test API | #[test] fn() -> R where R: Termination; consuming Report conversion, unit/Result/custom returns; both assert! and expect_eq(...)? | TestResult-only restricts ordinary test functions; an exit code loses structured diagnostics |
| O9: isolation | Fresh process per test, bounded concurrency, reusable executables | Threads cannot contain abort; process reuse weakens state isolation |
| O10: workflow | Normal-config validation plus unit/integration test targets; Cargo-style path filters with optional strict matching and warm item caches | Test-only validation can hide production cfg errors |
| O11: built-in syntax | Reserve bare name!(...) for fixed built-ins, checked assertion wrappers, no general macros; debug! alone is removable | Ordinary functions cannot provide the same capture and lazy evaluation |
| O12: error reporting | Explicit consuming IntoTestFailure, bounded owned diagnostics, always-enabled fatal output adapter over existing diagnostic trust boundary | Blanket formatting may discard linear errors; removable debug output loses failures |

| O13: package/crate units | One library per package, multiple binaries/tests and multiple independently versioned packages per repository | Several libraries in a package share a version and complicate selection |
| O14: manifest | Proverb.toml format 1; shared package dependencies plus additive crate-local source entries under P06a | Replacement lists allow exclusions but make empty tables remove shared edges; automatic own-library edges adopted in P06b |
| O15: distribution | Authority/package-path identities, fixed GitHub repo/subdir split, authorized domain discovery, repository snapshot fetch cache | Registry-only discovery is unnecessary; package-only acquisition can come later |
| O16: selection | Owner chose incompatible-version coexistence and mandatory unification within each compatibility line; exact cfg plus feature unions per P03; lock preference and exact path snapshots retained | Cargo requirement grammar adopted in P02; same-version snapshots and release ambiguity settled in P17 |
| O17: visibility | Private crate edges by default; public closure covers contracts/models/traits/C layouts and re-exports | Package-wide exposure could let one sibling authorize another's API |
| O18: remaining formats | Preserve explicit wire/native/registry follow-ups in package-formats | Paper manifests do not authorize guessed discovery/lock protocols |

## Related work

The subsequent [Rust audit decision queue](code-organization-audit.md) records
the completed policy audit: routine Rust/Cargo alignment, three approved material
bundles and preserved agreements. The owner accepted the consolidated RFC. Its implementation is tracked in PR #72.

RFC 0002 supplies local try boundaries; it remains proposed. Root capabilities
are governed by the executable-entry rules and their own open decisions.
The dependency-visibility proposal and registry-free package model are now
consolidated in RFC 0006. PR #43 retains the original RFC 0001 review history;
PR #36 retains the predecessor package record. Wire formats remain in
[package-formats](package-formats.md).
Feature union is now an explicit P03 decision; it was not implied by cfg syntax.
Defaults/local groups are P03a decisions; P03b adds modern Cargo context boundaries
and independent production feature validation during the default test command.
P04a adds platform dependency tables; P04b retains their off-platform requirements
in version resolution and lock coverage while compilation stays platform-selected.
P05 adds Cargo-style optional dependencies and strong/weak feature forwarding.
P06a uses shared package requirements plus additive crate-local requirements.
P06b/P06c3 give binaries/integration tests an automatic own-library edge when the
package has a library, preserving crate privacy and direct/transitive distinctions.
P06c3 removes explicit own-library configuration and executable dependency-exposure
checks; matching external aliases are rejected and library API checks remain.
P06c1 rejects unconditional shared/local key repetition; authors move requirements
into the individual crates instead of merging declarations.
Matching platform requests compose per selected crate, target and kind.
All-platform resolution and the unconditional shared/local ban remain.
The build tasks are tracked in [code-organization-build](code-organization-build.md).
P07 allows compatible normal/dev entries to share a key, combining active test
requests without activating development edges in production. P08 uses nearest
manifest discovery and an owning workspace resolution context, including when
selecting a member by explicit manifest path.
Scope::Needs is recorded in RFC 0006 for traceability, with its actual spec
patch in a separate stacked PR, as requested. No second RFC is created.

## Log

### 2026-12-02, owner request

Requested one RFC and PR for Rust-like modules, descendant privacy,
crate/package terminology, fine compilation, cfg and the test structure/harness.
Requested a separate Scope::Needs change, without another RFC.

### 2026-12-02, owner refinement

The owner agreed to Termination-style test returns, both aborting assertions and
fallible expect helpers, fresh processes initially with pooling deferred, and
reserved bang syntax for built-ins. Requested updating the existing RFC.
The revision preserves linear cleanup through consuming report/error conversion
and distinguishes removable debug output from always-enabled failure diagnostics.
The record remains proposed pending the complete RFC decision; main is unchanged.

### 2026-12-02, owner packaging request

Requested consolidating packaging/manifests and public/private dependencies into
the code organization RFC. Confirmed one library per package, multiple packages
per Git repo, independently versioned package selections and shared repository
snapshot fetching. Added O13–O18 and concrete crate-edge/repository boundaries.
The full record remains proposed; no implementation or semantic acceptance is
claimed merely by combining the records.

### 2026-12-02, owner audit follow-up

Requested removal of low-value Rust divergences and individual review of major
policy differences. Started the local revision and decision queue in
code-organization-audit.md. Keep one amended local commit and defer the PR update
until the decisions finish. Historical entries above describe the published
proposal; the in-progress local RFC is draft.

### 2026-12-02, owner decision P01

The owner chose option B: incompatible versions of one canonical package may
coexist, with compatible-version unification preferred and nominal types distinct
per selected instance. Updated the local RFC, rules and paper boundaries; the
same local commit is amended. The full RFC remains draft and unpushed. Feature
composition, release grammar and source-selection refinements remain pending.

### 2026-12-02, owner decision P02

The owner agreed to Cargo-compatible version requirements and prerelease
matching, including zero-major and partial requirements. Recorded in the audit
queue and local draft; no implementation or PR update. Conflicting exact pins
within a compatible release line remain the separate P02b decision.

### 2026-12-02, owner decision P02b

The owner agreed to one selected release per compatible line, with conflicting
exact pins rejected instead of duplicated. Recorded the numeric line keys and
resolution boundaries in the local draft. Feature composition remains P03 and
exact-source reconciliation remains P17. The full RFC is draft and unpushed.

### 2026-12-02, owner decision P03

The owner agreed to additive features and separate exact cfg selections. Recorded
leaf syntax, union/candidate/checking/cache boundaries and pending defaults,
forwarding and context decisions. The local commit is amended without publication.

### 2026-12-02, owner decision P03a

The owner agreed to Cargo-style defaults, local feature groups, per-edge opt-out
and root feature flags. Recorded closure/validation, default request provenance
and the distinction between root opt-out and dependency defaults. P03b context
boundaries and P05 dependency forwarding remain pending. No PR update.

### 2026-12-02, owner decision P03b

The owner agreed to modern Cargo host/target/dev feature boundaries and a separate
production feature graph for the default test command's normal checking/proving.
Integration dependencies keep test=false while sharing test-expanded features;
that does not replace production validation. Recorded artifact/cache boundaries
without introducing build hooks or conditional table syntax. The draft remains
local and the published PR is unchanged.

### 2026-12-02, owner decision P04a

The owner agreed to platform-specific normal/dev tables with target-only cfg
predicates and exact target selectors. Recorded selection rules and paper examples;
source-level arbitrary cfg is unchanged. Resolver/lock participation of inactive
requirements and repeated catalogue-key composition remain pending. The owner
also requested investigating Cargo implementation reuse; the audit issue records
candidate libraries, the resolver adapter boundary and unresolved differences.

### 2026-12-03, owner decision P04b

The owner agreed to across-platform version resolution. Recorded that inactive
platform requirements constrain release and candidate-feature selection and lock
coverage, but add no build features, exact cfg requests or source/proof checks.
Broader workspace/all-feature lock scope remains pending. The local commit is
amended and the published PR remains unchanged.

### 2026-12-03, owner decision P05

The owner agreed to Cargo-style optional dependencies, implicit features and
strong/weak forwarding. Recorded the activation and validation boundaries while
preserving crate/platform/context selection. P11 retains disabled-optional lock
coverage. The RFC remains draft locally and the published PR is unchanged.

### 2026-12-03, owner decision P06a

The owner chose shared package dependencies plus additive crate-specific source
entries, without replacement or subtraction. Updated rules, RFC and earlier paper
fixtures to reflect that empty crate tables preserve shared external edges.
Own-library defaults and repeated-key composition remain separate decisions. The
local commit is amended without publishing the RFC revision.

### 2026-12-03, owner decision P06b

The owner agreed to automatic private own-library dependencies, independently of
extra dependency tables. Clarified direct alias access versus transitive build
requirements and preserved library item privacy. Added normal-library configuration
and no-self/no-library boundary examples. The RFC remains local and draft; repeated
key composition remains pending and the published PR is unchanged.

### 2026-12-03, owner decision P06c1

The owner chose to reject shared/local duplicate dependency keys and refactor the
entry into the crates that need it. Recorded the manifest error, diagnostics and
per-crate repair while preserving resolved-instance feature unions. Platform-table,
own-library and normal/dev collisions remain pending. The local revision remains
draft and unpushed.

### 2026-12-03, owner decision P06c2

The owner accepted platform-key alternative B. Only one declaration may match
per selected crate/target/kind, even for identical or disabled optional entries.
Checks use selected target facts, while version resolution still retains
platform-inactive requirements. Added paper examples; own-library alias and
normal/dev composition remain separate questions. Continue local amendment
without updating the published PR or treating the complete RFC as accepted.

### 2026-12-03, owner decision P06c3

After the Rust comparison, the owner agreed to automatic own-library access,
no explicit own-library configuration, and early rejection of conflicting external
aliases. Executable pub signatures need no public-dependency authorization; library
APIs retain it. This revises the private-exposure part of P06b. Removed local-crate
syntax and replaced its earlier local-only private-edge rejection with acceptance.
Paper boundaries retain item privacy and normal-library checking. P07 normal/dev
composition and P15 library exposure policies remain open. Review also identified
the automatic own-library path in an explicitly published C interface as a P15
question; the ordinary executable exemption does not settle that authorization.

### 2026-12-03, owner decision P07

The owner agreed to compatible normal/development entries sharing one alias.
Requests combine within the test graph under existing feature/default/cfg rules;
source/instance conflicts remain errors. Optional normal entries remain independently
activated, and normal library public authorization is preserved. Added paper cases
and retained separate production validation. P08 root discovery and remaining
source/lock/exposure questions stay open; amend locally without updating the PR.

### 2026-12-03, owner decision P08 and expedited audit

The owner accepted ancestor package discovery and workspace-owned lock/cache/root
configuration, and asked to batch minor Rust divergences. Updated root rules and
paper scenarios. The audit now records 16 decisions through P08 and groups its
remaining 17 rows into routine alignments, existing agreements, three material
policy discussions and implementation follow-ups. No remaining substantive policy
is silently accepted; the same local commit remains unpushed.

### 2026-12-03, routine Rust/Cargo alignment batch

Following the owner's expedited-review approval, recorded workspace conveniences,
module path/glob forms and conventional manifest behavior as one batch in the
audit issue and RFC. The remaining owner review is three material policy groups;
prior cfg/test/compilation agreements remain. Unknown-key/root-metadata fixtures
from this draft now expect warnings rather than rejection; known unsupported
hooks remain errors. This is a local design revision, not implementation or full
RFC acceptance; the published PR is unchanged.

### 2026-12-03, owner acceptance of resolution/distribution group

The owner accepted all four recommendations. Recorded whole-workspace lock
resolution with selected compilation, authority/path identities, Git selector and
version-assertion forms, snapshot distinctions, and root candidate patches. Updated
RFC-only fixture expectations explicitly; no implementation or whole-RFC acceptance.
Two material review groups remain. Keep the same local amended commit unpublished.

### 2026-12-03, owner acceptance of coherence/API group

The owner agreed to P12/P15 together. Updated impl ownership, effective API exposure
and own-library C authorization, including runtime/proof/inference and private-edge
boundaries. Resolved the RFC's own-library C open example to acceptance. The final
build/native/target group remains; no implementation or whole-RFC acceptance.

### 2026-12-03, completed Rust policy audit

The owner approved the last build/native/target bundle. All audit rows are now
handled; task/protocol/platform prerequisites remain in package-formats. Consolidate
and publish the single revision after final independent review. Keep this issue
open for a separate whole-RFC decision; no implementation or acceptance is implied.

### 2026-12-03, integration with current main

Preserved main's accepted generic-overlap rules and proposed RFC 0008 explicit
opening policy when reconciling concurrent spec changes. RFC 0006 no longer
proposes a competing module-only opening boundary; its lemma example uses unfold!.

### 2026-12-03, second Rust/Cargo audit decisions

The owner approved the eight recommendations. Matching platform requests compose.
Workspace inheritance follows Cargo for supported fields and admits identical exact
cfg restatements. Structural cfg, cfg! and cfg_attr use declared inputs. Invalid
test registration remains an error. Test filters use module paths, with unique
internal identities and optional strict matching. The CLI and target failure
scheduling follow Cargo.

### 2026-12-03, owner acceptance

The owner accepted the complete revised RFC and directed implementation on PR #72.
PR #57 remains open for the owner to merge later. Protocol follow-ups remain open.

### 2026-12-03, qualified receiver mode

The owner confirmed explicit borrowing in both trait-qualified call forms.
The RFC and its method-collision fixture now use the ordinary call-site mode.
