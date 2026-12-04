# Code organization: Rust audit decisions

- **Kind:** decision
- **Status:** closed
- **Closed by:** owner approvals through final P19/P24 bundle, 2026-12-03
- **Blocks:** none; audit policy decisions complete, whole-RFC acceptance remains separate
- **Rules:** `mod.coherence.orphan`, `mod.vis.signature`, `mod.dependency.representation`, `pkg.workspace.root`, `pkg.root`, `pkg.dev-dependencies.alias`, `pkg.crate.own-library.alias`, `pkg.target-dependencies.unique`, `pkg.crate.dependency-keys`, `pkg.crate.own-library`, `pkg.optional-dependencies`, `cfg.feature-forwarding`, `pkg.target-predicate`, `pkg.target-dependencies`, `pkg.resolve`, `pkg.resolve.platforms`, `pkg.version`, `cfg.inputs`, `pkg.workspace`, `pkg.lock`, `pkg.crate.dependencies`, `mod.coherence`, `mod.dependency.exposure`, `pkg.discovery`, `pkg.override`, `pkg.check`, `pkg.build-task`, `pkg.native.providers`, `cfg.target-contexts`

## Question

Which substantive differences from Rust and Cargo should RFC 0006 retain?
The owner authorized removing low-value divergence, then requested individual
decisions with examples, alternatives, costs and a recommendation. Agreement
with the audit's broad direction is not acceptance of each remaining policy.

## Working record

The local branch is `codex/code-organization-decisions`, based on PR #57 at
`30c59bdef6855f45f8d3cb87c4676447e122fead`. Keep one local revision commit above
that base and amend it after each owner decision. Do not push or update the PR
until the decision review finishes. That review is now complete; consolidate,
obtain final adversarial review, then publish the accumulated revision to PR #57.
The full RFC returns to proposed, not accepted. Other stacked PRs are untouched.

## Authorized alignment

The initial revision applies these low-value fixes from the audit:

| Audit | Alignment |
|---|---|
| M4–M5 | Nested use trees, self imports, anonymous trait imports, block-local imports, relative restricted visibility |
| M6 | Public fields may occur in less-visible structs; exposure uses effective container visibility |
| M8–M9 | Traits themselves must be in scope; same-named methods in distinct traits are legal; ambiguity belongs at the call |
| P3–P4 | Cargo target tables, name/path fields, package-derived defaults, distinct target kinds sharing a name |
| P5–P6 | Hyphenated distribution names, normalized source aliases, package/workspace metadata tables |
| P9 | autolib/autobins/autotests switches |
| D4 | An explicit CLI edge table does not invalidate an independent shorthand library public edge |
| C2–C3 | Applicable Rust built-ins, literal Boolean predicates, raw strings and trailing commas; no feature-union policy implied |
| T4–T6 | Rust ignore spelling and --test target selector; --jobs for builds, separate --test-jobs for processes |

These are proposed rule revisions and paper fixtures, not implementation.
Older decided examples from outside RFC 0006 remain unchanged. The new fixtures
and migrated RFC 0006 fixtures are authorized by the owner's audit request.

## Decision queue

The owner requested a faster review at P08: batch routine Rust/Cargo alignments,
preserve prior agreements, and reserve individual discussion for material policy
tradeoffs. The original IDs remain for traceability; they no longer prescribe one
approval turn per row or per implementation boundary. Queued rows retain draft
behavior until their batch is prepared; a queue classification is not acceptance
of unwritten semantics. The grouped plan below maps every remaining row.

| Order | Policy question | Current draft / alternatives | State |
|---|---|---|---|
| P01 (R1) | May one graph contain incompatible versions of one package identity? | Cargo-style incompatible-version coexistence; prefer compatible unification; nominal identities remain distinct | **Decided: B** |
| P02 (R2) | Which version requirements and releases are supported? | Cargo-compatible requirements, zero-major versions and prerelease matching | **Decided: B** |
| P02b (R1 boundary) | Must a compatible release line share one version even when exact pins conflict? | One release per compatibility line; conflicting exact pins fail, as in Cargo | **Decided: A** |
| P03 (C6) | How do dependency feature/configuration requests compose? | Additive feature requests plus separate exact cfg; no per-caller copies | **Decided: B** |
| P03a | How do defaults and local feature groups activate? | Cargo defaults, local groups and per-edge opt-out; root flags do not disable dependency defaults | **Decided: B** |
| P03b | Which build contexts share feature requests? | Modern Cargo host/target/dev boundaries plus independent production validation during default test | **Decided: C** |
| P04a (D6) | Are dependencies target-conditional? | Cargo-style platform tables for normal/dev dependencies; predicates restricted to known target facts | **Decided: B** |
| P04b (D6 boundary) | Do inactive platform requirements constrain resolution? | Across-platform version resolution and lock closure; build features, exact cfg and proofs remain selected-platform | **Decided: B** |
| P05 (D7) | Can features activate optional dependencies? | Cargo optional=true, implicit features and dep:alias / alias/feature / alias?/feature forwarding | **Decided: B** |
| P06a (D1–D3) | Which external dependencies does each crate inherit? | Shared package requirements plus additive crate-local source entries; no replacement/subtraction | **Decided: additive union** |
| P06b (D1–D3 boundary) | How does the own-library edge interact with explicit tables? | Automatic own-library dependency for binaries/integration tests; no table-based suppression or opt-out; exposure revised by P06c3 | **Decided: B** |
| P06c1 | How do shared and crate-local entries with the same key combine? | Reject repetition; move the shared entry into each crate needing its own declaration | **Decided: A** |
| P06c2 (D6 boundary) | How do repeated platform dependency keys combine? | Compose active matching declarations per crate/target/kind; all-platform resolution retained | **Revised after second audit** |
| P06c3 | What if an explicit alias collides with the automatic own-library edge? | Automatic unconfigured edge; reject matching external aliases; executable pub signatures exempt from dependency exposure checks | **Decided: Rust-aligned revision** |
| P07 (D5) | May dev dependencies share an ordinary alias? | Compatible normal/dev entries supply one alias; test-only requests combine without replacing either entry | **Decided: B** |
| P08 (R3–R4) | How are the package and workspace roots found? | Nearest ancestor manifest; explicit manifest path; owning workspace lock/cache/override context | **Decided: B** |
| P09 (R5) | How are workspace members selected? | Cargo member globs, literal exclusions, automatic path members and explicit workspace locators | **Recorded: Rust batch** |
| P10 (R6) | Which workspace conveniences belong initially? | Cargo default-members and explicit package/dependency inheritance | **Recorded: Rust batch** |
| P11 (R7) | What does a lockfile cover? | Selected graph; workspace-wide resolution; a documented hybrid | **Decided: group 1 bundle** |
| P12 (M10) | How broad are orphan/coherence rules? | Trait or receiver owned locally; Rust covered local trait-argument rules | **Decided: group 2 bundle** |
| P13 (M2) | Are module path overrides allowed? | Package-contained #[path] with Rust placement and ordinary privacy/cache rules | **Recorded: Rust batch** |
| P14 (M3) | Are glob imports/re-exports worth supporting? | Rust globs with indexed lookup, visibility filtering and use-site ambiguity | **Recorded: Rust batch** |
| P15 (D8–D10, M7) | Which API dependencies must be public and how strictly is exposure enforced? | Library APIs after P06c3; all pub versus effective exports; proof-aware closure/severity; automatic own-library authorization in published C interfaces | **Decided: group 2 bundle** |
| P16 (G1–G4) | What establishes package identity and acquisition authority? | Provider/domain identities, exact subdirectory and authorized discovery; Cargo source-based identity; staged domain support; package/source consistency for one platform-qualified alias | **Decided: group 1 bundle** |
| P17 (G5–G8) | How do Git releases, revisions and version assertions interact? | Version-tag convention and exactly one full selector; Cargo selector plus version assertion; default-branch/short-revision conveniences | **Decided: group 1 bundle** |
| P18 (G9) | What does a root source override mean? | Forced identity-preserving replacement; Cargo patch candidates and resolver selection | **Decided: group 1 bundle** |
| P19 (R8, gaps) | How are generated code and native dependencies built? | No execution hooks; explicit declared build tasks; Cargo build scripts and native links constraints | **Decided: group 3 bundle** |
| P20 (C1, C4–C5, C7) | Which cfg placement and validation restrictions remain? | Structural placement, cfg! and cfg_attr; central names and hard errors | **Revised after second audit** |
| P21 (P2, P7–P8, gaps) | What manifest, publication and source-boundary restrictions are justified? | Optional schema version, unused-key warnings, publish opt-out and metadata; package-contained sources preserved; new target fields deferred | **Recorded: conventional fields; boundaries preserved** |
| P22 (T1–T3, T7–T9) | Which testing differences and omissions should remain? | Isolated processes, consuming reports and production checks; Cargo-style CLI and target scheduling, optional strict filter | **Revised after second audit** |
| P23 (M1, M11, R9–R10) | Reaffirm or revise the substantial Proverb compilation/proof choices? | Module/item reuse, logical opacity, checked dependencies and proof-aware compatibility; cheaper/weaker boundaries | **Preserved** |
| P24 (M12, T10, gaps) | Which prelude, built-in and target/toolchain differences need decisions now? | Fixed std/prelude and bang forms; no_std alternatives, output kinds, examples/benches, editions/toolchains, simultaneous multi-target feature unions | **Decided: group 3 bundle** |
| P25 (G10, gaps) | Which distribution protocols must be settled before implementation? | Discovery/lock/digest encodings, submodules, vendoring and offline mirrors; explicit deferred implementation prerequisites | **Assigned to package-formats follow-up** |

## Expedited remaining review

After P08 there are 16 recorded decisions covering policy families P01–P08.
The old table still has 17 rows, P09–P25. They are not 17 promised approval rounds:
several are compatibility details, existing agreements or implementation follow-ups.
The working target is one routine-alignment batch and three substantive discussions.

| Track | Original rows | Handling |
|---|---|---|
| Rust/Cargo alignment batch | P09, P10, P13, P14, P21; conventional syntax portions of P17/P24 | Group workspace globs/exclusions and membership conveniences, default-members/inheritance, module path attributes, glob imports, and conventional manifest/Git forms. Use Rust/Cargo as the default under the owner's low-divergence direction. Prepare the concrete compatible changes together; no separate confirmation for each small rule. Preserve package/source boundaries and already settled cfg/proof choices; surface any material conflict in the groups below. |
| Preserve agreed Proverb behavior | P20, P22, P23 | Keep declaration-level cfg, declared inputs/selected-program proofs, Termination/Result/assert test APIs, process isolation, production validation, and module/item compilation. Do not ask for those choices again without new evidence of a conflict. Triage unrequested additions such as doctests or new harness modes as explicit follow-ups rather than blockers for this RFC. |
| Material group 1: resolution and distribution | P11, P16, P17, P18 | Review lock coverage, source/package identity, Git version selection and overrides as one coherent design. These change reproducibility, nominal identity and what source may satisfy a dependency. Routine field syntax can be aligned without settling those policies. |
| Material group 2: coherence and API boundaries | P12, P15 | Review orphan/coherence rules and which exported runtime/proof/C identities require public dependencies. Include the open own-library C authorization case; do not bury proof or API changes in a syntax batch. |
| Material group 3: builds, native code and targets | P19, P24 | Review generated/native builds, execution hooks, host/target inputs and meaningful output/prelude choices together. Keep already agreed built-ins and defer unrelated feature expansion. |
| Implementation prerequisites | P25 | Retain the explicit discovery/lock/digest and offline/distribution follow-ups in package-formats. No guessed wire protocol or unchecked trust is accepted; exact formats need not consume one owner turn per field in this language-design audit. |

The grouping changes review logistics, not authority. Material choices remain
unresolved until the owner decides; broad Rust alignment does not override existing
Proverb proof, ownership, distribution or compilation agreements. The single amended revision is published only after the completed policy review
and final adversarial review.
Do the detailed research, boundary examples and adversarial review locally rather
than expanding every compatibility interaction into another owner question.

## Routine alignment batch recorded

The owner's “sounds good” authorized the expedited batch. Recorded P09/P10/P13/P14
and conventional P21 manifest behavior without separate compatibility questions:
workspace globs/exclusions/path members/locators, default member selection, explicit
package/dependency inheritance, path attributes, glob imports/re-exports, optional
schema version, unused-key warnings, descriptive metadata and publish opt-out.
Known unsupported behavior still fails; source containment and existing cfg/proof
rules remain. Current Cargo permits member default-features overrides; explicit
feature requests still union. Inherited exact cfg is fixed, not a new merge rule.

Five of the original 17 remaining rows are handled in that batch. The other 12 comprise eight material rows in three groups
(P11/P16/P17/P18; P12/P15; P19/P24), three preserved-agreement rows and one
implementation-follow-up row: **initially three owner discussions**, not twelve rounds.
P17's Git selector/version semantics and P24's new output/toolchain support are
material even when their field names look conventional, so stay in those groups.

## Material group 1: resolution and distribution (accepted bundle)

Question: should reproducibility follow Cargo's broad workspace resolution and
patch selection, while retaining Proverb's registry-free package identities and
Git release discovery? The owner accepted all four recommendations. The table preserves their rationale;
the updated RFC/rules/fixtures record them, while the full RFC remains draft.

| Topic | Recommendation | Alternative and cost |
|---|---|---|
| P11 lock coverage | One workspace lock resolves every member's declared crate/development/optional/platform requirements and feature availability; compilation and proof checking still use the selected build projection. Exact cfg is checked for selected build instances, not by enabling contradictory cfg values together. | Lock only selected crates: less initial metadata work, but switching members/features/targets can change resolution or invalidate --locked. Broad resolution can expose conflicts from unused members and requires more metadata, not their bodies. |
| P16 identity | Keep authority/package-path identity, exact repository subdirectory and authorized acquisition; local aliases stay independent. Workspace membership and repository fetching confer no dependency access. A platform alias keeps one canonical package/source requirement family, rather than changing meaning by target. | Cargo source-based identity is simpler to reuse wholesale, but moving a provider/repository can create a new package/type identity; locating a package by name may require repository search. Independent-domain discovery remains a protocol follow-up before it is usable. |
| P17 Git selection | Accept branch/tag/rev with an optional version assertion; at most one of those selectors. With version alone, retain Proverb's Git release-tag selection; with no selector/version, use the authorized repository's default branch. Accept unambiguous revision abbreviations, locking full commits. Explicitly distinct snapshots remain distinct instances even when their manifests spell the same version; never equate them because the labels match. | Current exactly-one-selector rule is stricter without improving a locked build. Cargo's version on a Git dependency is only an assertion, never tag-based release discovery; adopting that wholesale loses registry-free SemVer selection. Existing compatible-line release unification remains; exact-snapshot reconciliation must preserve identity and cfg rules. |
| P18 root patches | Follow Cargo candidate semantics and familiar patch tables: a root supplies replacement candidates to a named source; normal version constraints and lock/update rules still select them. Preserve canonical identity and record replacement provenance; diagnose unused patches. An exact requested revision is not silently changed. | Current overrides forcibly replace the identity throughout the graph. That is predictable for a fork, but differs from Cargo, can unexpectedly retarget unrelated release instances and complicates version coexistence. A forced-source policy would be a distinct explicit operation, not hidden in patch. |

Example: a workspace has codec and server. Building codec does not compile server,
but the shared lock already resolves server's declared inputs, so switching to
server with --locked need not change package selection. Metadata/availability and
compatible-version conflicts across members are the deliberate cost.

A dependency with package="acme.dev/codec", version="1.4" discovers that package's
release tags without a registry. Add rev="abc1234" and version becomes an assertion
on that selected snapshot, not permission to choose another release. A hosting
URL move authorized by acme.dev does not rename its API. Two explicit snapshots
with equal version text do not make their nominal types interchangeable.

A patch candidate declaring version 1.5 cannot satisfy a consumer pinned to =1.4.0.
It is not a forced replacement and may remain unused; a compatible candidate plus
an explicit update can select the patched source. The root remains the only place
that can authorize that substitution for the consuming graph.

Recommended bundle: adopt broad lock coverage and Cargo patch behavior; preserve
authority-based registry-free distribution and version-tag discovery; relax Git
selector syntax as above. Source/lock/digest wire encodings stay P25. No new registry,
unchecked artifacts or dependency scripts follow from this bundle.

## Group 1 decision

The owner replied “I accept your recommendations for all.” Record P11/P16/P17/P18
as the accepted bundle, including their stated costs and boundaries. Whole-workspace
metadata resolution does not compile unselected source. One key keeps its canonical
package/source family across platform alternatives. Equal version strings do not
equate distinct snapshots. Candidate patches preserve canonical identity and cannot
force an incompatible version or retarget explicit snapshots/path inputs. Retired
overrides syntax receives migration guidance. Root patch tables use the original
Git source URL; exact canonicalization and wire protocols stay P25.

At that point, two owner discussions remained. Both are recorded below as
completed. P20/P22/P23 preserve existing agreements; P25 remains explicit
implementation work.

## Material group 2: coherence and API boundaries (accepted bundle)

Question: adopt Rust's covered-local-type orphan rule and effective public API
reachability, while retaining Proverb's strict proof-aware dependency contracts?
The owner agreed to both recommendations, resolving P12/P15 and the own-library C
open case. The rationale below is retained; the updated rules/fixtures record the
accepted direction without accepting the entire RFC.

**P12 — implementation ownership.** The draft permits an impl only in the trait's
crate or the receiver type's crate. Rust also permits a local type in a trait
argument, subject to its ordered coverage check. For example, a crate defining
Local may write `impl foreign::Convert<Local> for foreign::Packet { ... }` even
though Convert and Packet are foreign. Without this it needs a wrapper or upstream
cooperation for an integration tied to its own type.

Recommend the Rust orphan test on supported Proverb type forms: local trait, or
first local type among receiver and trait arguments with no uncovered generic
parameter preceding it. Aliases/re-exports do not confer ownership; containing
Local inside an ordinary foreign container does not make that container local.
Do not add Rust's privileged fundamental-library-wrapper exceptions by spelling
(Box and Proverb reference wrappers remain ordinary library types); any future
fundamental mechanism needs its own explicit design. Inherent methods still need
a locally defined receiver. Preserve overlap rejection, lawful-implementation
proofs and existing blanket/specialization restrictions. The cost is a slightly
richer declaration-level ownership check, not body inspection or whole-crate
compilation. Alternatives are the simpler but unnecessarily restrictive current
rule, or unrestricted foreign impls with composition conflicts; recommend neither.

**P15 — public dependencies.** Check the library's effective client-visible API,
including re-exports and types/trait impls exposed through signatures or inference,
not every syntactically pub item behind an unreachable private module. For example,
`mod internal { pub fn decode(x: wire::Packet) {} }` alone is not a public API;
`pub use internal::decode;` makes wire part of the surface. Unused but externally
reachable exports still count; call-site or runtime reachability is irrelevant.

Recommend keeping violations as hard errors. Public surface includes runtime
signatures, models, needs/gives, associated types/laws and client-visible impls.
Runtime/proof helper bodies and purely private representation remain private;
layout and proof-replay metadata still retain their real dependencies. Public-path
authorization must refer to the exact resolved instance. This differs deliberately
from Rust's diagnostic/lint approach because Proverb's public proof contract is a
guarantee. Re-export/signature indexes already needed for compilation compute this
closure; a hidden body edit does not invalidate it. Keeping all-pub checks is
simpler but penalizes internal organization; warnings permit accidental contract
leaks. Neither is the recommended tradeoff.

For explicitly published C APIs, recommend fixed authorization for a binary's
automatic own-library edge: a public C-eligible own-library type can appear in the
binary's C signature without bringing back local-crate configuration. Only the
library's public dependency paths extend that authorization; private transitive
dependencies are not published automatically. C eligibility, source visibility,
permissions and complete-layout exposure checks still apply. Ordinary executable
pub declarations keep their existing exposure-check exemption.

Recommended bundle: Rust-style covered orphan rule for supported types; effective
API reachability with hard proof-aware checks; fixed own-library C authorization.
The relevant Rust precedent is the Reference's trait-implementation coherence
section; the library-wrapper exception is explicitly not copied implicitly.

## Group 2 decision

The owner replied “Agree with both.” Adopt the covered-local-type orphan check and
effective public API surface, with hard proof-aware dependency checks and fixed
own-library C authorization as proposed. The C open case becomes an acceptance;
private transitive edges and source/ABI/permission checks remain intact. Do not
add fundamental-wrapper privileges, general blanket impls or specialization.
Caller inference can expose a pub type without exposing its module path; genuinely
private declarations remain protected. P19/P24 was the final remaining discussion
and is now completed below; preserved agreements and P25 follow-ups did not
require new approval rounds.

## Material group 3: builds, native code and targets (accepted bundle)

Question: which build-time execution and target boundaries should accompany the
package system? The owner approved P19/P24 after confirming the principal task
benefit is reliable fine-grained caching. The agreed semantic direction below
remains separate from P25 formats and an implementable build-task protocol.

**Build-time execution.** Recommend supporting explicitly declared host build tasks
for generated source and native compilation, rather than arbitrary automatically
discovered dependency scripts. A selected build may schedule a declared task
without interactive per-run approval; fetching/resolving metadata never executes
it. Its tools, file/environment inputs and outputs must be declared and enforced,
with no ambient network access. Package acquisition stays in the resolver. Cache
keys include the task/toolchain, declared inputs, relevant cfg/features and target;
outputs are confined to its generated-output area. Generated Proverb source goes
through normal selected-program checking; task execution does not establish proof
or ABI trust. A task cannot inject undeclared cfg keys or rewrite package manifests
or the resolution graph. Host dependencies use the already agreed separate host
feature context, even in a native build.

Example: a schema generator declares schema inputs and produces a module under a
reserved generated-output location; editing unrelated source need not rerun it.
A C compilation task declares source/header/toolchain inputs and produces a native
artifact. Unlike ordinary module path overrides, a generated module needs explicit
compiler task provenance; task outputs must not be smuggled through package-boundary
exceptions. Exact manifest/API, output-reference and enforcement protocols require
a focused follow-up before build-task support is advertised. Unsupported required
tasks fail clearly, never run unsandboxed or silently skip generation.

Alternatives: keep all generation/native builds outside the package tool (simple,
but awkward to reproduce and distribute), or adopt Cargo's unrestricted build-script
model (familiar and flexible, but incomplete dependency declarations impede reliable
incremental reuse). Recommend declared tasks despite the extra manifest work.

**Native dependencies.** Recommend explicit Cargo-like link identities and selected
native-provider constraints, separately from source package identity. Enforce one
provider for a declared native link identity in each linked artifact, not across
unrelated executables in a workspace. Two apps may use different SSL providers in
separate artifacts; one executable cannot unknowingly combine two providers of the
same identity. This intentionally differs from Cargo's broader resolver constraint
and requires validation in the selected link graph. Constraint enforcement is not
an ABI proof: headers, C eligibility and the existing trusted foreign inventory
still apply. Native SDK/compiler/linker inputs and versions belong to explicit build
configuration/cache provenance, not an implication of Proverb.lock. No automatic
system-package installation. Exact declarations/toolchain pin formats stay P25.

**Multiple targets in one command.** Recommend treating this as independent target
build contexts sharing acquisition, lock resolution and eligible cache entries.
Linux-only features must not become enabled in the Windows artifact merely because
both were requested together. Host tools retain their own context. This keeps a
batched command semantically equivalent to separate invocations. The alternative
is cross-target feature union, which may reuse a coarser feature computation but
changes the selected program when the invocation is batched. Target-specific exact
cfg remains independently checked; common source selections still come from the
workspace lock.

**Keep the first implementation scope bounded.** Retain agreed lib/bin/test roots,
prelude, capability rules and reserved bang forms. Use Cargo's naming/layout
conventions when examples, bench targets and additional artifact kinds are added;
do not invent competing conventions now. This RFC does not promise a benchmark
harness, doctests, proc macros, a core/std split or no_std mode, Rust editions, or
new backend support. Each unsupported behavioral field is diagnosed. Standard
library availability is not evidence of an ambient allocator or a forced OS
runtime; the concrete freestanding story needs its own demonstrated backend/library
slice. Output formats, target/toolchain capability schemas and compatibility
versioning remain explicit implementation/design prerequisites rather than more
field-by-field owner questions in this audit.

Recommended final bundle: declared and enforceable host tasks; native constraints
per linked artifact; independent multi-target contexts; preserve current language
agreements and defer unrequested target/runtime expansion explicitly. After the
owner decides, consolidate the audit and perform the final RFC review before the
previously requested PR update. That update does not mark the entire RFC accepted
unless the owner separately asks to record that status.

## Final audit decision

The owner's “If so, yes” approves the final bundle after confirming the cache
rationale. Cargo already has incremental compilation; enforced task input/output
boundaries are intended to make finer reuse reliable. Native provider scope and
independent target contexts also preserve independence of unrelated outputs.
Record P19/P24 as decided, P20/P22/P23 as preserved agreements and P25 as explicit
implementation prerequisites. All 33 rows are handled. Historical intermediate
counts below and in the log describe progress at the time, not a remaining queue.
Publish the accumulated RFC revision after final review; do not mark the entire
RFC accepted or implement deferred task/platform protocols.

## First decision brief: package versions

One application can need `web -> bytes ^1` and `archive -> bytes ^2`. The prior
one-instance proposal rejected that graph even if both dependencies were private.
Cargo permits both releases. Their nominal types differ, so crossing the API
boundary requires agreement or an explicit conversion.

Options: retain one instance (simpler graph and fewer builds, but coordinated
upgrades); allow coexistence with compatible-version unification preferred
(ecosystem flexibility, but duplicate builds and distinct types); or encode major
versions in canonical identities (explicit separation, with naming/distribution
and migration costs). Recommendation: coexistence, subject to ordinary coherence
and separately explicit native/global-singleton constraints. This does not yet
choose feature unification, source overrides or lock coverage.

## P01 decision

The owner chose B. Allow incompatible versions of a canonical package to coexist,
prefer compatible-version unification, and preserve distinct nominal identities
for different resolved instances. Each lock edge identifies one instance. This
choice applies to public and private edges alike; exposure of one version cannot
authorize another. Exact cfg remains scoped per selected instance under P03,
separate from additive features, without extra copies to resolve cfg conflicts. Same-version
exact-source reconciliation now follows the accepted P17 snapshot rules; native provider scope is now settled by P19 below.

## P02 decision

The owner agreed to Cargo's version requirement syntax and prerelease matching:
zero-major caret/bare versions, partial versions, exact and ordered comparisons,
tilde, wildcards and comma conjunctions. Package versions admit prerelease/build
metadata. Prerelease eligibility requires explicit matching-release opt-in;
build metadata does not constrain version matching. Locking, source authority
and checking remain independent. This replaces the old stable-major-only subset.

## P02b decision

The owner chose mandatory unification within a compatibility line. Version
requirements for one canonical package/release source may select only one
release in each numeric line: major when nonzero, minor for 0.minor releases,
and patch for 0.0.patch releases. Prerelease/build suffixes do not split a line.
Conflicting exact pins such as =1.4.0 and =1.5.0 fail even for private edges.
The resolver must consider alternative eligible releases before diagnosing a
conflict; a broad requirement can select a different line. Distinct incompatible
lines can still coexist under P01. P17 retains exact-source reconciliation.

## P03 decision

The owner chose additive features alongside exact cfg selections. Active requests
for one resolved instance in one build context union; empty/omitted requests do
not veto other requests. Declared feature names map to cfg(feature = "name").
Exact cfg still must agree. Feature availability constrains candidate selection;
effective unions participate in lock/cache inputs. More features neither bypass
checking nor prove compatibility across configurations.

Defaults/local expansion were separated from the P03 core and are now decided
in P03a. P03b settles contexts; P04 covers target dependency edges and P05
optional dependencies/forwarding. Conflicting
callers in the same context do not introduce separate configured copies.

## P03a decision

The owner chose Cargo-style default groups, local feature groups and per-edge
opt-out. A feature enables its own name plus the transitive closure of its local
members. Unknown members and direct self-reference are errors; indirect cycles
terminate at a finite set. The optional default feature is automatically requested
by each active inter-package edge unless that edge sets default-features=false.
Root --no-default-features removes only its automatic default request; --features
adds explicit root requests. Neither is a graph-wide veto or implicit forwarding.
Same-package library edges add no independent automatic request. Effective-set
inspection identifies requesters and group paths. P03b subsequently settles
contexts; P05 below settles forwarding.

## P03b decision

The owner chose C: modern Cargo feature boundaries plus the previously requested
production check during bare proverb test. Unions are per resolved instance,
validation graph and compilation role, for one selected target platform.
P24 now specifies independent simultaneous target contexts. Host-tool transitive
requests are separate even on native builds; inactive platform edges add no
requests. Development requests participate only for selected test roots, but
within the test graph they join ordinary target requests, including libraries
built with test=false for integration tests. Dev aliases and cfg(test) still do
not propagate to those libraries. Transitive dependencies' dev edges stay inactive.

The production check has its own graph, excludes dev edges and recomputes features
from production requests with the same root flags. Checking only test=false with
test-expanded features is insufficient. Any production check/proof failure fails
the default command. Extra cold checking may be needed; an extra production
executable is not required. Actual unchanged production dependencies permit cache
reuse after test-only edits. No new host hooks, conditional manifest syntax or
per-caller package copies are introduced. P04/P11 retain conditional-edge/lock
coverage details and P19 retains build/native mechanisms.

## P04a decision

The owner agreed to B: Cargo-style platform tables for ordinary and development
requirements, with cfg predicates restricted to known target facts and Boolean
composition. Exact target identifiers are also supported. Feature/test/custom
cfg inputs are errors in these tables; source-level cfg remains unchanged.
Platform selection combines with crate/test selection and contributes no build
edge, alias or feature request when false. P06a subsequently replaces external
edge inheritance with additive scope. Repeated-key composition remains P06c; P04b below settles off-platform resolution and its lock closure, while P11
retains broader workspace/all-feature lock scope.

## P04b decision

The owner agreed to B: selected root crates and dependency kinds resolve their
transitive requirements across platforms, without filtering platform predicates
or exact-target selectors. This may choose an older shared release or reject
conflicting same-line pins on Linux because of a Windows-only requirement.
Candidate feature declarations must satisfy retained requests, but inactive edges
supply no enabled build features, exact cfg requests, aliases or source/proof
checking. Their ordinary transitive library requirements participate; unrelated
sibling crates, their crate-local requirements and dependency-owned dev edges do not.

The lock covers this resolution closure, so --locked must notice changed inactive
requirements. Offline resolution needs sufficient local inputs rather than ignoring
off-platform requirements. Metadata acquisition may be necessary; eagerly fetching
all inactive bodies is not mandated. The selected-platform-only alternative would
reduce immediate resolution work but discover conflicts and change selections
when switching platforms. Independent per-platform selections add identity/lock
complexity. The chosen behavior also fits the observed Cargo resolver boundary.
P11 still reviews broader workspace/all-feature lock scope; P06 retains crate-edge
composition and repeated-key rules. No Proverb resolver is implemented here.

## P05 decision

The owner agreed to B: Cargo optional dependencies and feature forwarding,
including optional=true, implicit same-named features, dep:alias suppression and
alias/feature / alias?/feature forms. Prefer explicit dep: entries in examples,
without removing the implicit convenience. Feature closure remains additive,
weak requests wait for activation in the consuming package/context, and strong
forwarding to an optional edge enables an existing same-named local feature.
Structural validation applies even to unused groups. Development requirements
cannot be optional; non-optional dev forwarding still respects test selection.

Activation does not override platform selection, per-crate edge membership or
visibility. Candidate metadata and actual enabled build features remain distinct.
Disabled-optional/all-feature lock scope stays P11. The broader alternatives were
always-active requirements (simpler, but optional integrations cost builds or
separate packages), or an explicit-only subset (less syntax but another Cargo
divergence). No Proverb resolver or package manager is implemented by this decision.

## P06a decision

The owner proposed a union model, then agreed with “sounds good”: package normal
dependencies are shared by every crate, while lib/bin/test dependency tables add
crate-local requirements using direct source entries. Empty and absent tables
both add nothing to external inheritance; there is no subtraction or replacement
mode. Crate-local platform tables use the same platform predicates and selector
syntax. Shared entries retain their feature/cfg/visibility attributes on each
inherited edge; local entries affect only their owning crate. Optional activation
and feature forwarding do not widen declaration scope. Transitive library edges
continue to bring their own dependencies.

This supersedes the earlier recommendation of Cargo defaults plus replacement
lists. Union makes adding a local dependency incapable of removing shared ones;
replacement more easily excludes a shared dependency from one exceptional crate.
The owner chose union's simpler composition. Repeating a source definition for
several, but not all, crates is allowed; centralized reusable definitions remain
an inheritance question. Both models can produce the same selected graph and
retain module/item compilation, while both need a Cargo crate-selection adapter.
Earlier paper cases are migrated explicitly. The old catalogue-only and empty
replacement examples no longer describe the current proposal.

P06b below settles own-library defaults. P06c now covers repeated keys across
shared, local and platform declarations; no silent override is authorized. P11
still decides broader lock coverage. These boundaries are not implementation
shortcuts, and no compiler/model code is changed.

## P06b decision

The owner chose B with “Sure, let's do it”, after clarifying direct versus
transitive dependencies. P06c3 below revises its private-exposure aspect. Each
binary/integration-test crate gets an automatic edge
to its own package library under the library target name, regardless of explicit
or empty dependency tables. No opt-out is added. A package without a library gets
no such edge and the library has no self-edge. Public library items are available;
private and pub(crate) items remain within the library's visibility boundary.
Library-local dependencies are built transitively but do not become direct aliases
in the binary. Shared package dependencies remain direct in every crate under P06a.

The library is checked even if unused by the consumer. A binary or integration
test consumes the normal library build with test unset; the library's own unit-test
build remains separate. Same-package feature/default behavior is unchanged, so
this edge does not reactivate defaults. Explicit alias collisions stay P06c3.
The alternatives were table-controlled inclusion (surprising edge removal when
adding an unrelated dependency) or a dedicated opt-out (another manifest policy).
Independent binaries can use separate packages if avoiding library build cost
matters. No implementation or whole-RFC acceptance follows from this choice.

## P06c1 decision

The owner chose A, proposing that rejecting repetition force authors to refactor
the dependency into each crate that needs it with the appropriate feature requests.
Unconditional shared and crate-local ordinary tables cannot repeat a key, even
with identical declarations, disabled optional edges or an unselected local crate.
Report both origins and the move-to-owning-crates repair. Distinct local tables
may independently declare the same key; normalized alias rules still apply.
Existing different-alias access to one instance is unchanged.

The discarded recommendation B would merge fields on one inherited edge, requiring
source/version, feature/default, optionality, cfg and visibility rules. A removes
that composition step; a local override would also conflict with no subtraction.
Moving the declarations does not create per-crate configured copies: ordinary
version selection, exact cfg consistency and feature unions still apply to the
resulting graph. The owner-facing clarification explicitly preserves that boundary.
P06c2 below settles platform-qualified repetition. P06c3 below settles own-library alias collisions. P07 below settles compatible normal/dev reuse.

## P06c2 decision

The owner chose B with “Yep I agree”. A dependency key may repeat in platform
alternatives naming the same package and source. For each selected crate, target
and directly available dependency kind, at most one declaration may match.
Count inherited shared and local entries together; unconditional entries always
match. Even identical declarations are errors, and optional activation cannot
hide an overlap. There is no preferred table, override or field merging.

Evaluate selected target facts, not a global predicate-disjointness proof. Other
targets, unselected siblings and packages visited only for resolution metadata
do not undergo this selected-build check. The P06c1 unconditional shared/local
ban remains eager. Development overlaps are checked only where development edges
are directly available. P04b still retains requirements across platforms for
version resolution and the lock: complementary requirements can conflict on
versions even when the selected build has a unique entry. Diagnostics identify
the crate, target and declaration origins and suggest complementary predicates
or distinct aliases. Existing normalized-alias validation is unchanged.

A blanket ban would require different aliases even for complementary alternatives.
Cargo-style merging would reintroduce the composition rules just avoided. Two
offline Cargo reference cases showed overlapping Unix/shared entries contributing
both feature requests, and disjoint entries with different local source paths
being rejected. These are Cargo observations, not Proverb semantic executions.
The inspected source-ID check does not establish a canonical-package-name rule.
Changing package/source behind one key is rejected under P16/P17; normal/dev reuse follows P07 below. P06c3 below settles automatic own-library alias composition.

## P06c3 decision

The owner replied “Sure, makes sense” after asking what Rust does and reviewing
the revised recommendation. Adopt automatic own-library access with no explicit
own-library configuration. Remove local-crate entries, including additional
aliases; use the library target name in source. An external declaration colliding
with that normalized alias is a clear error before body checking. Selected target,
crate and dependency-kind applicability control the collision check, before
optional activation; unselected/off-platform declarations do not collide. The
library itself has no generated self-alias. Source entries resolving to the same
package instance are explicitly rejected too, so a bin-local path="." cannot
recreate an extra own-library alias without a crate cycle. A different resolved
release instance of that canonical package remains an external dependency.

This revises the private-exposure part of P06b: binary and test executable pub
signatures need no public-dependency authorization. Library APIs still do, including
the normal library checked as an executable's dependency and independent production
validation during tests. Item privacy, direct-alias requirements, typing, contracts,
proofs and ownership remain enforced. Explicitly published C interfaces retain
their existing eligibility/layout/public-path rules. Whether the automatic
own-library edge supplies that path for an executable's pub extern interface
was explicitly open in P15; the accepted group-2 bundle now resolves it. P15 also settles library
API reachability and severity.

The original recommendation B allowed a matching local-crate entry with public
metadata. Rust comparison showed that this solved a problem introduced by the
draft's executable exposure checks. The owner instead chose to remove the need
for that entry. Four offline Cargo 1.100.1 reference checks accepted automatic
own-library public return types and renamed external aliases, rejected a used
colliding external alias with E0464, and rejected a normal self path dependency
as a cycle. Cargo source inspection also found that experimental private-dependency
compiler annotations are restricted to library targets. No Proverb behavior was
executed by these reference checks.

The earlier local-only own-library-private-edge.reject.json fixture is explicitly
replaced by own-library-exposure.accept.json under this decision. Other item/privacy
and library-exposure rejections remain. RFC 0006 stays draft and unpushed.

## P07 decision

The owner replied “yep sg” to B: compatible normal and development requirements
may share a key and supply one alias in a selected test environment. Both active
entries retain their origins/kinds and contribute features/defaults; exact cfg
requests must agree, and one alias must bind one resolved instance. Neither entry
can replace the other's source or cancel its requests. Public authorization of a
normal library edge remains intact. Within-kind shared/local and platform checks,
normalized-alias uniqueness, own-library reservations and crate scope remain.

A mandatory dev entry can supply an alias without activating an optional normal
entry or its associated local feature. Forwarding applies per eligible declaration:
weak requests can reach the already active dev entry while the normal entry stays
disabled. Its ordinary requests remain absent. The production graph and downstream
normal consumers do not inherit the dev edge. The previously adopted independent
production check remains necessary, since dev requests can enable functionality
missing from the production graph. Broader inactive-source consistency and lock
scope follow the accepted P16/P17/P11 group.

A would retain the old collision ban but require another test alias without
feature isolation: both aliases could still reach the same instance/context.
B matches the ordinary Cargo augmentation pattern. An offline Cargo 1.100.1
probe accepted normal/test checks, failed when the dev-only feature was removed,
and rejected a different local dev source. A second probe accepted weak requests
through a dev entry without activating the normal optional entry/base feature;
separate activation added base, and a production alias mutation failed. These
observations support the documented ordinary behavior, not every Cargo version
or source corner case. No Proverb semantic verdict was executed.

## P08 decision

The owner replied “Yep, let's do it” to B. Package commands find the nearest
ancestor Proverb.toml unless --manifest-path selects an exact file. A malformed
nearer or explicit manifest is an error, never a reason to fall back. Package edits
use the same discovery and edit the selected package; a virtual root without a
selected package does not choose an arbitrary member for such an edit.

Discover the owning workspace separately. A member uses the workspace lock,
build-cache context and existing root-only overrides regardless of invocation
location or explicit manifest path. A package's own workspace declaration starts
a separate context; an undeclared member under an enclosing workspace is diagnosed
rather than silently joined or detached. Dependency manifests do not replace the
consuming command's context. Membership adds no dependency aliases or visibility,
and selecting one member does not itself compile unrelated members. Membership
forms, default-member selection and broader lock coverage remain separate policies.

The alternative exact-directory/member-local behavior required more root management
and could give the same member separate lock/cache contexts. A Cargo 1.100.1 probe
confirmed the basic ancestor/member/workspace distinction and workspace lock/target
ownership, including explicit member paths. Additional failure/editing cases are
paper specifications, not executed Proverb behavior. The earlier two RFC 0006
root scenarios are explicitly migrated under this owner decision.

The owner also asked to accelerate the overall review, noting that several items
should be routine Rust alignment. The expedited plan above supersedes the serial
next-row brief. No P09–P25 policy is silently implemented by this scheduling change.

## Cargo implementation reuse investigation

The owner asked whether Cargo or large parts of it can replace a bespoke package
manager. The owner subsequently agreed to pursue substantial reuse and an isolated
resolver prototype. That authorizes investigation, not a change to remaining
policies or implementation of the unaccepted RFC. Documented boundaries:

- toml/toml_edit and semver are reusable components rather than parsers to rewrite.
- cargo-platform and cargo-util-schemas are maintained for external use with
  semver-compatible APIs. Schemas parse formats; they do not supply all workspace,
  resolution, validation or source-discovery semantics.
- cargo-the-library contains the resolver and Git/cache machinery, but explicitly
  provides no externally stable API/assumption contract. Its resolver accepts
  package summaries and a Registry trait supplying candidates; that is a promising
  adapter boundary, not a requirement for a central network registry.
- A source adapter would still need Proverb's domain/provider identity, exact
  package directory and Git-tag candidate discovery if P16/P17 retain them.
  Cargo's git+version validates the chosen revision's manifest version; it does
  not search Git releases to satisfy a semver range.
- Per-crate edge selection, exact cfg constraints and proof-aware exposure differ
  from Cargo's package graph. Compilation/harness scheduling and module/item proof
  caching remain Proverb responsibilities even if source/version selection is reused.
- cargo metadata is a stable external interface for Cargo workspaces, not a generic
  Proverb resolver API. Using it unchanged entails Cargo-compatible manifests and
  source semantics or a translation layer whose fidelity must be demonstrated.

One offline Cargo 1.100.1 metadata probe reused the P03b native host/target case.
The actual build had host codec/json and target codec without json, but metadata
reported one codec node with features=[json], even with --filter-platform. The
stable package graph alone is therefore insufficient to reconstruct those build
contexts without additional resolution. This is a Cargo observation, not a
Proverb implementation or a full evaluation of embedding Cargo.

Recommended feasibility comparison: stable component reuse; a pinned Cargo
resolver behind candidate/source adapters; and a maintained extraction/fork if
its coupling is smaller than reimplementation. Measure dependency footprint,
startup/warm resolution and upgrade maintenance. Test identity, version conflicts,
feature contexts, Git subdirectories/releases and per-crate edges against the
paper boundaries before choosing. The bounded probe below provides initial
embedding evidence; full feature/lock/build integration is not established.

### First isolated resolver probe

A standalone local spike pinned cargo-the-library 0.101.0 and called its real
resolver::resolve with a custom Registry. Its candidate provider read six local
Git release tags for four canonical identities from exact subdirectories, checked
manifest identity/version, and mapped selected package IDs back to commits.
No Cargo workspace or Cargo.toml translation was needed for that resolver call.
Synthetic registry source IDs served as internal keys, not network services or
a proposed identity encoding. The probe remains outside the design worktree.

Ten asserted scenarios covered compatible unification, incompatible coexistence,
feature availability, distinct authorities with identical names/versions,
compatible-pin rejection, all-platform versus prefiltered-platform resolution,
explicit library edges, an empty edge table, old-selection preference versus a
new feature requirement, and provenance replay. A whole-catalogue mutation failed
where explicit library edges passed. A legacy-feature request forced an older
release; removing it selected the newer release, detecting that mutation too. Three additional checks rejected wrong
identity, tag/version mismatch and unsupported duplicate identity/version entries.
The last is a spike limitation, not a policy gap; P17 is now settled above. P06a subsequently changed external
inheritance to additive scope: the probe's old empty-table/catalogue observations
are historical adapter evidence, not current Proverb expectations.

The standalone Linux normal/build tree contains 313 package entries including
the probe. Its unoptimized, debug-info-disabled binary is 29,664,632 bytes.
A tiny repeated in-process resolve had a 165-microsecond median in the recorded
run; this is neither a representative performance benchmark nor compiler speed.
The initial default-features=false Cargo build failed with 17 missing gix
transport-API errors; restoring the published default feature set succeeded.
No Cargo source was patched. This supports evaluating an extraction if dependency
footprint matters, rather than assuming a minimal resolver-only crate exists.

Modern effective feature resolution is still unproven: Cargo's separate API
requires Workspace, RustcTargetData, PackageSet and CompileKind inputs. The
version graph's features are not a substitute. Remote acquisition/authentication,
domain discovery, real locks/digests, sibling snapshot paths, full crate graphs,
exact cfg, proof exposure and upgrade compatibility were not implemented or tested.
The current evidence supports further adapter work, not wholesale Cargo adoption
or a change to compilation granularity. The probe observed both the all-platform
conflict and the successful prefiltered Linux alternative; the owner subsequently
chose the former policy in P04b, independently of any implementation choice.

Sources inspected:
[cargo library](https://docs.rs/cargo/latest/cargo/),
[resolver API](https://docs.rs/cargo/latest/cargo/resolver/fn.resolve.html),
[cargo-platform](https://docs.rs/cargo-platform/latest/cargo_platform/),
[cargo-util-schemas](https://docs.rs/cargo-util-schemas/latest/cargo_util_schemas/),
[external tools](https://doc.rust-lang.org/cargo/reference/external-tools.html),
[Git version meaning](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html#the-role-of-the-version-key).

## Log

### 2026-12-02, owner request after Rust audit

Authorized removing low-value divergences, then reviewing major policies one by
one. Requested a single local commit amended after each decision, with the final
PR update deferred until the end. Applied the alignment table locally; all
substantive queue entries remain pending. No semantic acceptance of the entire
RFC and no implementation were requested.

### 2026-12-02, owner response to P01

“Yes, I'm okay with B.” Recorded incompatible-version coexistence with
compatible-version unification preferred. Updated the local RFC, nominal-identity,
resolver, lock, path and cfg interactions and boundary examples; no PR update.
The remaining policies are pending, starting with P02 version requirements.

### 2026-12-02, owner response to P02

“Yep I agree” to adopting Cargo's version requirement syntax and prerelease
matching rules. Recorded P02 as decided and updated rules, RFC, issue queue and
paper boundaries. P02b's conflicting-exact-pins policy remains undecided. The
single local commit is amended; the published PR remains unchanged.

### 2026-12-02, owner response to P02b

“yep I agree” to option A: match Cargo's mandatory unification within each
compatibility line. Converted the conflicting exact-pin case from open to
reject and added numeric-line and alternative-release boundaries. P03 feature
composition is next. The single local commit is amended; no PR update.

### 2026-12-02, owner response to P03

“sure” to additive features plus separate exact cfg selections. Updated the local
draft and leaf-feature boundaries. Defaults, expansion/forwarding and context
boundaries remain separate follow-ups. The full RFC stays draft; the same local
commit is amended without updating the published PR.

### 2026-12-02, owner response to P03a

“yep sure” to Cargo-style default features and local groups, including per-edge
opt-out and root --features/--no-default-features. Updated the local draft and
boundary cases; context union remains P03b and forwarding remains P05. The same
local commit is amended without publishing the PR revision.

### 2026-12-02, owner response to P03b

“Sure, works” to modern Cargo feature boundaries plus independent production
validation during the default test command. Recorded normal/test graph separation,
host/target separation, integration-library feature behavior and cache boundaries.
Conditional dependency syntax and lock coverage remain follow-ups. The same local
commit is amended without updating the published PR.

### 2026-12-02, owner response to P04a and reuse question

“Yep I agree” to Cargo-style platform dependency tables with the platform-only
predicate restriction. Recorded that choice and distinct-key boundary cases;
inactive resolution/lock policy and repeated-key composition remain open. The
owner also asked about reusing Cargo wholesale or in parts. Recorded documented
reuse seams and limitations without choosing an implementation or changing the
remaining policy decisions. The same local commit is amended; no PR update.

### 2026-12-02, owner agreement to Cargo reuse investigation

“Yep I agree, thanks” to substantial component reuse and an isolated Cargo
resolver prototype. Ran a standalone local probe and recorded successes,
limitations and footprint without implementing a Proverb package manager.
No pending policy, including P04b inactive-platform resolution, was decided by
this agreement. Kept the same local revision commit and did not update the PR.

### 2026-12-03, owner decision P04b

“yep works” to across-platform version resolution. Recorded the distinction
between shared resolution and the selected build graph, off-platform lock and
offline requirements, and nine paper boundaries. Workspace/all-feature lock scope
and the remaining policy queue stay open. Amended the same local commit; no PR
update or Proverb package-manager implementation.

### 2026-12-03, owner decision P05

“yep I agree” to Cargo-style optional dependencies and strong/weak forwarding.
Recorded activation, implicit-name suppression, candidate/build separation and
boundary examples. Disabled-optional/all-feature lock coverage remains P11.
Split P06 into crate inheritance, own-library defaults and repeated-platform-key
composition for separate decisions. The same local commit is amended; no PR update.

### 2026-12-03, owner decision P06a

After considering replacement lists, the owner suggested shared package edges
plus unique crate additions and agreed with “sounds good”. Recorded additive
union, direct crate-local source entries and no subtraction. Migrated the earlier
RFC 0006 paper boundaries explicitly, including the removed catalogue-reference
form and shorthand-only public restriction. Shared/crate-local visibility follows
edge scope; P06b own-library defaults and P06c key composition remain open. The
same local revision commit is amended; no PR update or implementation.

### 2026-12-03, owner decision P06b

“Sure, let's do it” to the automatic private own-library edge. The owner first
asked whether this would expose library dependencies to binaries; clarified that
those dependencies remain transitive unless separately declared or deliberately
re-exported, and that item privacy still separates crates. Recorded inclusion,
normal-library test configuration, default-feature preservation and boundary cases.
Split repeated-key review into shared/local, platform, and own-library collisions.
The same local commit is amended, with no PR update or implementation.

### 2026-12-03, owner decision P06c1

“I think we could go with A” and move the dependency entry into each crate that
needs it with the right features. Recorded rejection of unconditional shared/local
key repetition, the explicit per-crate repair and seven paper boundaries. Clarified
that resolved-instance feature unions remain in force. The former compatible-merge
recommendation was not adopted. Platform and own-library collisions remain separate
questions. The same local commit is amended; no PR update or implementation.

### 2026-12-03, owner decision P06c2

The owner replied “Yep I agree” to B: allow platform alternatives for the same
package/source, with at most one matching declaration per selected crate/target.
Recorded overlap rejection, identical-entry behavior, current-target evaluation
and preserved across-platform version resolution. Added paper boundaries for
shared/local scope, optional activation, test-only development edges, unselected
crates and resolution-only packages. Source/identity changes, own-library aliases
and normal/dev collisions remain open. The RFC stays draft in the one local
amended commit; no PR update or implementation is authorized by this decision.

### 2026-12-03, owner decision P06c3 after Rust comparison

The owner replied “Sure, makes sense” to automatic own-library access without
explicit configuration and an early collision diagnostic. This supersedes the
prior private-exposure aspect of P06b and the unaccepted matching-entry proposal:
executable pub declarations do not require public-dependency authorization, while
library APIs and published C interfaces retain their checks. Removed local-crate
syntax and migrated the local-only private-edge rejection to acceptance. Added
paper collision, executable-exposure and library-check boundaries. The same local
commit is amended; no compiler implementation, push or whole-RFC acceptance.

### 2026-12-03, owner decision P07

The owner replied “yep sg” to compatible normal/dev alias reuse. Recorded one
resolved instance per alias, additive test-graph requests, preserved optional
activation and normal public authorization, and unchanged independent production
validation. Added paper boundaries and clarified weak forwarding when a mandatory
dev entry shares an optional normal key. Root/workspace discovery remains next;
no P08 rule is adopted here. Continue amending the one local commit without a
push, implementation or whole-RFC acceptance.

### 2026-12-03, owner decision P08 and review acceleration

“Yep, let's do it” accepted B for nearest-manifest discovery and owning workspace
context, including package-editing commands and explicit manifest selection. The
owner also asked for an overall count and faster handling of small divergences.
Recorded 16 decisions through P08 and grouped the remaining 17 rows into a routine
Rust/Cargo batch, preserved agreements, three material policy groups and explicit
implementation follow-ups. Stop presenting every compatibility detail as another
owner choice. Keep local amendment, validation and review; no push or whole-RFC
acceptance follows from the workflow change.

### 2026-12-03, owner authorization for routine alignment batch

The owner replied “sounds good” to the accelerated plan. Applied the five routine
rows together; retained existing cfg, tests, compilation and source boundaries.
Added proposed rules and paper boundaries; migrated the draft-only strict unknown
key/root metadata rejections to warnings. Cargo/rustc reference probes establish
comparison behavior only. Material identity/lock/override, coherence/API and
build/native/target choices remain for three grouped discussions. Continue the
single local amendment without a push or whole-RFC acceptance.

### 2026-12-03, routine batch review and next brief

A fresh read-only reviewer identified Cargo exclusion/default-member details,
nested workspace ownership, README selection and ignored inherited source fields;
corrected those plus a rejection fixture with a second name error. No blockers
remained. Repository check: 0 errors, 15 warnings; the 23 new fixture paths are
paper semantics (49 TOML inputs independently parsed). Prepared the pending group-1
resolution/distribution brief without recording its recommendations as decisions.

### 2026-12-03, owner acceptance of resolution/distribution bundle

The owner accepted all four recommendations: broad workspace lock resolution,
registry-free authority identities, relaxed Git selectors with release-tag range
selection, and root candidate patches. Updated rules and paper fixtures, explicitly
migrating this RFC's two selected-root-only acceptances and tag-plus-version
rejection. Whole-RFC acceptance, source wire formats and the remaining two material
groups are not implied. Amend the same local commit and leave PR #57 unchanged.

### 2026-12-03, next grouped brief

Prepared P12/P15 as one pending coherence/API discussion with examples, alternatives
and costs. No recommendation in that brief is recorded as accepted. A mechanical
clarification in the current group-1 patch makes existing coherence checks refer
to the selected build graph, not unselected lock-only metadata; orphan breadth is
unchanged until the next owner decision.

### 2026-12-03, resolution/distribution review

Fresh independent read-only review found no remaining blockers after source-family
scope, patch-source semantics and fixture corrections. Check: 0 errors, 14 warnings;
33 changed/new fixture paths and 98 embedded TOML manifests structurally validated.
The Proverb semantics remain unexecuted paper proposals. Recorded the accepted
bundle and pending next brief in the same local revision, without pushing.

### 2026-12-03, owner acceptance of coherence/API bundle

The owner agreed to both recommendations. Recorded ordered local-type impl
ownership, effective semantic API reachability with hard proof-aware checks, and
fixed own-library C authorization. Added paper boundaries and resolved the prior
C open fixture without changing other RFCs' decided examples. One material group
remains; the whole RFC stays draft and the same local commit remains unpushed.

### 2026-12-03, final grouped brief prepared

Prepared P19/P24 with build-task, native-provider and multi-target choices plus an
explicit boundary for unrequested target/runtime expansion. These recommendations
remain pending. Also resolved the stale exact-revisions open fixture under the
already accepted group-1 snapshot rule; this is a missed-record cleanup, not a new
source policy. No published PR update yet.

### 2026-12-03, coherence/API independent review

Fresh read-only review corrected union locality and made explicit that associated
item definitions do not select or distinguish implementations. No blockers remained.
The reviewer parsed 48 TOML inputs in 23 new/migrated fixture paths; check reports
0 errors and 14 warnings. Offline rustc ownership comparisons matched intended
outcomes, but Proverb semantic verdicts remain unexecuted. Amend the same local
commit; only the final group remains for owner review.

### 2026-12-03, owner decision P19/P24 and audit completion

The owner confirmed the final recommendation bundle, asking whether the divergence
primarily supports reliable fine-grained caching. Recorded that motivation without
claiming Cargo lacks incremental builds. Added declared-task, per-artifact native
provider and independent-target rules plus nine paper scenarios. Preserved P20/P22/P23
and assigned P25 protocol/platform prerequisites explicitly. This closes the policy
audit; final review and the requested PR update do not accept the whole RFC.

### 2026-12-03, final review and current-main integration

The independent reviewer found the ordinary package source-containment rule lacked
an explicit admission path for task-owned generated modules. Added that narrow
provenance-based exception and retained ordinary path containment. Re-review found
no blocker, including integration with main's accepted generic overlap and proposed
explicit-opening policies. The whole RFC returns to proposed, not accepted; its
main decision issue remains open. The accumulated revision includes current main
without altering its implementation, accepted records or existing fixtures.

### 2026-12-03, second Rust/Cargo audit decisions

The owner approved the eight recommendations. Matching platform requests compose.
Workspace inheritance follows Cargo for supported fields and admits identical exact
cfg restatements. Structural cfg, cfg! and cfg_attr use declared inputs. Invalid
test registration remains an error. Test filters use module paths, with unique
internal identities and optional strict matching. The CLI and target failure
scheduling follow Cargo.
