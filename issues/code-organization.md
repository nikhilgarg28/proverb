# Code organization, packaging, configuration and testing

- **Kind:** decision
- **Status:** open
- **Blocks:** source organization migration, cfg implementation and native test harness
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
| O4: proof opacity | Unfold only in defining module; track body dependencies | Descendant unfolding would couple child proofs to parent definitions |
| O5: implementation placement | Owner crate, declaration-only coherence index; own methods use defining crate | Keep module-local impls, limiting source rearrangement |
| O6: cfg | Declared arbitrary predicates, whole declarations/modules, selected program only | Statement/field cfg creates partial entities; checking all variants is a different contract |
| O7: cfg composition | Explicit per-package options; conflicting sets diagnosed | Feature union or multiple configured instances needs another policy |
| O8: test API | #[test] fn() -> R where R: Termination; consuming Report conversion, unit/Result/custom returns; both assert! and expect_eq(...)? | TestResult-only restricts ordinary test functions; an exit code loses structured diagnostics |
| O9: isolation | Fresh process per test, bounded concurrency, reusable executables | Threads cannot contain abort; process reuse weakens state isolation |
| O10: workflow | Normal-config validation plus unit/integration test targets; exact filters and warm item caches | Test-only validation can hide production cfg errors |
| O11: built-in syntax | Reserve bare name!(...) for fixed built-ins, checked assertion wrappers, no general macros; debug! alone is removable | Ordinary functions cannot provide the same capture and lazy evaluation |
| O12: error reporting | Explicit consuming IntoTestFailure, bounded owned diagnostics, always-enabled fatal output adapter over existing diagnostic trust boundary | Blanket formatting may discard linear errors; removable debug output loses failures |

| O13: package/crate units | One library per package, multiple binaries/tests and multiple independently versioned packages per repository | Several libraries in a package share a version and complicate selection |
| O14: manifest | Proverb.toml format 1; shared source catalogue and explicit per-crate edges with a simple-library shorthand | Implicit dependencies in every crate couple libraries to CLI-only packages |
| O15: distribution | Authority/package-path identities, fixed GitHub repo/subdir split, authorized domain discovery, repository snapshot fetch cache | Registry-only discovery is unnecessary; package-only acquisition can come later |
| O16: selection | One instance/cfg set per identity, lock preference, Git release ranges; path siblings select the same snapshot | Independent packages may use different commits; same identity conflicts require resolution |
| O17: visibility | Private crate edges by default; public closure covers contracts/models/traits/C layouts and re-exports | Package-wide exposure could let one sibling authorize another's API |
| O18: remaining formats | Preserve explicit wire/native/registry follow-ups in package-formats | Paper manifests do not authorize guessed discovery/lock protocols |

## Related work

RFC 0002 supplies local try boundaries; it remains proposed. Root capabilities
are governed by the executable-entry rules and their own open decisions.
The dependency-visibility proposal and registry-free package model are now
consolidated in RFC 0006. PR #43 retains the original RFC 0001 review history;
PR #36 retains the predecessor package record. Wire formats remain in
[package-formats](package-formats.md).
No feature-union or resolver policy is adopted by spelling cfg like Rust.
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
