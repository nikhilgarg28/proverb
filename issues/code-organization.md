# Modules, configuration and testing

- **Kind:** decision
- **Status:** open
- **Blocks:** source organization migration, cfg implementation and native test harness
- **Rules:** `mod.module`, `mod.vis`, `mod.coherence`, `cfg.selection`, `test.declaration`, `test.isolation`

## Question

Adopt the complete recommendations in [RFC 0006](../design/rfcs/0006-code-organization.md)?
The owner requested the module/descendant-privacy direction, selected-program
cfg semantics, ordinary Result-returning tests, fast iteration, and one RFC.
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
| O8: test API | #[test] fn() -> TestResult, explicit services, fallible expect helpers and ? | Mandatory context or implicit abort loses ordinary Result composition |
| O9: isolation | Fresh process per test, bounded concurrency, reusable executables | Threads cannot contain abort; process reuse weakens state isolation |
| O10: workflow | Normal-config validation plus unit/integration test targets; exact filters and warm item caches | Test-only validation can hide production cfg errors |

## Related work

RFC 0002 supplies local try boundaries; it remains proposed. Root capabilities
are governed by the executable-entry rules and their own open decisions.
The existing dependency-visibility/package-management proposals must reconcile
manifest keys and exported crate signatures before combined implementation.
No feature-union or resolver policy is adopted by spelling cfg like Rust.
Scope::Needs is recorded in RFC 0006 for traceability, with its actual spec
patch in a separate stacked PR, as requested. No second RFC is created.

## Log

### 2026-12-02, owner request

Requested one RFC and PR for Rust-like modules, descendant privacy,
crate/package terminology, fine compilation, cfg and the test structure/harness.
Requested a separate Scope::Needs change, without another RFC.
