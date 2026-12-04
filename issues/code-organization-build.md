# Implement code organization, packages, cfg and testing

- **Kind:** task
- **Status:** open
- **Blocks:** source migration and native package test workflow
- **Rules:** `mod.module`, `mod.vis`, `mod.coherence.orphan`, `mod.signature`, `pkg.root`, `pkg.crate.dependencies`, `pkg.target-dependencies.unique`, `pkg.resolve.scope`, `pkg.lock`, `pkg.cache`, `pkg.build-task`, `pkg.native.providers`, `mod.dependency.exposure`, `cfg.placement`, `cfg.helpers`, `cfg.identity`, `builtin.syntax`, `test.declaration`, `test.isolation`, `test.selection`, `test.cache`

[PR #57](https://github.com/nikhilgarg28/proverb/pull/57) defines the work. Keep one
build PR with reviewable commits and update the task notes as slices land. Run
the package examples at the first stage that can decide them. Record unsupported
syntax or semantics separately from passing verdicts. The owner accepted the RFC for implementation on PR #72. The first two commits
provide reusable fixture tooling. Follow the model-first order for semantic work.

| Task | Work and intended commit boundaries | Evidence for completion |
|---|---|---|
| 1. Reference model and source organization | Define module/crate identities, selected-source inputs, descendant visibility, imports, re-exports, glob cycles and coherence queries in the reference model. Wire explicit root/module loading and stable source identities into syntax/resolution, then update type and elaboration queries. Port legacy directory/file-private fixtures with an explicit migration ledger. Preserve the generic overlap and explicit-opening rules already on main. | Run reference/compiler comparisons for visibility, sibling crates, ambiguous imports, path containment and impl selection, with successful neighbors and rejected cases. |
| 2. Configuration and signatures | Parse supported attribute placements and fixed helpers. Produce a configuration-selected tree before indices, signature/layout queries and elaboration. Validate loaded predicates even in excluded forms. Record positive and negative lookups, proof openings and configuration inputs. Add module signatures and item invalidation before optimizing cache reuse. | Exercise cfg field and member selection, layout and proof dependencies, excluded files, and cfg! with an ill-formed ordinary branch. Measure affected items after body, API, cfg and impl edits. |
| 3. Package graph and exposure | Introduce manifest and workspace selection, local source acquisition, dependency scopes and one library edge per applicable sibling. Implement version and feature resolution, platform composition, lock closure versus selected build projection, and public exposure across contracts, traits and C layouts. Test Cargo component reuse behind an adapter against the same fixtures before depending on it. Add Git/discovery, locks, tasks and linking as their protocols settle. | Cover root/member selection, composition and exact cfg errors, version coexistence, public/private closure, offline determinism and independent platforms. Verify task provenance, enforced inputs and per-artifact native providers when runnable. |
| 4. Built-ins and tests | Implement fixed bang forms and checked diagnostic lowering. Add the consuming std::test reporting protocol and ordinary linear cleanup. Build selected unit/integration targets and independent production validation. Emit private dispatch and run children with bounded output, framing, timeout and Cargo-compatible selection and scheduling. | Check result and assert failures, invalid registration, abort and malformed frames, zero matches and strict filtering, and target-level fail-fast. No unsupported case may pass. |
| 5. Warm workflow and migration | Reuse checked signatures, bodies, discovery results and objects where actual dependencies agree. Wire watch and run selection. Migrate standard-library examples and command integrations, and document supported modes. | Measure cold build, warm no-op, one test edit, helper edit, API edit and cfg flip. Report parse/check/proof/code generation/link/startup costs and invalidation reasons. |

The complete RFC acceptance belongs to the [design decision](code-organization.md).
[Package formats](package-formats.md) tracks the choices that still block
interoperable Git/discovery/digest/lock encodings, declared host tasks and native
toolchain interfaces. The local try convenience depends on RFC 0002 and the
Scope::Needs collector work belongs to its companion PR #58. Implement ordinary
test resource handling against the accepted entry and using rules. Expand
capability or trust behavior only under its separate accepted record. Do not
infer protocols or test outcomes from paper scenario text.

## Log

### 2026-12-03, implementation request

The owner requested a task plan and one implementation PR with a series of commits.
The first slice provides fixture tooling while the updated proposal is reviewed.

### 2026-12-03, accepted for build

The owner asked for executable Lean coverage of cfg, modules, test markers and
the typed manifest and graph rules where practical. Keep the design and build
PRs open for later merge.
