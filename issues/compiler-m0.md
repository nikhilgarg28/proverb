# Milestone M0: the core, serialized and checked

- **Kind:** task
- **Status:** closed
- **Closed by:** the pull request that added `compiler/crates/core`, `lean/Export.lean` and `litmus-core/`

## Goal

The first milestone of [the compiler plan](../design/compiler.md): the core's serialized form, the Lean model's litmus programs as core files, and a core checker in the compiler that agrees with the Lean checker on them.

## Required behavior

- `lean/Export.lean` writes every litmus program of the model to `litmus-core/`, with the model's verdict and what its interpreter did.
- `compiler/crates/core` reads those files and checks them, with no dependency on any front end.
- `cargo xtask diff-core` compares the two checkers on the exported programs and on random programs with planted mistakes.

## Out of scope

Erasure and code generation (M1); any source syntax (M2); reporting the rule that rejected (see [checkers-report-rules](checkers-report-rules.md)); one schema for both sides (see [core-schema-single-source](core-schema-single-source.md)).

## Verification

`cargo test --workspace`, `cargo xtask diff-core --fuzz 20000`, and the same comparison with a rule of the compiler's checker weakened, which must report disagreements.

## Log

### 2026-11-30, M0

49 exported programs: the compiler's checker gives each the required verdict and agrees with the model. 20,000 random programs: 15,522 accepted by both, 4,478 rejected by both, no disagreement. With the join rule removed from the compiler's checker: 1 exported program and 394 random programs disagree. With the proof obligation of division removed: 2 and 562.

The comparison is of verdicts only. The two checkers do not yet report which rule rejected a program, so two rejections for different reasons count as agreement.
