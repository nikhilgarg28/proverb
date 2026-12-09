# The compiler's core and the Lean model back to chapter 13

- **Kind:** task
- **Status:** open
- **Rules:** `core.syntax.statements`, `core.syntax.steps`, `core.syntax.none`, `core.check.call`, `core.check.step`, `core.check.join`, `core.check.loop`, `core.check.intrinsic`, `perm.define`, `life.rules`, `mod.check`, `mod.declaration.complete`, `elab.hole`

## Goal

Chapter 13 already specifies a small proof-carrying core:

- one contract per function, with logical parameters, a `needs` group and a
  `gives` group (`core.syntax.functions`);
- one `step` form for resource steps (`core.syntax.steps`,
  `core.check.step`);
- proof terms written at each call, `return`, `jump`, `continue` and
  `break`;
- no holes, no search, and no knowledge of lifetimes, references or
  `assert` (`core.syntax.none`).

The compiler's core and the Lean model have drifted from it. This task
brings both back to the chapter as written, without new rules. It extends
[core-revision-build](core-revision-build.md), which covers the lifetime and
`assert` part, and it should be done before more source features are added
on the present representation.

## Where they differ

These come from the read-only audit of main at 715732c2 (2026-12-08). Paths
are under `compiler/crates` unless they begin with `lean/`.

| # | Drift | Rule it departs from |
|---|---|---|
| 1 | Core has 37 statement forms plus 21 `TokenStep` and 13 `TokenRecordStep` forms (`core/src/syntax.rs`). The extra forms duplicate call and return for the case where permissions are involved | `core.syntax.statements`, `core.syntax.steps`, `core.check.step` |
| 2 | `FnDecl` carries three contracts: `needs`/`gives` over the old terms, `typed_postcondition`, and `token_contract`, whose argument order depends on the category of each argument | `core.syntax.functions`, `core.check.call` |
| 3 | There are two term languages (`syntax::Term` and `proof_kernel::Term`) and two representations of a token (`Ty::Perm("Token", ..)` and `TokenType`) | `core.syntax.terms` |
| 4 | Whole-body certificates are generated separately for bodies with and without loops (`core/src/typed_postcondition.rs`, `typed_postcondition/loops.rs`, `loops/trace.rs`, and the same split in `lean/Proverb/ProofLoop*.lean`). An untyped search still runs in the core checker (`Prove`, `search.rs`, `source_fact_scope.rs`) | `core.syntax.none`, `core.check.join`, `core.check.loop`, `elab.hole`; see [core-proof-sites](core-proof-sites.md) |
| 5 | `Lend`, `Unlend`, `Ty::Ref`, `Ite`, `Prove` and `Assert` remain in Core. Lifetime `Intrinsic`s and a hard-coded `Alive(k) = Token("std::lifetime::exclusive contribution" k)` are in `core/src/intrinsics.rs` and `lean/Proverb/Check.lean`, while `std` declares `Alive` as an opaque `perm` | `core.syntax.none`, `perm.define`, `life.rules` |
| 6 | Erasure and elaboration identify declarations by spelling or path (`erase/src/lower.rs`, `erase/src/lib.rs`, `elab/src/lib.rs`, `elab/src/logic/resource.rs`, `core/src/resource_steps.rs`) | `core.check.intrinsic`; see [std-lang-items](std-lang-items.md) |
| 7 | A declaration of `std` reaches Core only when a client reaches it, and an opaque `std` type is abstract unless its representation is reached (`elab/src/lib.rs`, `unlowered_std`) | `mod.check`, `mod.declaration.complete` |
| 8 | The core logic environment, the token ledger and the typed checks run only when certain features are present, sequentially over the whole program (`core/src/check.rs`, `check_program_impl`) | `mod.check`; `design/performance.md` |

## Required behavior

1. **Lean first.** State the chapter 13 judgements for calls, steps, joins
   and loops, holds and `enter` as Lean relations. The executable checker
   must agree with them on the litmus corpus. A proof that the checker
   implies the relation is wanted but does not block the rest.
2. **One contract and one step form.** Collapse `token_contract`,
   `typed_postcondition` and the old `needs`/`gives` into the one signature
   of `core.syntax.functions`. Collapse `TokenStep` and `TokenRecordStep`
   into `step`, with `take`, `put`, `unpack`, `pack` and ordinary calls.
   Use one term language and one permission type.
3. **Proofs where chapter 13 puts them,** as the owner decided in
   [core-proof-sites](core-proof-sites.md). Elaboration resolves every hole
   to a term. The core checks terms with the kernel and has no search, no
   `Prove` and no whole-body generator.
4. **Lifetimes out of the core,** as
   [core-revision-build](core-revision-build.md) requires. `Alive` is
   defined in `std` over its lifetime charter, and the core checker and the
   model contain no lifetime constant.
5. **No meaning from names,** once [std-lang-items](std-lang-items.md) is
   decided.
6. **Each item checked once, in parallel,** with the logic and resource
   checks inside the per-item pass. `std` is checked as a package, and the
   result does not depend on what a client reaches.

Each step lands as its own build PR, in this order. Every decided litmus
example keeps its outcome. A core litmus program for a removed form is
rewritten, not deleted.

## Out of scope

Implementation clean-ups that change no meaning are tracked here as notes,
not as requirements, so each can be scheduled on its own:

- one pattern-matrix match compiler in place of the shape-specific lowerings
  in `elab/src/lower/match_*`;
- structured core errors with source-site ids in place of parsing error
  strings in `elab/src/lib.rs` and `elab/src/logic/resource.rs`;
- typed synthetic names in place of the `"$..."` string families;
- interned proof terms;
- a `mutate` test helper that requires its edit to apply, in place of the
  unchecked `str::replace` calls in `elab/tests/logical.rs`.

## Verification

For each step:

- `lake build litmus` and the litmus run;
- `cargo xtask diff-core --fuzz 20000`;
- `cargo xtask check`;
- `cargo test --workspace`;
- `cargo xtask bench --record` before and after.

Planted mistakes for each collapsed form must still be rejected (AGENTS.md
rule 8). After step 5, a lint fails if a comparison under `compiler/crates`
uses a path or spelling of a `std` declaration.

## Log

### 2026-12-08, audit of the compiler foundations

Opened from the read-only audit of the compiler, the Lean model and #110
on main at 715732c2. The audit report is attached to the project thread.
The owner supported consolidating before further feature work.

### 2026-12-08, owner, project thread

The owner agreed to:

- check `std` once as a package, independent of what a client reaches
  (step 6);
- state the core rules as Lean relations before code (step 1);
- proofs at each exit ([core-proof-sites](core-proof-sites.md)).

### 2026-12-08, progress at handover

Handed to a fresh session at the owner's request. State of each step of
"Required behavior":

1. **Lean first:** in flight. The first cut is done in PR #121 (branch
   `claude/core-conformance-1-lean-rules`, off `main`), ready for review.
   It adds `lean/Proverb/CoreSpec/{Syntax,Rules,Examples}.lean`: the
   judgement `D; J; G; L |- s : R` as an inductive relation `Checks` over
   a new spec-shaped syntax, parametric in the logic. It covers move,
   copy, assign, call, step, take, put, case, join and jump, loop with
   continue and break, hold, release, enter and exit, return, abort and
   end, over locals only. The examples prove one accepted program and two
   rejections. CI is red there only on `main`'s known clippy and
   litmus-core failures (fixed in #116).
   Still open, as step 1b: fields and elements, pack and unpack,
   destructure, select and accessors, closures, pointers, statics,
   generics, `&mut` snapshot versions, and the agreement check of
   `Check.lean` against `CoreSpec.Rules` on the litmus corpus. Not started;
   no branch yet.
2. **One contract and one step form:** open, not started. To be stacked
   on the rename build branch `claude/charter-deed-build` (PR #120), which
   may be rewritten: fetch and reset before stacking.
3. **Proofs at each exit:** open, not started.
4. **Lifetimes out of the core:** open, not started.
5. **No meaning from names:** open; waits on RFC 0018 (PR #113, draft),
   which lands after the macros RFC (#61).
6. **Each item checked once, std as a package:** open, not started.

Related: the dyn thread's RFC 0021 (draft PR #125) assumes chapter 13's
case, pack, hold and join; tell that thread if step 1b shapes pack or
unpack differently. PR #125 and PR #115 both add a `spec/24-…` file; one
must renumber.
