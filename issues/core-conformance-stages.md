# How steps 2 and 3 of core conformance are staged

- **Kind:** decision
- **Status:** open
- **Blocks:** [core-conformance](core-conformance.md), steps 2 and 3
- **Rules:** `core.syntax.functions`, `core.syntax.steps`, `core.syntax.terms`, `core.syntax.none`, `core.check.step`, `core.sound.kernel`, `logic.hole`, `logic.hole.linear`, `logic.hole.store`

## Question

Step 1 of [core-conformance](core-conformance.md) is done: chapter 13 is
stated as relations (`lean/Proverb/CoreSpec/Rules.lean`), and
`CoreSpec.Exec` is an executable checker for the same syntax.
`lean/CoreCensus.lean` counts what the litmus corpus uses that the chapter
does not have. Of 1450 programs, 132 use only forms of the chapter; 1123
use a form or a contract that step 2 removes; 715 rest on search or
matching that step 3 replaces with terms; 26 use a lifetime intrinsic.

Reading the compiler's core for step 2 found that steps 2 and 3 cannot be
done one after the other as the task lists them. Three facts decide this:

- The old `needs`/`gives` contract is written in the untyped term language
  (`syntax::Term`) and is discharged by the search inside the core checker
  (`core/src/search.rs`, `core/src/linear.rs`). The other two contracts are
  written in kernel terms. "One contract" needs one term language, and the
  untyped one cannot be dropped while the core still searches.
- No part of the compiler produces a kernel term for a linear-arithmetic
  fact. `linear` is a decision procedure in the core and in the model
  (`Lin.linear`). `elab/src/logic/search.rs` produces terms only for
  conjunction elimination, implication and Boolean discrimination.
  `logic.hole.store` and `core.sound.kernel` require every found proof to
  be a term the kernel checks.
- The deed forms (`DeedStep`, `DeedRecordStep`, `deedContract`) are already
  in kernel terms, so they can move to the one signature and the one `step`
  form without touching the search.

The questions below are how to stage the work. Each stage is one build PR,
with the Lean model first, and keeps every decided litmus outcome.

1. **Order.** Proposed stages:

   | Stage | What changes | Removes |
   |---|---|---|
   | A | Lean: `CoreSpec` instantiated with the proof kernel (`L \|- t : A` is the kernel's check; snapshot types from `RuntimeModel`). The six deed rules stated as step signatures. Litmus programs for deeds rewritten in `CoreSpec.Syntax`. | nothing yet |
   | B | Compiler: one `Contract` on `FnDecl` (logical parameters, `needs`, `gives`, in kernel terms). `deedContract` and the deed call and return forms are expressed through it. | `DeedContract`, six `DeedStep` call and return forms |
   | C | The deed primitives become `step` on the six deed rules, and `transfer` becomes `cast`. A local record of deeds becomes a local of a struct type with permission fields, under `unpack`, `put`, `take`, `pack` and `move` as they are. Building and taking apart a `perm` record held as a permission variable become the two steps its declaration gives (`core.syntax.steps`). | the rest of `DeedStep`, `DeedRecordStep`, the deed ledger as a separate pass |
   | D | Elaboration resolves each hole to a kernel term: a known fact, `compute`, `linear`. The core checks the term. | `core/src/search.rs`, `core/src/linear.rs` as checker code, `Prove`, `let` by search |
   | E | Old `needs`/`gives` propositions and struct invariants move to kernel terms on the one `Contract`, with proofs at call, `return` and `pack`. | `syntax::Term`, `needs_p`, `gives_p`, `lparams` matching |
   | F | Joins and loops carry signatures and proofs at each jump (`elab.join`, `elab.kept`); `typedPostcondition` becomes `gives` entries proved at `return`. | `TypedPostcondition`, both whole-body generators |

   Options: this order (recommended); or D to F first, so the search goes
   before the deed forms.

2. **How `linear` yields a term.** `logic.hole.linear` decides linear
   arithmetic over `Int` and `Nat`. For the kernel to check the result,
   elaboration must emit a term. Options:

   - (a) A certificate (the multipliers of a refutation and the case
     splits) expanded to a term over a small library of checked lemmas.
     The kernel checks an ordinary term. Terms grow with the size of the
     problem, so compile time needs watching.
   - (b) Reflection: one checker function for certificates, defined and
     proved sound once in the logic; each proof is that lemma applied to a
     certificate, checked by evaluation in the kernel. Small terms, but the
     soundness proof must itself be written in the kernel's vocabulary, and
     the Rust kernel must evaluate fast.
   - (c) Keep `linear` as a procedure the core trusts. This departs from
     `core.sound.kernel` and needs an RFC.

   Recommended: (a), written as a design record before stage D, with a
   spike that measures term size and checking time on the litmus corpus.
   (b) can replace (a) later without changing what the core accepts.

3. **Primitive operations.** The model and the compiler have `prim` and
   `unary` right-hand sides (393 litmus programs). Chapter 13 has no such
   form: an operation is a call to a trusted declaration whose contract
   states its precondition. Options: make them calls in stage E, each
   primitive a trusted declaration with a `needs` proposition
   (recommended); or add a primitive form to chapter 13 by RFC.

4. **`drop`.** `Stmt::Drop` is its own form (74 litmus programs).
   `core.syntax.none` says the core has no implicit drop; an explicit one
   is a call to the `Drop` member. Options: lower it to that call in stage
   E (recommended); or keep the form and add it to the chapter by RFC.

5. **A field of a borrowed permission record.** `DeedRecordStep` has
   `borrow`, `borrowMut` and `borrowAs`: one deed field of a record is
   lent. For a record that is a local, chapter 13 has this already: `&p`
   and `&mut p` lend a permission held in a place. For a `perm` record
   held as a permission variable (`borrowAs`), chapter 13 has `&k` for the
   whole variable, and the taking apart of a record is a step that
   consumes it; nothing lends one field of a permission variable. Options: taking a record apart by `&` or `&mut` is
   also a step, giving its fields at the same mode until the borrow ends
   (recommended; it needs a sentence in `core.check.step`, so a short
   RFC); or a borrowed record is never opened, and a library passes whole
   records only.

## What it blocks

Stages B to F. Stage A needs no answer and is in progress: the checker
runs over the proof kernel and the six deed rules are stated as steps
(`lean/Proverb/CoreSpec/Kernel.lean`, `Deeds.lean`,
`lean/CoreSpecKernelTests.lean`). Fourteen of the model's litmus generators
for deeds are rewritten in chapter 13 form (`DeedLitmus.lean`), and the
model's checker and the chapter 13 checker give the same verdict on all 122
programs.

## Log

### 2026-12-08, core-conformance step 2

Raised after reading `compiler/crates/core` and `compiler/crates/elab` for
step 2. Counts are from `lake env lean --run CoreCensus.lean` on the branch
of PR #126.
