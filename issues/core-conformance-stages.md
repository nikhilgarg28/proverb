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

6. **The shape of the one contract in the compiler (stage B).** Today
   `FnDecl` has `lparams`/`needs`/`needs_p`/`gives`/`gives_p` (untyped
   terms), `deed_contract` (kernel terms by de Bruijn index, with six
   separate lists for records passed whole: `shared_records`,
   `owned_records`, `mutable_records`, `post_record_domains`,
   `record_gives`, `record_result_indices`) and `typed_postcondition`.
   Proposed: the compiler's signature is the model's `CoreSpec.FnSig`,
   field for field:

   ```rust
   pub struct Contract {
       /// The generic logical group `y: A` (may appear in types).
       pub generic: Vec<(String, LogicalTy)>,
       /// The `needs` block, in order: a term's type or a permission with its mode.
       pub needs: Vec<Need>,            // { name, mode, ty: LogicalTy, after: Option<LogicalTy> }
       /// The `gives` block; types may mention parameters, `result`, `final x`.
       pub gives: Vec<(String, LogicalTy)>,
   }
   pub enum LogicalTy {
       /// A type or proposition of the kernel.
       Term(kernel::Term),
       /// `Name<T..>(t..)`: a deed, or a `perm` record, by its declaration.
       Perm { name: String, types: Vec<Ty>, indices: Vec<kernel::Term> },
   }
   ```

   A whole `perm` record passed by value, `&` or `&mut` is one `needs`
   entry of a `Perm` type with that mode, so the six record lists go. A
   logical variable is written by name and the kernel adapter binds the
   telescope where a term is checked, as `CoreSpec.Kernel` does. Options:
   this shape (recommended); or keep de Bruijn telescopes in the stored
   form and name variables only in diagnostics.

7. **What the compiler's core is compared with.** `xtask` compares the
   compiler's checker with the model's old checker (`Proverb.Check`) on
   `litmus-core/*.json`, in the old syntax. Options:

   - (a) From stage B on, the compiler's core is compared with
     `CoreSpec.Kernel`. The export gains the chapter 13 form (one JSON
     shape for `CoreSpec.Syntax`), a generator moves to it when its stage
     lands, and the old model's forms are deleted as their last generator
     moves. One refactor of the compiler per stage, none of the old model
     (recommended).
   - (b) Refactor the old model (`Proverb.Syntax`, `Check.lean`) in step
     with the compiler at every stage and retire `CoreSpec`'s separate
     syntax at the end. Two refactors per stage, but one model at every
     moment.

8. **How the compiler's core moves to chapter 13.** With question 7
   decided, the compiler's core is compared with `CoreSpec.Kernel` on
   `litmus-chapter13/`, which `compiler/crates/core/src/chapter13.rs`
   already reads. Options:

   - (a) A second checker in `compiler/crates/core`, a port of
     `CoreSpec.Exec` over the Rust proof kernel, one function per relation,
     on the `chapter13` types. It is compared with the model from its first
     commit. Elaboration then emits the chapter 13 form one stage at a time
     (deeds first, then holes, contracts, joins), and the old checker, its
     syntax and its search are deleted when nothing emits them. The
     signature is `chapter13::FnSig`, which answers question 6 (recommended).
   - (b) Refactor `check.rs` and `syntax.rs` in place, stage by stage, and
     export the old syntax from the model until the end.

   (a) keeps two checkers in the crate for a while; (b) keeps the old
   syntax, with its three contract forms, until the last stage.

## What it blocks

Stages B to F. Stage A needs no answer and is in progress: the checker
runs over the proof kernel and the six deed rules are stated as steps
(`lean/Proverb/CoreSpec/Kernel.lean`, `Deeds.lean`,
`lean/CoreSpecKernelTests.lean`). Fourteen of the model's litmus generators
for deeds are rewritten in chapter 13 form (`DeedLitmus.lean`), and the
model's checker and the chapter 13 checker give the same verdict on all 122
programs.

Stage B has begun on the route of question 8 (a): `compiler/crates/core/src/chapter13/`
holds a port of `CoreSpec.Exec` over the Rust proof kernel, and it gives the
model's verdict and message on all 153 programs of `litmus-chapter13/` (the
122 deed programs and the 31 of `CoreSpec.KernelLitmus`).

## Log

### 2026-12-08, core-conformance step 2

Raised after reading `compiler/crates/core` and `compiler/crates/elab` for
step 2. Counts are from `lake env lean --run CoreCensus.lean` on the branch
of PR #126.

### 2026-12-08, core-conformance stage B

Questions 6 and 7 added after reading `compiler/crates/core/src/syntax.rs`
(`FnDecl`, `DeedContract`) for stage B. Stage A converted fourteen deed
generators; the rest wait on question 5 or on stages D to F.

### 2026-12-08, question 8

Question 7 decided by the owner: compare with `CoreSpec.Kernel`. The model
exports `litmus-chapter13/` and the compiler reads it. Question 8 added.

### 2026-12-09, question 8 decided

The owner chose 8 (a): a second checker, a port of `CoreSpec.Exec`, beside
the old one. By the text of 8 (a), the signature is `chapter13::FnSig`, which
settles question 6 on the shape recommended there. The port is
`compiler/crates/core/src/chapter13/{kernel,context,check}.rs`; its test
requires the model's verdict and exact message on every program of
`litmus-chapter13/`, and with `L |- t : A` made to accept everything, 20
of them disagree. The 31 programs of `lean/CoreSpecKernelTests.lean` moved
to `CoreSpec.KernelLitmus` and are exported too.

### 2026-12-09, questions 1 to 5 decided

The owner took every recommendation. Question 1: stages A to F in that
order, with stage C lowering the deed primitives to calls of erased
functions (RFC 0023) in place of `step`. Question 2: (a), a certificate
expanded to a kernel term, after a design record and a spike that
measures term size and checking time. Question 3: primitive operations
become calls of trusted declarations whose `needs` states the
precondition. Question 4: an explicit `drop` lowers to a call of the
`Drop` member. Question 5: a `perm` record declares erased functions that
open it by `&` and by `&mut`, giving its fields at that mode until the
borrow ends; their exact signatures are drafted with stage C and added to
RFC 0023's `fn.erase.generated` for the owner's review.

### 2026-12-09, the owner's direction: an end-to-end subset first

The owner wants a subset of the language to work end to end (parsing,
resolution, type checking, elaboration, a nearly complete core, erasure,
codegen) before the language grows; after that, each change to the
language is a vertical slice through every layer. Decided with it:
closures leave the core and are structs of their captures with an
implementation of `Fn` (an RFC for the owner's review), which needs trait
member calls in the core; `str` stays in the core; enums, pointers and
place tuples are added to the core now; `Seq` stays out of the core and
out of type resolution, as an ordinary `std` type; the specification gets
a grammar chapter and the parser is made to match it (`?`, try blocks and
`cfg` follow their RFCs); type checking gains `Ptr`, structs with proof or
permission fields, and recursive logical enums.

Revised order: C (erased functions, done) → C2, the core completed (enums
and pointers done; place tuples and closures-as-structs by RFC; trait
member calls) → the old stages D to F as elaboration only, emitting the
chapter 13 core and deleting the old one, with erasure's lowering ported →
the type-checking gaps → the grammar chapter and parser conformance.

### 2026-12-09, the subset's match forms and tuple structs

The owner put every match form in the end-to-end subset except binding a
value while testing it (Rust's `n @ pat`), whose spelling clashes with
proof patterns: [match-binding-spelling](match-binding-spelling.md). In the
subset: literals, `_`, bindings, nested destructuring of tuples, structs,
enums and slices with rest patterns, or-patterns, ranges, guards, `if let`,
`let .. else` and `while let`. The core needs no new form; one match
compiler in elaboration builds a decision tree, carries each test's fact
into its arm, and checks exhaustiveness. Tuple structs `struct P(u16, bool);`
are in the subset too, by a short RFC: every field type is allowed, and no
field's type mentions another field.
