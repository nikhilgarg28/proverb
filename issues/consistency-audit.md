# Consistency audit: decisions, principles, spec and Lean

- **Kind:** decision
- **Status:** open
- **Blocks:** accepting RFC 0079 and landing PR #242's legacy deletion, where the rows below touch them
- **Rules:** `ops.loop.gives`, `elab.untrusted`, `logic.hole`, `logic.hole.linear`, `core.check.call.part`, `core.check.replace`, `core.check.join`, `core.check.step`, `mod.vis`, `trust.import.types`
- **Audited:** `main` at `9c9c8afd`, and PR #242 (`codex/incremental-pipeline`) at `2dbde71`. Line numbers for `lean/` and `compiler/` are on PR #242's commit unless a line says otherwise.
- **Sources:** `spec/`, `design/` and `design/rfcs/` (accepted and proposed), `issues/` (including `m1-owner-decisions.md`, `chapter13-migration-expectations.md`, `retire-pre-chapter13.md` and `subset-build-decisions.md`), RFC 0074 and RFC 0079 (PR #255), the owner's decisions logged with timestamps in the project's working notes from 2026-12-08 to 2026-12-16, and the open RFC pull requests.

This record has four parts:

1. **Ranked conflicts.** One list to settle in one sitting, with the most important first. Each row gives where the conflict is, what conflicts, the principle at stake and a suggested resolution.
2. **Decision register.** Every owner decision found, from the first design to today, as one table. Each row gives the rule, what it affects, its source, the principle it serves and where (if anywhere) the repository records it.
3. **Decisions not in the repository.** Accepted or decided records that exist only in pull requests or in thread notes.
4. **Spec and Lean, both directions,** by area: semantics in the Lean model that no rule states, rules that the Lean model does not follow, and behaviour of the Rust compiler on PR #242 that neither states. Part 1 draws its highest-impact rows from here.

## The principles checked against

These are the owner's standing rules, as stated in AGENTS.md and in his decisions. The ids are used throughout.

| Id | Principle | Source |
|---|---|---|
| P1 | The language is self-consistent, and every implicit fact or proof can be named (captured) by the user. | Owner, 2026-12-09 |
| P2 | No per-case patches or hacks; general rules only. Meaning never comes from a name or spelling; std is tied to the compiler by language items. | Owner, 2026-12-08; RFC 0018 (2026-12-09) |
| P3 | Knowledge goes to proof search (built-in facts) before elaboration or Core. Elaboration does search and hole filling, the Core checker only checks, and no costly analysis runs twice. | Owner, 2026-12-09 12:21Z and 2026-12-12 06:34Z |
| P4 | The Lean model is the oracle: one model per rule, kept simple, with no performance work. Every stage has a Lean model and an independent differential test. | Owner, 2026-12-09 and 2026-12-12 05:30Z |
| P5 | Compile time is as low as possible. | AGENTS.md; owner, 2026-12-09 22:29Z |
| P6 | Explicit over implicit, library over language feature; derives only through macros; library functions have kernel-checked bodies; no new trust without an accepted record. | AGENTS.md rules 5 and "Writing"; owner, 2026-12-09 and 2026-12-10 07:44Z |
| P7 | Diagnostics use only names the programmer wrote, and never leak internal terms. | AGENTS.md "Diagnostics"; owner, 2026-12-09 |
| P8 | Proverb works on any hardware where Rust runs; no argument from a small set of targets. | Owner, 2026-12-12 09:25Z |
| P9 | Only the owner decides what Proverb means, and a decision binds once it is recorded (spec text, an accepted RFC or a closed `decision` issue). | AGENTS.md rules 1 and 2 |
| P10 | `needs` and `gives` are sugar for a longer parameter and result list. The only extra requirement on an entry is that its type is `Fungible`; in every other regard the language treats it consistently with a parameter or result. The two are declared and called differently. | Owner, 2026-12-25 07:03Z |

---

## Part 1. Ranked conflicts

Ranks: **A** = soundness, or the same program means different things in different places that users or the oracle depend on. **B** = a decision contradicts another decision or a standing principle, with user-visible effect. **C** = a recorded decision or rule is missing, stale or contradicted only in text.

Each row ends with a pointer to the detailed entry in Part 4 where there is one (CORE-n, ELAB-n, FE-n, LEG-n, RUST-n).

### A. Soundness and meaning

**A1. Fields that a sibling's type depends on can be overwritten, and dependent snapshot products were just chosen.**
- Where: `lean/Proverb/CoreSpec/Kernel.lean:2724` and `:2756` (`dependedOn _ _ := False/false`), `compiler/crates/core/src/chapter13/kernel.rs:4102` (`depended_on` returns `false`), used by `check.rs:992` and `Exec.lean:201-208` to guard writes through parts and `replace`.
- Conflict: `core.check.call.part` and `core.check.replace` forbid writing a field that another field's type depends on. Both kernels stub the test to "never". Today no shape has dependent fields, so the stub is vacuous. On 2026-12-16 at 06:09Z and 06:54Z the owner chose dependent snapshot products, in which a field's type may name earlier fields (M1-305, Phase C). Once that lands, the stub lets `&mut h.x` or `replace` change `x` while a sibling keeps a proof about the old `x`.
- Principle: soundness; P4.
- Resolution: implement `dependedOn` from the new shape (field i is depended on if a later field's type mentions it) in Lean and then Rust, as part of M1-305, with a litmus reject. Block M1-305 from landing without it. (CORE-1)

**A2. Root permissions and opaque `held` entries count as `Copy` and plain inside a place type.**
- Where: `Kernel.lean:2432-2452` (`isCopyF`: `.logical (.perm ..) => false | .logical _ => true`) and `:2463-2483` (`isPlainF`). `KTy.root` and `KTy.held` fall into `.logical _`.
- Conflict: `core.ctx.own` and ch08 treat roots (`Abort`, `Heap`, `Globals`) as permissions, which are never copied. A struct declared `Copy` with such a field would copy a root permission. Whether elaboration can emit such a field was not checked.
- Principle: soundness.
- Resolution: make roots and `held` entries non-Copy and non-plain in both kernels, and add a Core litmus reject. (CORE-2)

**A3. Four different rules say what a loop exit exports.**
- Where:
  - spec ch40 (`ops.loop.gives`, RFC 0040, accepted) and the owner's rule of 2026-12-09 20:10Z ("drop unnamed post-loop `!C`", built as a88e29f4): nothing about the condition is known after the loop unless `gives` or `else` says so;
  - spec ch05 and the elaboration table in ch14 still state a breakless special case;
  - decision 11 (2026-12-15) and the compiler (M1-500..503): a lone normal exit exports `!C`, unnamed;
  - the Lean model (`lean/Proverb/ProofLoopCondition.lean`, `retain`) drops the export whenever any `break` exists, even one that knows `!C`;
  - the compiler gives breakless loops a `False` exit parameter (RUST-20), which is the kind of special case decision 11 forbids;
  - `litmus-packages/loop-exits/exit-fact-dropped.reject.json` now contradicts the compiler.
- Conflict: the same program is accepted by the compiler and rejected by the spec's own example. Decision 11 also contradicts P1, since the exported `!C` has no name, and the 2026-12-09 rule that loop names never leave the loop.
- Principle: P1, P9, P4.
- Resolution: choose one rule, then align ch05, ch14, ch40, the fixture and Lean. Recommended: decision 11's own fallback ("retain the December 9 rule") for the *unnamed* export, and make the exit fact nameable instead: in `while h: c gives(..)` the loop's `else` or `gives` is where `!c` is stated. If decision 11 stands as written, ch40 needs a rule that names the exported fact (for example, the join's common facts are capturable with `let k: @(P) = _;`, which ch14 must then state). (ELAB-1, RUST-20)

**A4. Hole filling runs inside the Core checker, and the spliced result is not checked again.**
- Where: `compiler/crates/core/src/chapter13/check.rs:291-447` and `:2372` (search-only mode), `fill.rs` `splice`; Lean `Exec.lean:61-126` and `:429-482` (`Oracle.holes/fill/solve`, `Gen.filling`).
- Conflict: P3 says elaboration fills holes and the checker only checks (2026-12-09 12:21Z), and the owner asked on 2026-12-12 05:27Z why search sees the kernel at all. On 2026-12-15 20:47Z he chose "the filling pass writes explicit parameters (Core and Lean unchanged)", but the filling pass lives in the Core checker's crate and mode. `fill.rs` rewrites join parameters and arguments after checking, so `elab.untrusted` ("whatever elaboration emits is checked") rests on an unchecked step. Every search proof is also kernel-checked twice (RUST-9).
- Principle: P3, soundness of the trust argument, P5.
- Resolution: either re-check the filled program once (cheap, restores the trust argument), or move filling to an elaboration pass that calls the kernel through its own handle, as the 2026-12-12 store decision intended. Write the choice into ch14 (`elab.untrusted`). (CORE-10, RUST-8, RUST-9)

**A5. Two executable Lean models of Core, and CI compares the compiler against the legacy one.**
- Where: `lean/Proverb/Check.lean`, `Syntax.lean`, `Dyn.lean`, `DeedSteps.lean`, `Fuzz.lean` (legacy) beside `lean/Proverb/CoreSpec/*`. `Export.lean:468,557-601` feeds `cargo xtask diff-core --fuzz 20000` (`.github/workflows/ci.yml:168`) against the old Rust checker `crates/core/src/check.rs`, and `erase::Checked::new` (`crates/erase/src/lib.rs:96`) still calls that checker. `lean/RULES.tsv` cites only legacy code for every `core.*` row.
- Conflict: P4 asks for one oracle. The two models disagree on loops (legacy checks a loop body twice to find what changes), joins (legacy intersects facts in Core, decision 6 puts that in elaboration), search (legacy proves facts by built-in search, against `core.syntax.none`) and lifetimes (legacy recognises `Alive` by the constant `"std::lifetime::exclusive stake"` and a reference by a field named `pointer`, which no longer matches std's `Ref`). `lean/LOG.md:1151-1203` says CoreSpec replaces Check.lean, but it has not.
- Principle: P4, P2.
- Resolution: retire the legacy Core model with the legacy compiler path in M1: move `diff-core` and the fuzz export to CoreSpec, rewrite `RULES.tsv` against CoreSpec, and keep only the standalone proofs (AuthSet, LifetimeCharter, SharedProjection). (LEG wiring summary, LEG-1 to LEG-6)

**A6. The Lean reference resolver uses the old visibility and module model.**
- Where: `lean/Reference/Resolve.lean:160-167,262-268` (`visOf`, `World.visible`), `Types.lean:325-331,461-466` (`visibleFrom`). Modules come from directories; `mod`, `spec mod` and `impl mod` are parsed but ignored.
- Conflict: `pub(crate)`, `pub(self)`, `pub(super)` and `pub(in ..)` all become fully public, and no modifier means file-private. Spec `mod.vis` (RFC 0006) says otherwise on every row, and the compiler (`crates/resolve/src/package.rs:153`) disagrees with the Lean model too. The orphan rule is checked per module, not per crate (`mod.coherence.orphan`). `lean-compare resolve` can therefore pass while both sides are wrong, or flag the compiler for being right.
- Principle: P4, P9.
- Resolution: connect `Organization/Modules.lean` (the RFC 0006 model that already exists) to Resolve and Types, then re-run `lean-compare resolve` and `types`. (FE-1, FE-2, FE-3)

**A7. Equivalence laws are never proved: a classifier decides them from source text, and std is exempt.**
- Where: `compiler/crates/types/src/founded.rs:249-430`, `:893`, `:952`.
- Conflict: `PartialEquiv` and `Equiv` laws are obligations that contracts rely on (decision 8 requires an explicit model relation "checked normally"). Here they are accepted if the relation's body matches a syntactic shape, and std impls skip the check. That is meaning from spelling (P2), and it is an unproved assumption that TRUST.md does not list (P6).
- Resolution: make each law a proof obligation on the impl (search, or a written proof), as decision 8 says, and delete the classifier. (RUST-13)

### B. Decisions that contradict each other or a principle

**B1. Derived relations: opaque, then see-through, against the seal rule and macros-only derives.**
- Where: owner decisions of 2026-12-15 19:05Z (derived relations follow the same visibility as handwritten ones, i.e. opaque) and 20:47Z (keep them see-through, keep `structural_comparison`, keyed by `expansion.written`). RFC 0063 (PR #191, decided 2026-12-12 08:2xZ, not merged): logic fns are sealed everywhere unless `open logic fn`, and `open` is a qualifier dictated by the trait. The external review of 2026-12-13 (finding F10, agreed) called "logic bodies visible without `unfold`" a bug. Code: `types/src/typed_out.rs:1246` (a fn counts as generated if it sits past the written text), `elab/src/from_typed.rs:485-496` (generated fns left transparent), `elab/src/from_typed/search.rs:874-903,2219` (search unfolds any head whose name ends in `::equiv`).
- Conflict: one class of logic fn (generated ones) gets a privilege no user-written fn can have, keyed on position and a name suffix. That contradicts P2, the seal rule, and the 2026-12-10 07:44Z decision that derives go through macros, whose output is ordinary code.
- Principle: P2, P6, P1.
- Resolution: have the derive emit `open logic fn` for the relation, so it is see-through by the same rule a user can write. That needs RFC 0063 accepted and its `open` build ported to main (today it exists only on the old branch `claude/rfc-0063-build`). Then delete `structural_comparison` and the `::equiv` rule. (RUST-2, ELAB-16)

**B2. `&R` in logic: snapshot, model or lending.**
- Where: Phase C call of 2026-12-16 02:11Z: an `&R` logic parameter is snapshot-only. That call was made by the coordinator under the owner's delegation, not by the owner. RFC 0002 (accepted 2026-12-14): "logic reads values as models, no snapshot constructors". Decision 4: "every runtime value can be observed in logic through its model", and `&self` reads the model implicitly. Spec ch05 `logic.capture`: a bare `x` is the model. RFC 0010 (shared reference model). The legacy model has `Validate-two` take `&Deed` as a borrow that keeps authority, and the 2026-12-06 decision makes `Fungible::same(a: &Self, b: &Self)` a permission step on an abstract `T`.
- Conflict: three readings of what a logic function sees through `&R`: the model (decision 4, RFC 0002, `logic.capture`), a snapshot (the 12-16 call), and a lent permission (Fungible, Validate-two). Nothing in the repository records the 12-16 call.
- Principle: P1, P9; "language self-consistent".
- Resolution: one rule, written in ch05: an `&R` logic parameter of a non-permission type is observed as its model (decision 4's wording), and a snapshot is taken only by `snap!`. For permission types, `&R` lends the permission for the call. Record it in RFC 0079 or a sibling RFC. (LEG-11)

**B3. RFC 0079 argues from a single target.**
- Where: RFC 0079 (PR #255, proposed) Design section: "`c_long` is `isize` because every supported target is Linux… `c_char` is `i8` because the one C toolchain is x86-64".
- Conflict: the owner's standing rule of 2026-12-12 09:25Z: Proverb works on any hardware where Rust runs, and agents never argue from a small set of targets. Decision 5 itself makes header validation target-specific.
- Principle: P8.
- Resolution: the C names in `std::ffi` are selected per target by configuration, as Rust's `core::ffi` does (`c_long` is 32-bit on Windows x64, `c_char` is unsigned on AArch64 Linux). Rewrite that paragraph before RFC 0079 is accepted.

**B4. How much proof search does: four positions.**
- Where:
  - spec `logic.hole` (ch05): a hole is filled by "exactly three things… nothing else";
  - owner, 2026-12-12 06:34Z (standing): prefer adding knowledge to search over elaboration or Core;
  - owner, 2026-12-13 17:34Z: keep search simple and fast; write proofs where std needs them (the `by_parts` step dropped);
  - owner, 2026-12-15 23:49Z (fd24ae): no search change, migrate the program;
  - code: `elab/src/from_typed/search.rs` `solve` (:1154) and `derive` (:2210) run about 35 procedures (congruence, `==>` introduction, value case splits, an order chain over prelude lemmas at depth 3, the generated `f.unfold` theorem, a payload rewrite at depth 4), `linear.rs:1138-1260` adds atom facts the spec does not list, `search.rs:973-1047` hard-codes `std::cmp::Ordering`, and the `pow(2,n)` rewrite unfolds library fns two layers deep.
- Conflict: the spec says search is three steps; the code does far more; the owner's guidance has swung between "push knowledge into search" and "keep search small". No rule says what search may contain, so each agent decides case by case (P2).
- Principle: P2, P3, P5, P9.
- Resolution: one RFC that lists search's procedures, each with its cap, as the normative contents of `logic.hole`, plus a test for adding a procedure (general over types, bounded, kernel-checked certificate, measured cost). Everything not on the list is removed or migrated. (RUST-1, 3-7, 19)

**B5. Implicit facts that cannot be named.**
- Where: decision 6 (common facts at joins), the M1-501 scoping rules (2026-12-15 21:12Z: a block's or arm's tail-expression facts go where its value goes), struct fields kept at joins (2026-12-16 06:08Z, `v.f === t`), scrutinee rebuild through arm facts (06:09Z), decision 11's lone-exit `!C`, `ops.try.fact`. Code names them `$common{id}.n` and `$end.*` (RUST-10, RUST-12).
- Conflict: P1 requires every implicit fact to be capturable. Most can be captured by `let k: @(P) = _;`, because a hole is filled from the facts in scope. Three kinds cannot, because the fact mentions a value with no source spelling: the snapshot of an operand like `f(x)?`, facts about unbound intermediate call results, and the `$common` join parameters. None of these rules is in the spec (there is no `elab.join.common`, though the code cites it), and Lean's join model (`ProofJoin.mergeCommon`, `lean/Proverb/ProofJoin.lean:291-296`) matches facts by origin, so it rejects decision 6's own examples 58167b and 787ff3.
- Principle: P1, P4, P9.
- Resolution: write ch14 rules for every implicit fact source, each with its capture form. Do not export a fact that mentions a value the user cannot name. Model decision 6 in Lean by structural equality (as decided), not by origin. (ELAB-3, ELAB-4, ELAB-6, RUST-10, RUST-12)

**B6. Core keeps growing, against "smallest Core" and "search before Core".**
- Where: the 2026-12-08 audit found 70 Core statement forms against about 30 in ch13. The owner's priority of 2026-12-13 is "smallest Core, then fewest trusted functions". Since then Core has gained: content-defined join variables (`join J[x -> v := t]`, 2026-12-15 23:05Z), pinned permissions kept across jumps (M1-613), dependent snapshot products with a proof flag on declarations (2026-12-16), a `cases` term for writes through enum payloads (M1-202), `clear p`, tuples of places, erased functions instead of `step`, and many primitive result values. Each was decided or built "Lean first" but none is in ch13 (CORE-3..9, CORE-12).
- Conflict: P3 says knowledge goes to search first. Several of these could be elaboration or search (content-at-join could be a search fact over the existing join parameters). Each was chosen on its own card, so the total was never weighed.
- Principle: P3, P6, P9.
- Resolution: one Core RFC that lists every Core form added since ch13 was written (the list in Part 4, Core), with the reason it must be in Core and not in search, and amends ch13. Withdraw those that search could carry.

**B7. Meaning from names is still widespread.**
- Where (new path and the Lean reference; the legacy path is being deleted):
  - Rust: `::equiv` suffix in search; `std::cmp::Ordering.model.rec` in search; `std::lifetime::begin_shared`, `end_shared`, `read`, `Alive`, `Ref` by path in elab and erase; the `Model` path, root permissions, the associated type `"M"`, and `ModelOf`/`False`/`True` in the provisional names table; derive arguments matched by spelling; tuple comparison arity 12 hard-coded in the type checker.
  - Lean reference: `Drop` by the path `marker/drop.prvb` plus its name (`GenericQueries.lean:284`); the iterator protocol by directory and trait name (`Check.lean:2591`); root permissions as `.adt "Abort"` (so the `implicitTy` check at `Check.lean:4802` is always false); name lists in Resolve (`builtinType`, `logicalType`, `argumentSpaces`); `Foreign.bound` compares bound text with `"Discard"` and `"Logical"`; "planned" std names injected by the harness.
  - Legacy Lean interpreter: `Dyn.lean:328-351` runs trusted functions by name prefix (`lend`, `Ref.deref`, `Lending.enter`).
- Conflict: P2, and the language-item mechanism of RFC 0018, which the owner accepted on 2026-12-09 but which is not in the repository (`mod.std.lang` cites it).
- Principle: P2, P9.
- Resolution: land RFC 0018's text, then give each of these a language item, one list per crate, with a CI check that no new string match on a std path is added outside the language-item table. (RUST-2, 3, 14-17; FE-6, FE-9, FE-10; LEG-9)

**B8. Unfolding: a term, a statement, or neither.**
- Where: RFC 0008 (proposed, never accepted) introduced `unfold!`. RFC 0046 (accepted 2026-12-10) made `unfold!(f(x))` a term for one layer of the body. On 2026-12-12 the owner proposed removing the term (card in the audit thread), then about 10:00Z revised RFC 0063: `unfold E;` is sugar for `rewrite E => unfold!(E);`, which keeps the term. Earlier, 2026-12-11 16:38Z, `unfold!` became the generated `f.open` fn. The PR #242 review of 2026-12-15 found a hole filled through an in-scope unfold equation after stated openings had been dropped. The Lean reference has two independent unfold-access oracles (`Reference/Unfolding.lean` and `Check.unfoldAccess`), and `unfoldAccess` (`Check.lean:4469-4498`) allows an `unfold!` silently when no implementation is found and picks an implementation by outer type constructor only.
- Conflict: an accepted RFC (0046) amends a proposed one (0008); the owner has since leaned both ways; the code follows a third reading.
- Principle: P9, P4.
- Resolution: settle RFC 0063 and RFC 0008 together, with 0046 folded in: one rule for what opens a body (the qualifier `open`, `unfold E;`, or the term), one Lean oracle for access. (ELAB-14, ELAB-15)

**B9. Library functions must have checked bodies, but trusted bodyless functions keep appearing.**
- Where: owner, 2026-12-09: library functions have kernel-checked bodies, and "no binding std fns to prelude definitions". AGENTS.md rule 5: no new trust without an accepted record naming it in TRUST.md. Yet `Deed::cast` is trusted (std, `CoreSpec/Deeds.lean:198`, M1-302; the owner chose it for `perm.index-eq`), and TRUST.md's `trusted.deeds`, `perm.rules` and `mod.std.trusted` list six deed rules, not cast. `lend`, `begin_shared`, `end_shared` and `read` are trusted bodyless accessors (owner, 2026-12-13, Scope decisions). The search and the kernel compute `Nat.div`/`Nat.mod` natively on numerals (trusted computation; the native Nat numeral operations are the trusted set by the owner's 2026-12-10 decision, but TRUST.md does not say so). `FUEL = 64` sits in the trusted kernel (`core/src/chapter13/kernel.rs:840`).
- Conflict: P6 and rule 5. Several of these could have checked bodies (cast follows from equality rewriting).
- Resolution: a TRUST.md amendment listing each trusted function and native computation that exists today, through an RFC; give `Deed::cast` a checked body if the kernel can state it. (LEG-7, CORE-15, RUST-19)

**B10. Decision 4's rule has exceptions the decision did not state.**
- Where: decision 4 ("write `ModelOf<T>` for a runtime type parameter in a logical signature… reject bare runtime `T` even with `T: Copy`"). Owner, 2026-12-15 17:29Z: reading A (uniform), plus `&T` parameters allowed. The by-value `self` receiver is treated like `&self` (a coordinator recommendation; the owner did not object). Lean `Check.lean:5047-5082` exempts `&T` parameters and receivers, and its walk stops at runtime ADTs, so `x: Option<T>` passes while `x: (T, u8)` is rejected. RFC 0079 lists, as unresolved, whether `T: Logical` alone suffices for a by-value parameter without `Copy`, and the compiler still needs `Copy` (M1-44, M1-125).
- Conflict: "uniform" with three exceptions, one of them (ADT arguments) unintended.
- Principle: P2, P9.
- Resolution: state the rule once in ch05 (`logic.fn.model`) over the type's structure, so `Option<T>` and `(T, u8)` are treated alike; record the `&T` and `self` readings in RFC 0079; decide the `Logical`-without-`Copy` question in the same sitting. (FE-5)

**B11. Generic defaults: decided order differs from the Lean reference, and the RFC never landed.**
- Where: decision 2 (2026-12-15): infer what the call determines, then fill defaulted parameters. `lean/Reference/Check.lean:679-694` applies defaults to parameters mentioned in `needs`/`gives` before inference. RFC 0027 (generic parameter defaults) is not in the repository, though ch30's header calls it accepted; the five rule ids `gen.param.default.*` exist only in Lean.
- Principle: P9, P4.
- Resolution: land RFC 0027 with decision 2's order, and fix the Lean order. (FE-4)

**B12. `while true {}`: finishes or never exits.**
- Where: ch40 treats the code after `while true { }` without a `break` as unreachable. Decision 7 and RFC 0079 ("nothing is constant folded, so `while true { }` can finish") and the Lean reference say it finishes.
- Principle: P9, P1.
- Resolution: amend ch40 in RFC 0079 to match decision 7, and state that `loop { }` (not `while true`) is the form that never finishes. (ELAB-7)

**B13. Impl termination has three definitions.**
- Where: ch17 (size-change), ch44 (form-based, RFC 0044, accepted 2026-12-09 23:59Z, which removed size-change), and `lean/Proverb/Check.lean` (size-change). The reference adds a depth cap (`Founded.holds` gives up after 257 levels), and P0247 is implemented twice. Decision 3's cycles are caught only by Core, as P0900, which is the "compiler bug" code (FE-14, FE-16).
- Principle: P4, P7, P9.
- Resolution: delete the size-change text from ch17 and the legacy model; catch decision 3's cycles in the frontend with their own code.

**B14. Fixed tuple arity is written in std by decision, but hard-coded in the checkers.**
- Where: owner, 2026-12-12 07:05Z, and RFC 0064 (accepted): tuple comparison impls are written in std for a fixed arity range, with no generation. `compiler/crates/types` hard-codes arity 12 (RUST-17), and the Lean reference hard-codes comparisons on tuples, arrays, slices, pointers and `str` (FE-13), against `gen.std.tuple-impl`.
- Principle: P2, P6.
- Resolution: find the impls in std like any other; delete the hard-coded cases.

**B15. Every stage has a Lean model, except the ones added in M1.**
- Where: owner, 2026-12-09: every stage gets a full Lean model and an independent differential test. Decision 6 and 11 fact discovery exists only in Rust (ledger M1-500 says so; `Reference/Check.lean` computes no facts). The Lean resolver and typer take the compiler's syntax after `cfg` selection and derive expansion, so those stages have no independent check (FE-15). RFC 0031's recursive-type check (P0239) is enforced by the compiler but not modelled (FE-7). `linear` exists only in Rust (CORE-10).
- Principle: P4.
- Resolution: list the unmodelled stages in `lean/LOG.md` and schedule each, starting with join facts (decision 6) since it decides acceptance.

**B16. Primitive result naming pushes `linear` past its cap, and a test was split to fit.**
- Where: `core.ctx` (RFC 0074 row: results named SSA-style, owner 2026-12-11 04:32Z) and `logic.hole.linear.facts` (at most 32 facts and 32 atoms). Commit 090d43dc (M1-136) split a test into two functions to stay under the cap. The 2026-12-16 note on `integer_operations` (a chain of five compound operations then `<<=` fails P0312 even after `assert(a == 42)`) may be the same cause.
- Principle: P2 (a per-case workaround), P1 (a user cannot predict the cap).
- Resolution: count defined variables as substitutions, not facts, in the cap (state it in RFC 0047's rule), and restore the test.

**B17. Two "preludes" with one name.**
- Where: decision 10 keeps the *source* prelude unchanged (`pow2` needs `use std::logical::pow2;`). The owner's 2026-12-12 decisions put `pow2`, the logical twins and `Nat.div`/`Nat.mod` in the *Core* prelude (RFC 0065). The kernel prelude's contents are specified nowhere (CORE-15).
- Principle: P9 (documentation), P1 (users read "prelude" one way).
- Resolution: name them differently in the spec (for example "the kernel prelude"), and give the kernel prelude a section in ch13 listing its declarations.

**B18. Delegated calls recorded as owner decisions.**
- Where: several calls were made by the coordinator or an agent "under delegation" or "my rec, no objection" and then built as decided: `&R` snapshot-only (B2), by-value `self` like `&self` (B10), `c8811d`, `30f34a` and `9b83fb` as chapter13-only, unnamed permissions lent like temporaries (M1-137), `0d1d08`/`1cdf3e`/`aa1480` chapter13-only. The 2026-12-09 09:24Z standing rule lets agents proceed on reversible questions and log them for review.
- Conflict: AGENTS.md rule 1: only the owner decides; a decision closes only when the owner decides. These calls are logged in thread notes, not in a `decision` issue the owner can close.
- Principle: P9.
- Resolution: one `decision` issue listing every provisional call still standing (this list), for a single confirmation pass.

### C. Recorded text that is missing or stale

**C1. Accepted or decided records that are not in the repository.** See Part 3. The most consequential: RFC 0018 (language items), RFC 0063 (seal rule), RFC 0066 (`Some`), RFC 0062 (fn pointers), RFC 0002 (try blocks, accepted 2026-12-14, PR #249 open), RFC 0023 (erased functions, which replaced `step` in Lean), RFC 0024 (tuples of places), RFC 0027 (generic defaults), RFC 0032 (`clear`), RFC 0037 (operator traits), RFC 0072 (impls on structural models, PR closed unmerged), and RFC 0079 covering only decisions 1, 4, 5, 7 and 9 of twelve.

**C2. Ch13 still specifies `step`; Lean uses erased functions.** `core.check.step` and `core.sound.kernel` are as before; Lean's `FnSig.erased`, `Stmt.erasedCall` and `Rules.lean:596-676` replace them, citing RFC 0023, which is not in the repository. (CORE-3)

**C3. Owner readings of 2026-12-09 never written into ch13.** `issues/core-relations-readings.md:161-174`: reading 2 (`val` removed from `case M p`), reading 6 (a permission passed by `&mut` can come back at another type), reading 14 and two wording points were "to go in a spec PR of their own". Readings 5 and 15 (lent permissions keep their snapshot at the `join`; holds at each jump equal those at the `join`) are in Lean only. (CORE-5, CORE-9, CORE-16)

**C4. Built-in forms outside the closed list.** The parser accepts `decide!`, `matches!` and `assume!`, none of which is in `builtin.syntax` (ch20). (FE-19)

**C5. Ch31 still writes `*x` in borrowed-pattern examples**, against decision 9. RFC 0079 rewrites them; until it lands, ch31 contradicts decision 9. (FE-8)

**C6. Tuple structs are modelled and built, with no accepted RFC.** RFC 0025 was never accepted (the 2026-12-11 notes list it as still awaiting the owner), but `types.struct.tuple.*` is cited and enforced, and `types.struct` says structs have named fields. (FE-12)

**C7. Stale "accepted, not built" lines in the spec README** for chapters that are now partly or fully built (ch40, ch41, ch31, ch32, ch57), and chapter files still named `NN-proposed-*` for accepted RFCs. (FE-22)

**C8. `linear`'s limits differ in three places.** Spec: 32 facts, 32 atoms, 3 splits. Rust new path: as specified plus a 512-bit coefficient cap and extra atom facts. Legacy Rust and Lean: 256 rows, 16 splits. (RUST-5, RUST-7, RUST-21; LEG-8)

**C9. The word `open` has two meanings.** Ch23 and ch25 use `open` for opening a trait value; RFC 0063 makes `open` a qualifier on logic fns. (ELAB-16)

---

## How decisions should be made from now on

The owner asked for this alongside the audit. The pattern behind most rows above is a decision made on its own card, built at once, and never written into the spec. Three changes would stop new rows:

1. **One written proposal per topic, not single cards.** An agent with several related questions writes one short proposal that states each question, the options, the recommendation, and what each option implies for the principles above and for decisions already made (citing the register in Part 2).
2. **Legacy parity never needs a decision.** If recovering a legacy test would need a new design decision, migrate the test and log it in the ledger. A card is only for a real gap in the current rules. The owner approved this on 2026-12-16 at 07:42Z.
3. **A decision is recorded where it binds before it is built.** Every decision ends as spec text, an RFC row or a closed `decision` issue in the same pull request as its build, or in a design pull request that the build names. Provisional calls by agents go into one standing `decision` issue (B18) until confirmed.


---

## Part 2. Decision register

This table is the register as of 2026-12-16. It is now kept in [design/decision-register.md](../design/decision-register.md), which every pull request that acts on an owner decision updates (AGENTS.md rule 10); the copy here is not updated.

One row per decision. "In repo" says where the decision binds: **spec** (rule text), **RFC n** (accepted record), **issue** (closed decision issue), **PR n** (open or closed pull request only), or **notes** (only in thread notes, not in the repository). "Conflicts" points to Part 1.

The initial design's choices are recorded in `DECISIONS.md` (shape, ownership and places, logic, contracts, operations, generics, permissions and memory, trust, first-class references); they are summarised in rows D1-D3 and were checked against the rows below only where a later decision touches them.

### Foundations and accepted records

| Id | Date | Decision | Affects | Source | Serves | In repo | Conflicts |
|---|---|---|---|---|---|---|---|
| D1 | before 12-08 | Initial design: places, modes, deeds, the logic layer, trust | whole language | DECISIONS.md | — | spec | — |
| D2 | before 12-08 | RFCs 0004-0007, 0009, 0010 accepted (spellings, numerics, organisation, generic declarations, i128, shared reference models) | ch02-07, 16, 17 | RFC files | — | RFC | B2 (0010), A6 (0006) |
| D3 | before 12-08 | RFC 0008 (explicit unfolding) and RFC 0011 (local proof assumptions) proposed, never accepted; ch11/ch16/ch22 cite them | ch11, 16, 22 | RFC files | — | RFC (proposed) | B8, LEG-14 |
| D4 | 12-08 | Quality first; no hacks; general patterns, never per-case patches | all | notes | P2 | AGENTS.md (partly) | B7, B16 |
| D5 | 12-08 | Proofs at each exit; check std once as a package; Lean states Core rules as relations before code | ch13, Lean | notes | P4 | spec (ch13), LOG.md | A5 |
| D6 | 12-08 | RFC 0003 accepted (fungible contracts, roots, proved arithmetic); allocation F16: one container family, allocator at each call | ch18, mem | RFC 0003 | P6 | RFC; `mem.containers` still shows `VecIn` at that date | — |
| D7 | 12-08 | Charter/Asset/Deed/Stake vocabulary; `perm X(..)`; a perm is always logical | ch08 | RFC 0017 (accepted 12-13) | — | RFC | LEG-15 |
| D8 | 12-08 | Std items marked by a language attribute; attributes a closed table | std, resolve | RFC 0018 | P2 | **notes / PR only** | B7, C1 |
| D9 | 12-08 | RFC 0019 host roots (Abort, Heap, Globals, Stdio, Fs, …) proposed; all roots in prelude | ch11, ch18 | PR #115 | P6 | PR | — |
| D10 | 12-09 | Language subset end to end first; then every change as a vertical slice parser → Core; `str` in Core; `Seq` a plain std type | plan | notes | P4 | — | — |
| D11 | 12-09 | Every stage has a full Lean model and an independent differential test; no internal terms in errors (CI banned words); per-declaration parallelism | all | notes | P4, P7, P5 | AGENTS.md (partly) | B15 |
| D12 | 12-09 | RFCs 0028 (grammar), 0029 (patterns), 0035 (comparison chains), 0031 (recursive logical types), 0036 (proof slots), 0038 accepted | ch30, 31, 33, 36, 37, 13 | RFC files | — | RFC | FE-7 (0031 unmodelled) |
| D13 | 12-09 | Primitive operations take an explicit proof `(a+b) by h`, else search; `+` on non-primitives → `std::ops::Add` | ch06, 37 | RFC 0036; RFC 0037 | P1 | RFC 0036; **0037 notes only** ("tentatively accepted") | ELAB-11, C1 |
| D14 | 12-09 | Operator node is an explicit `Prim` | Core | notes | P6 | — | — |
| D15 | 12-09 | Agents proceed on their own recommendation for reversible questions and log them | process | notes | — | — | B18 |
| D16 | 12-09 | Elaboration does proof search and hole filling; the checker only checks; never run a costly analysis twice | elab, Core | notes | P3 | **notes only** | A4 |
| D17 | 12-09 | Type records (Swift-style) for drop glue | erase | notes | — | — | — |
| D18 | 12-09 | Array/slice model = std `List` via RFC 0031, no prelude List | Core | notes | — | superseded by D57 | — |
| D19 | 12-09 | Logic trait members = witness record (Core-only) | Core | notes | — | RFC 0074 `core.check.trait` | — |
| D20 | 12-09 | `Proof` class dropped; `Assurance` has `logic fn bound(p) -> Prop`; keep `@p` only | ch05 | notes | — | spec? not verified | — |
| D21 | 12-09 | `Drop` impl bounds equal the type's | Core | RFC 0074 | — | RFC | (front-end check missing) |
| D22 | 12-09 | Impls restate full trait signatures, contracts included | ch07 | notes; RFC 0041 | P1 | RFC 0041 | — |
| D23 | 12-09 | `==` faithful via `PartialEquiv`; custom `Model` impls honoured | ch07 | notes | P1 | spec (partly) | A7 |
| D24 | 12-09 | Library functions have kernel-checked bodies; no binding std fns to prelude definitions | std | notes | P6 | **notes only** | B9 |
| D25 | 12-09 | Logical-ness from `derive(Logical)`, not name lists; later move Nat/Int/Bool to std | ch02 | notes | P2 | — | FE-6 |
| D26 | 12-09 | RFC 0039 (`matches!`, named arms) accepted; naming forms "name before let"; a guarded arm's `h` proves `matches && G` | ch39 | RFC 0039 | P1 | RFC | ELAB-18 |
| D27 | 12-09 | **Every implicit proof or fact can be named by the user; the language is self-consistent** | all | notes | P1 | **notes only** (no spec principle) | A3, B5 |
| D28 | 12-09 18:03Z | No loop `invariant` construct; user proof bindings plus RFC 0040 `gives` | ch40 | notes | P6 | RFC 0040 | CORE-19 (`loop.invariant` cited in Lean) |
| D29 | 12-09 18:39Z | RFC 0040 (loop `gives`/`else`, in-place `for`) accepted | ch40 | RFC 0040 | P1 | RFC | A3 |
| D30 | 12-09 18:44Z | Built-in integer range `for` retired; always std `Range` iterator (RFC 0041) | ch41 | RFC 0041 | P6 | RFC | — |
| D31 | 12-09 19:06Z | Loop names (`h`, `st`) never in scope after the loop; facts leave only via `gives`/`else` | ch40 | notes; RFC 0040 | P1 | RFC 0040 | A3 |
| D32 | 12-09 | No `#[open]` attribute | ch22 | notes | — | — | (see D61) |
| D33 | 12-09 | Impls may restate contracts with their own logic fns unfolded (same contract); concrete callers see it | ch41 | RFC 0041 | P1 | RFC | — |
| D34 | 12-09 | Left side of `&&`, `||`, `==>` is a fact for the right side (RFC 0042); operand names visible only within the condition | ch42 | RFC 0042 | P1 | RFC | — |
| D35 | 12-09 20:10Z | **Drop the unnamed post-loop `!C`** (built a88e29f4) | ch40 | notes; a88e29f4 | P1 | spec ch40 (but ch05/ch14 still state a breakless case) | **A3** (decision 11 reverses it) |
| D36 | 12-09 20:10Z | Std lemma library for users; search and elaboration never use std lemmas; search's own facts built in, lemmas in the prelude | search | notes | P3 | **notes only** | B4 (M1-212 std `sym/trans/congr`) |
| D37 | 12-09 20:52Z | Built-in Nat `^`; `std::class` → `std::marker` | std | notes | — | — | superseded by D44 |
| D38 | 12-09 22:29Z | Syntactic (Paterson-style) impl termination; no size-change; no built-in exceptions | ch44 | RFC 0044 | P5, P2 | RFC (ch17 still size-change) | B13 |
| D39 | 12-10 | Nat `div`/`mod` have real match-based fuel definitions in both kernels; native numeral fast path is the trusted set; `%` carries `r < m` and `n = q*m + r` | Core prelude | notes | P6 | **notes only** (kernel prelude unspecified) | B9, B17, CORE-15 |
| D40 | 12-10 | No `**` operator (RFC 0043 withdrawn); std `pow` with recursive body | std | notes | P6 | — | — |
| D41 | 12-10 | Bounded omega-style `linear` procedure in search with caps; certificate checked by kernel (RFC 0047) | search | RFC 0047 | P3 | RFC | C8, B16 |
| D42 | 12-10 | Infinite-size check = declaration graph with projections; finite types (RFC 0045) | types | RFC 0045 | — | RFC | — |
| D43 | 12-10 | `unfold!(f(x))` is a term (one layer), usable in signatures (RFC 0046) | ch22 | RFC 0046 | P1 | RFC (amends unaccepted 0008) | **B8** |
| D44 | 12-10 04:53Z | `#[decreases]` recursion = fuel + generated equation | Core | notes | — | **notes only** | — |
| D45 | 12-10 06:00Z | `drop` may take `needs`; all collections generic on allocator from day 0 | ch03, mem | RFC 0049 (proposed) | — | PR #162 | — |
| D46 | 12-10 07:44Z | **Derives go through macros only**; `derive impl` retired once the macro spike shows per-field proofs check once; RFC 0044 rule 4 then goes | derive | notes | P6 | **notes only** | **B1**; decision 12 keeps token templates |
| D47 | 12-10 | RFC 0050 accepted: no globs; unused imports warn | ch16 | RFC 0050 | P5 | RFC | — |
| D48 | 12-10 | RFC 0051 module specs (`spec mod`/`impl mod`) accepted | ch51 | RFC 0051 | P5 | RFC | A6 (Lean ignores `mod`) |
| D49 | 12-10 | RFC 0052 static data accepted; macros: `macro fn`, `#[cfg_attr]`, derive only on types, wrap in place | macros | RFC 0052; RFC 0016 (proposed) | P6 | RFC 0052; 0016 PR #167 | — |
| D50 | 12-10 16:41Z | Std checked once at compiler build (rlib-style), never per user build | build | RFC 0074 `core.syntax.decls` | P5 | RFC | — |
| D51 | 12-10 | Trait values: RFCs 0012, 0053, 0022, 0057, 0059 accepted; one bound per trait sorted by declaration; Core carries hidden types | ch23, ch25 | RFC files | — | RFC | LEG-17 |
| D52 | 12-11 04:3xZ | Core names primitive results SSA-style | Core | RFC 0074 `core.ctx` | — | RFC | **B16** |
| D53 | 12-11 | `*n` on a `&`/`&mut` parameter stays an error | ch03 | notes | — | — | — |
| D54 | 12-11 | RFC 0058 const generics: no `const fn`, no arithmetic in types, proofs see the computed value; exact IEEE in constants | ch58 | PR #181 (draft) | — | PR | — |
| D55 | 12-11 08:16Z | Floats end to end (RFC 0060) | all | PR #187 | — | PR | CORE-17 (no float snapshot) |
| D56 | 12-11 16:38Z | `unfold!` = generated `f.open`; fn pointers at generics specialise in dev (RFC 0062) | ch22, dyn | RFC 0062 accepted 12-12 | — | **PR #189 open** | B8, C1 |
| D57 | 12-12 06:43Z | Logical twins of native types live in the Core prelude and are declared in std by language item; the compiler checks they are identical (reverses D18) | Core, std | RFC 0065 | P2 | RFC | B17 |
| D58 | 12-12 05:28Z | Term store passed as its own `&mut Store`; the kernel keeps only logic; lowering never sees a kernel | compiler | notes | P3 | — | A4 |
| D59 | 12-12 05:30Z | **Keep Lean simple, no performance work; it is the oracle** | Lean | notes | P4 | **notes only** | CORE-23 (TermStore in the oracle) |
| D60 | 12-12 06:34Z | **Prefer adding knowledge to search over elaboration or Core**; Core's `Lang.pow` removed, search fact `pow(2,n) = pow2(n)` | search | notes | P3 | **notes only** | **B4**, B6 |
| D61 | 12-12 08:2xZ | Logic fns sealed everywhere unless `open logic fn`; `open` a qualifier dictated by the trait; `unfold E;` = `rewrite E => unfold!(E);` (RFC 0063) | ch05, ch22 | PR #191 | P1, P5 | **PR only** | **B1, B8** |
| D62 | 12-12 07:05Z | Tuple comparison impls written in std for a fixed arity range; no per-build generation (RFC 0064) | std | RFC 0064 | P5, P6 | RFC | B14 |
| D63 | 12-12 07:16Z | Tie std to the compiler without elaboration knowing it (search or Core may) | elab | notes | P2, P3 | — | B7 |
| D64 | 12-12 09:25Z | **Proverb works on any hardware where Rust runs** | all | notes | P8 | **notes only** | **B3** |
| D65 | 12-12 17:2xZ | General Core in-place `replace` (RFC 0067) | Core | RFC 0067 | — | RFC | — |
| D66 | 12-12 18:55Z | Numerals are values of bounded integer snapshot types in range (RFC 0068) | ch02 | RFC 0068 | P1 | RFC | — |
| D67 | 12-12 19:18Z | Merges to main by squash or rebase only | process | notes | — | — | — |
| D68 | 12-12 20:18Z | Core `let` keeps its value | Core | notes | — | ch13? not verified | — |
| D69 | 12-12 23:31Z | No performance work until after merge; order: std, gate programs, merge | process | notes | — | — | — |
| D70 | 12-13 01:32Z | Entry kind (perm or logical) computed after substitution; unknown kinds opaque (RFC 0071) | Core | RFC 0071 | P2 | RFC | — |
| D71 | 12-13 02:25Z | Logical results allowed from any fn, bodies included (RFC 0077) | Core | notes | — | **not in repo** | C1 |
| D72 | 12-13 03:58Z | Impls on structural models (`ModelOf<Option<T>>`); `Maybe<T>` a separate logical type (RFC 0072) | ch07 | PR #223 closed unmerged | — | **notes only** | C1, FE-11 |
| D73 | 12-13 04:56Z | Derive macro results are `Impl<S>` and `Impl<S: Same>`; no `TraitImpl`, no gives form | macros | notes | P6 | — | — |
| D74 | 12-13 06:03Z, 09:20Z | Search splits cases on enum/struct values (outermost, ≤3 deep); dependent Core `cases` (RFC 0076) | search, Core | PR #234 | P3 | **PR only** | B4 |
| D75 | 12-13 06:28Z | Argument types pick the impl within one generic trait (RFC 0073) | ch07 | RFC 0073 | — | RFC | — |
| D76 | 12-13 07:4xZ | RFC 0074 ledger accepted, with L2 (by-value union select moves the payload) | Core | RFC 0074 | P9 | RFC | — |
| D77 | 12-13 | Scope: `lend` via trusted bodyless accessors; Core finds `Scope` by language item; smallest Core, then fewest trusted fns | ch32, Core | notes | P2, P6 | **notes only** | B6, B9 |
| D78 | 12-13 17:34Z | Std tuple `partial_cmp` impls carry written proofs; **search not extended**; keep search simple and fast | search, std | notes | P5 | **notes only** | **B4** |
| D79 | 12-13 23:45Z | RFC 0002 try blocks and `?` built together; char snapshot carries `n <= 0x10FFFF` (RFC 0078) | ch18, ch02 | RFC 0002 accepted 12-14 (PR #249 open); 0078 not in repo | — | **PR only** | C1 |
| D80 | 12-14 01:10Z | Try's view is `ModelOf<Self> -> ModelOf<Branch<..>>`; logic reads values as models, no snapshot constructors | ch18, ch05 | PR #249 | P1 | **PR only** | **B2** |
| D81 | 12-15 17:29Z | Decision 4 reading A (uniform); `&T` non-receiver params allowed; by-value `self` like `&self` | ch05 | RFC 0079 (partly) | P1 | PR #255 | **B10** |
| D82 | 12-15 19:05Z | Derived model relations opaque, like handwritten ones (drop `structural_comparison`) | derive, search | notes | P2 | — | superseded by D83 |
| D83 | 12-15 20:47Z | **Derived relations stay see-through**; `structural_comparison` kept, keyed by `expansion.written` | derive, search | notes | — | **notes only** | **B1** |
| D84 | 12-15 19:06Z | Generated impls in the same file's tree, own text buffer and origin table | diagnostics | notes | P7 | — | — |
| D85 | 12-15 19:06Z | `final!(p)` through a lent enum payload: a write at a payload becomes a `cases` on the value | Core | notes | — | **Lean only** | CORE-12 |
| D86 | 12-15 19:05Z | Decision 1: `decide!(n === 0)` in a logical `if` | ch05 | RFC 0079 | P6 | PR #255 | C4 (not in `builtin.syntax`) |
| D87 | 12-15 19:05Z | Decision 7: reject unreachable statements everywhere (P0255, `ops.reachable`) | ch06 | RFC 0079 | P1 | PR #255 | **B12** |
| D88 | 12-15 | Decision 2: generic defaults — infer first, then defaults, resolved in the frontend | ch07 | issue | — | issue (no rule; RFC 0027 absent) | **B11** |
| D89 | 12-15 | Decision 3: constructed receivers and termination; reject cycles; explain the call chain | ch44 | issue | P7 | issue | B13 |
| D90 | 12-15 | Decision 5: target-specific C header validation in `check`; header found beside the importing file, then the system path; prototypes compared by C type compatibility; C names are plain aliases in `std::ffi` | ch11 | issue; RFC 0079 | P8 | PR #255 | **B3** |
| D91 | 12-15 | Decision 6: common facts at joins by structural equality; filling pass writes explicit parameters | ch14 | issue | P3 | issue (no rule) | **B5**, A4 |
| D92 | 12-15 | Decision 8: explicit model relation for handwritten and derived `PartialEq` | ch07 | issue | P1 | issue | A7 |
| D93 | 12-15 | Decision 9: borrowed bindings use place syntax; `*` only for dereference | ch31 | RFC 0079 | — | PR #255 | C5 |
| D94 | 12-15 | Decision 10: source prelude unchanged; `use std::logical::pow2;` | ch16 | issue | — | issue | B17 |
| D95 | 12-15 | **Decision 11: a lone normal loop exit exports its negated condition**, else keep the 12-09 rule; never special-case breakless loops | ch40 | issue | — | issue (ch40 not amended) | **A3** |
| D96 | 12-15 | Decision 12: separate derive expansion from resolution; keep token templates selected by language item until library macros replace them; source diagnostics before legacy deletion | derive, diagnostics | issue | P7, P2 | issue | B1 |
| D97 | 12-15 20:47Z | Compound `while a && b` migrates to explicit `loop gives` + breaks (no lowering change) | ch40 | notes | — | **notes only** | ELAB-2 (ch40 promises `else` knows `!C`) |
| D98 | 12-15 21:12Z | Statement facts end with their block; tail-expression facts go where the value goes; join and exit facts scoped to the join's block | ch14 | notes | P1 | **notes only** | **B5** |
| D99 | 12-15 22:38Z, 23:04Z | Header lookup order; exact C type compatibility | ch11 | notes | P8 | RFC 0079 (partly) | B3 |
| D100 | 12-15 23:05Z | Core join variable defined by common content (`join J[x -> v := t]`) | Core | notes | — | **Lean only** | **B6**, CORE-4 |
| D101 | 12-15 23:49Z | fd24ae: migrate the program; no search change, no richer primitive fact | search | notes | P5 | — | B4 |
| D102 | 12-16 02:04Z | When a hold is live at a tail `if`/`match`, each arm ends its holds and returns | elab | notes | — | **notes only** | RUST-18 |
| D103 | 12-16 02:11Z | C names are plain aliases; "don't want more types added to our type system"; prefer rewriting tests over adding complexity | ch11, process | notes | P6 | — | — |
| D104 | 12-16 02:11Z | `&R` logic parameter = snapshot only (coordinator, under delegation) | ch05 | notes | — | **notes only** | **B2**, B18 |
| D105 | 12-16 | Logical index defaults after M1 (issue to file); `mut` on `needs`/`#` names (M1-137); unnamed permissions lent like temporaries (agent call) | ch04 | notes | — | **notes only** | B18 |
| D106 | 12-16 06:08Z, 06:09Z | Struct fields kept at joins (`v.f === t`); scrutinee rebuilt through arm facts | ch14 | notes | P3 | **notes only** | **B5** |
| D107 | 12-16 06:08Z | Map array fields in Core (M1-207) | Core | notes | — | **notes only** | B6 |
| D108 | 12-16 06:09Z, 06:54Z, 07:26Z | Dependent snapshot products in Core; shapes gain a proof form; a field's type may name earlier fields; proof-ness is a flag set by elaboration | Core | notes | — | **notes only** (WIP) | **A1**, B6 |
| D109 | 12-16 07:04Z | `sym`/`trans`/`congr`/`subst` are real std logic fns with kernel-checked bodies (M1-212) | std | notes | P6 | — | D36 (search must not use them) |
| D110 | 12-16 07:04Z | A proof argument sees the state at its position (M1-612); a pinned permission stays in L across jumps (M1-613) | elab, Core | notes | — | **Lean only** | CORE-5 |
| D111 | 12-16 07:33Z | A named proof is captured once where written (`logic.capture`) and stays valid after the value moves | ch05 | notes | P1 | **notes only** | — |
| D112 | 12-16 07:34Z | An unannotated proof-closure parameter takes its type from the goal's `forall` | ch05 | notes | — | **notes only** | ELAB-12 |
| D113 | 12-16 07:42Z | Legacy tests that would need a new decision are migrated and logged; cards only for real gaps, one proposal per topic | process | notes | P9 | — | — |

---

## Part 3. Decisions not in the repository

`design/rfcs/` on `main` holds RFCs 0002-0012, 0017, 0022, 0028-0031, 0033-0036, 0038-0042, 0044-0047, 0050-0053, 0055-0057, 0059, 0064, 0065, 0067, 0068, 0071, 0073 and 0074. These numbers were decided or built on, but are not there:

| RFC | Subject | State found | What depends on it |
|---|---|---|---|
| 0016 | Macros | proposed, PR #167 | derives (D46, D96), RFC 0066 |
| 0018 | Language items (`#[attr(Lang { item })]`) | accepted 12-09 per notes; no file | `mod.std.lang` cites it; every "by language item" decision (B7) |
| 0019 | Host roots | proposed, PR #115 | root permissions in ch11/ch18 |
| 0023 | Erased functions (replacing `step`) | cited by Lean; no file, no record of acceptance | C2, CORE-3 |
| 0024 | Closures and tuples of places | draft in project files; no file | accepted RFC 0030 (`using`) relies on `core.check.place-tuple` |
| 0025 | Tuple structs | never accepted; built and modelled | C6, FE-12 |
| 0027 | Generic parameter defaults | ch30's header says accepted; no file | decision 2, B11 |
| 0032 | `clear p` | built in Lean and Rust; no file | CORE-7 |
| 0037 | Operator traits | "tentatively accepted" 12-09; no file | `ops.trait.logic`, ELAB-11 |
| 0049 | Drop with a contract, borrowed permissions in two modes | proposed, PR #162 | D45 |
| 0058 | Const generics and constant evaluation | draft, PR #181 | D54 |
| 0060 | Floats | PR #187 | D55 |
| 0061 | Memory vocabulary | draft, PR #188 | `Ptr`, `Cell` |
| 0062 | Calls through fn pointers at generic types | accepted 12-12, PR #189 open | D56 |
| 0063 | Sealed logic fns, `open logic fn`, opaque props | decided 12-12, PR #191 open | B1, B8 |
| 0066 | `Some` types | accepted, PR #196 open | RFC 0016 |
| 0069 | Trait value binders with indexed and `Copy` bounds | PR #205 closed unmerged | D51 |
| 0070 | Inductive `prop` declarations | proposed, PR #208 | parked M1 inputs |
| 0072 | Impls on structural models | PR #223 closed unmerged | D72, FE-11 |
| 0075 | Records for `core.check.prim` and `core.ctx.own.cell` | no file | CORE-6 |
| 0076 | Proof by cases on a value; dependent `cases` | PR #234 open | D74 |
| 0077 | Logical results from fns with bodies | no file | D71 |
| 0078 | Char snapshot range, exact `c as T` | no file | D79 |
| 0079 | M1 owner decisions | proposed, PR #255; covers decisions 1, 4, 5, 7, 9 only | decisions 2, 3, 6, 8, 10, 11, 12 and the 12-16 Core changes have no rule text |

Owner rulings with no home in the repository at all (only in thread notes): D16, D24, D27, D36, D39, D44, D46, D59, D60, D64, D77, D78, D83, D97, D98, D100, D102, D104-D112. Each should land as spec text or an RFC row, or as a standing-principles section in AGENTS.md for D16, D27, D59, D60 and D64.


---

## Part 4. Spec and Lean, both directions, by area

Each area was read against the spec chapters and accepted RFCs that govern it. Entries are ordered by impact within each area. "Kind" says which direction: *lean-only semantics* (the model does something no rule states), *spec-not-followed* (the model contradicts a rule), *spec-not-modelled* (no model of a rule), or *decision conflict*.


### CORE: Core calculus: ch13 and the Core RFCs vs `lean/Proverb/CoreSpec`


Scope read: `spec/13-core.md` (whole), `spec/25-core-trait-values.md` (rule list), RFCs 0022, 0038, 0047, 0065, 0067, 0071, 0074;
`CoreSpec/{Syntax,Context,Rules,Exec,Kernel,Integers,Prim,Lists,Pointers,Layout,Run,TermStore}.lean` (Erase/IRRun/Deeds skimmed);
`lean/LOG.md` §"Chapter 13 as relations" and the trait-value sections; `issues/core-relations-readings.md`, `issues/core-conformance-stages.md`,
`issues/m1-owner-decisions.md`; git history of `lean/Proverb/CoreSpec` since 2026-12-12 (chapter 13 was last edited 2026-12-13, commit 0e3ef367).
Line numbers are at commit 2dbde71.

Ordered by impact.

---

#### CORE-1. Sibling-dependent fields can be written through a part: `dependedOn` is stubbed to "never"
- Kind: spec-not-followed (soundness)
- Where: `Kernel.lean:2723` (`dependedOn _ _ := False` in `decls`) and `:2756` (`dependedOn _ _ := false` in `oracle`); used only by `Exec.lean:201-208` (`through`), which guards `replace` (`Exec.lean:225-241`) and so every `writes` of a part (a `&mut` part argument, hold release, `replace`). The Rust port does the same (`compiler/crates/core/src/chapter13/kernel.rs:4102`, `fn depended_on(..) -> bool { false }`). Spec: `core.check.call.part` (13-core.md:516-530), `core.check.replace` (13-core.md:609-614, "the write is refused through a field that a sibling's type depends on"), `values.open.dependent`.
- What: The kernel instance does support fields whose types mention siblings (the field type is instantiated by `K.siblings t fs`, `Context.lean:365`, `Exec.lean:534`; `KernelLitmus.lean:2001` `dependentInit` builds `Holder { x: bool, check: @(x === x) }`). Since `dependedOn` is always false, `&mut h.x` (or `replace(&mut h.x, ..)`, or a `&mut` hold of `h.x` then `release`) passes `through` and rewrites `h`'s content to `t{x := v}`. A later read of `h.check` is then typed at the new `x` while it holds a proof about the old one. The spec says such a part is not passed so: the struct must be opened first, and `pack` checks the equalities again. Every test of dependent fields goes through `unpack`/`pack`, so none of them exercises this path.
- Principle at stake: spec authority; soundness (`core.sound.statement` 2)
- Suggested resolution: Implement `dependedOn T f` as "some sibling field type of `T` mentions `f`" in both kernels (a syntactic occurrence check on the declared field types). Add a litmus that rejects a `&mut` pass of a depended-on field.
- Impact: high

#### CORE-2. A root permission (and an opaque `held` entry) counts as Copy and plain inside a place type
- Kind: spec-not-followed (soundness risk)
- Where: `Kernel.lean:2432-2452` (`isCopyF`: `.logical (.perm ..) => false | .logical _ => true`) and `:2463-2483` (`isPlainF`, the same). `KTy.root` and `KTy.held` fall into `.logical _ => true`, but the logic counts them as permissions (`Kernel.lean:2254-2255`, `isPerm | .perm _ _ | .root _ | .held _ => true`). Spec: `core.ctx.own` (13-core.md:388-401): Copy is "a proof or logical value *other than a permission*", and a type is plain only if it "contains no permission".
- What: Suppose a struct is declared `Copy` (and plain) and has a field of type `Abort`, `Heap` or `Globals`. `Program.check` accepts it (`Kernel.lean:3343-3349` checks only the declared flags), `isCopy` is true, and `copy p` (`Exec.lean:578-583`) duplicates the root permission. `end` then discards a plain local that holds one. I verified this by reading the code. I did not check whether elaboration can emit such a field, but nothing in Core rejects it.
- Principle at stake: spec authority; soundness (`core.sound.statement` 4)
- Suggested resolution: In `isCopyF` and `isPlainF`, put `.logical A` with `K.isPerm A` on the false side (`.perm`, `.root`, `.held`, and a logical trait value body). Reject a `Copy` declaration over such a field. Mirror the change in Rust.
- Impact: high

#### CORE-3. Lean removed `step`; ch13 still has it, and the replacement rests on RFC 0023, which is not in the repo
- Kind: spec-not-followed / decision conflict
- Where: `Syntax.lean` has no `step` statement. `FnSig.erased` (`Syntax.lean:404-406`), `Stmt.erasedCall` (`Syntax.lean:445-450`), `Rules.lean:596-676` (`ErasedBody`, `ErasedSig`, `ErasedAcyclic`), `Exec.lean:1795-1838`, `Kernel.lean:3404-3420`. Cited ids `fn.erase`, `fn.erase.body`, `fn.erase.signature`, `fn.erase.generated`, `core.check.erase` exist in no spec or RFC. Spec: `core.syntax.steps` (13-core.md:93-99), the `step` form in `core.syntax.statements` (13-core.md:139), `core.check.step` (13-core.md:788-800), `core.sound.kernel` (13-core.md:1233-1238, "Permission steps are checked by `core.check.step`"). LOG.md:1407-1424; `issues/core-relations-readings.md:168-171` and `issues/core-conformance-stages.md:209-220` (the owner chose "erased functions (RFC 0023) in place of `step`" on 2026-12-09).
- What: The model's whole permission-step story is erased functions with bodies, checked acyclic, with a no-loop, no-abort, no-`enter` body discipline (`Exec.lean:1829-1839`). It adds the rule that a root permission is taken only by `&` (`Rules.lean:625-630`) and the rule that an erased function has no address (`Exec.lean:600`). None of this is in ch13. Ch13 still specifies `step` with "never unfolded", and `design/rfcs/` has no 0023. The model has replaced the normative text, and that text is not stated anywhere a reader of the spec would look.
- Principle at stake: spec authority; P1 (the erased-function rules are user-visible through `#[attr(Erase)]`)
- Suggested resolution: Land RFC 0023 in `design/rfcs/` with `fn.erase.*` and `core.check.erase` rule text, then revise `core.syntax.steps`, `core.check.step` and `core.sound.kernel` (or mark them superseded). Until then, flag the CoreSpec as ahead of the spec.
- Impact: high

#### CORE-4. Content-defined join variables `join J[x -> v := t]` are not in chapter 13
- Kind: lean-only semantics
- Where: `Syntax.lean:166-177` (`Listed.value`), `Rules.lean:223-237` (`Defines`, `ListedWhole`), `Rules.lean:281-286` (`Enters`: `t` typed at the join statement, the body gets `v : A := t`), `Exec.lean:841-850`, `:943-949`. Commit 8eb9ab5d (M1-503). Spec: `core.syntax.statements` (13-core.md:146-148, grammar `join J[x -> v, ..]`), `core.check.join` (13-core.md:747-770), `core.check.loop`.
- What: A listed place's join variable may be *defined* as a term. Each arrival must leave content that the kernel converts to that term, and the join body (and a loop body or exit) sees the variable as a defined `let`. This is a new checked form with a new obligation (convertibility at every arrival). It carries facts across merges, and it changes which programs are accepted (73c177 flips to accept). Ch13 gives listed places only fresh variables "about which nothing is known". The compiler fills the definition with a search in the Core crate (`chapter13/fill.rs`), which belongs to finding 11.
- Principle at stake: spec authority; P1 (the fact is real but has no surface name, so P1 needs elaboration to name it); P3
- Suggested resolution: Amend `core.syntax.statements`, `core.check.join` and `core.check.loop` with the `:= t` form: typed at the `join` statement, each arrival's content converts to `t`, and `v : A := t` holds in the body. Record M1-503 against an RFC row.
- Impact: high

#### CORE-5. Permissions across jumps: implicit loss of owned non-linear permissions, frozen lent permissions, frozen holds
- Kind: lean-only semantics (readings 5 and 15 decided by the owner but never written into ch13)
- Where: `Rules.lean:242-243` (`NoLinear`), `Rules.lean:256-264` (`Arrives`: `NoLinear K S2`, `S.holds = sig.base.holds`, `lentPerms S2 = lentPerms sig.base`). `Exec.lean:961-962` (`enters`: `perms := lentPerms base ++ <permission parameters>`). `Exec.lean:916` reports a linear permission left at a jump under `core.check.return`. Spec: `core.check.join` (13-core.md:747-770) and `core.check.loop` are silent about `L`. `core.check.hold.exit` (13-core.md:690-696) says the holds "must agree across the jumps", and a hold "may span a merge ... and is released on every path". `core.syntax.none` says "no implicit drop", and `core.ctx.own` says a permission moves between homes only by the listed transfers.
- What: (a) At a jump, every permission of the function's own that is not linear and not passed as a join parameter disappears: the join body's `L` holds only lent permissions and parameters. The core never says it drops anything, so an implicit drop of a (non-linear) deed happens at every merge. (b) A permission lent by the `needs` block must have the same snapshot at every jump as at the `join` statement (reading 5), so a `&mut`-lent permission updated in one branch cannot reach the merge. (c) The holds at each jump must equal those at the `join` statement (reading 15), which is stricter than "agree across the jumps". The compiler's elaboration now threads owned permissions as join parameters (commits 59819306, 3d9147a6), so the "kept perms" behaviour is in elaboration and not in Core.
- Principle at stake: spec authority; P6 (explicit over implicit: the implicit permission loss)
- Suggested resolution: Write into `core.check.join` the rule that `L` at the join body is the lent permissions plus the parameters, that a linear permission left at a jump rejects, and that a non-linear owned one is lost (or, better, require it to be passed or explicitly dropped). Also add the lent-snapshot and hold-equality conditions, or relax the model to match the current text.
- Impact: high

#### CORE-6. Lean defines result values for many primitive operations that ch13 says are fresh
- Kind: lean-only semantics
- Where: `Kernel.lean:569-946` (`primValue`), used by `Context.lean:358-361` (`resultTy`). Spec: `core.check.prim` (13-core.md:874-919, "The results of other operations are fresh variables for now"). RFC 0038:38-44 lists only part of these.
- What: Ch13 states values for comparisons, `bool` ops, proved/wrapping/overflowing unsigned `+ * <<` (and wrapping `-`), proved signed `/ % -x`, conversions, and the four bit counts. Lean also defines: proved unsigned `-`, `/`, `%` (`Nat.sub/div/mod` with `*_le` fits, `Kernel.lean:820-827`); proved signed `+ - * <<` (`Int.add/sub/mul`, `:830-842`); signed wrapping/overflowing `+ - * <<` (two's-complement wrap and overflow flag, `:896-916`); integer `& | ^` unsigned (`Nat.land/lor/xor`, `:761-766`) and signed (`Int.land/lor/xor`, `:880-886`); `>>` unsigned (`Nat.div x (pow2 n)`, `:768-776`) and signed (`Int.fdivNat`, `:887-893`); integer `!` (`Int.lnot` / `Nat.xor x (2^W-1)`, `:948-969`); `char` comparisons (`:918-927`); `char::from_u32` / code (`:684-693`). These facts reach the user's proofs, which is user-visible meaning, and some choose a definition: `>>` signed is floor division, and `!` unsigned is xor with all ones.
- Principle at stake: spec authority; P1
- Suggested resolution: Extend `core.check.prim` with each value, its prelude definition and its fit lemma (or move the list to a table), and delete "for now".
- Impact: medium-high

#### CORE-7. `clear p` is a statement with no rule and no RFC
- Kind: lean-only semantics
- Where: `Syntax.lean:351-352` (`Stmt.clear`, "RFC 0032"), `Exec.lean:1709-1715` (cites `core.check.clear`), `Rules.lean:618`, used by litmus (`KernelLitmus.lean:2005-2006`, `:2031-2047`). Spec: absent from `core.syntax.statements` (13-core.md:126-162). `design/rfcs/0032*` does not exist. Related to `core.syntax.none` ("no assignment to an initialized place") and `core.check.end`.
- What: `clear p` ends a plain (or moved-out) value at a local or a field path of one and leaves the place moved-out, so it can be assigned again. Ch13 has no other way to overwrite a plain field of a whole struct (`move` requires non-Copy, `end` takes only locals, and `drop` exists only for non-plain types), so this fills a real gap in the spec. But the gap and the fill are both unwritten.
- Principle at stake: spec authority
- Suggested resolution: Land RFC 0032 (or fold `clear` into RFC 0067's text) and add `core.check.clear` and the `clear` form to ch13, with its `core.dyn.steps` row (no-op).
- Impact: medium-high

#### CORE-8. Tuples of places: an argument form with no rule (`core.check.place-tuple`, RFC 0024 missing)
- Kind: lean-only semantics / spec-not-modelled
- Where: `Syntax.lean:209-214` (`Arg.shrs`, `Arg.muts`), `Exec.lean:668-690` (cites `core.check.place-tuple`). The `Syntax.lean:19-21` header still says the tuple of places "is not here". Spec: `core.syntax.places` (13-core.md:107, `(p, ..)` a tuple of places) has no checking rule. RFC 0030 (accepted, `design/rfcs/0030-using-blocks.md:6,75`) and `spec/32-proposed-using-blocks.md:9` depend on "RFC 0024 (`core.check.place-tuple`)", which is not in `design/rfcs/`.
- What: Lean models tuples of places only as `&(p, ..)` and `&mut (p, ..)` arguments, not as places. Ch13 lists `(p, ..)` as a place with "component modes" and no rule. An accepted RFC depends on rule text that does not exist.
- Principle at stake: spec authority
- Suggested resolution: Land RFC 0024 and write `core.check.place-tuple`. Either restrict ch13's `(p, ..)` to argument position, as Lean has it, or extend Lean. Fix the stale header comment.
- Impact: medium

#### CORE-9. A permission passed by `&mut` to a call can come back at another type
- Kind: spec-not-followed (owner-decided reading 6, never written into ch13)
- Where: `Syntax.lean:363-374` (`NeedsParam.after`), `Exec.lean:739-742`. Spec: `core.check.call` (13-core.md:494-496: "One passed by `&mut` is given a fresh snapshot afterwards", so the type is kept). `issues/core-relations-readings.md:168-169` ("comes back at the type the signature names ... (RFC 0023, E6)").
- What: A callee's signature may name a post-type for a `&mut` permission, and the caller's `L` then holds the permission at that type. This is a type-changing borrow, which ch13 does not allow for calls. Ch13 allows it only for steps ("a fresh variable of the type the step gives back"), and Lean no longer has steps.
- Principle at stake: spec authority
- Suggested resolution: Amend `core.check.call` and `core.syntax.functions` (the `gives` / `final` syntax for a post-type) under RFC 0023.
- Impact: medium

#### CORE-10. The Core checker fills holes and current values, and so runs twice; only step 1 of `logic.hole` is modelled
- Kind: decision conflict (P3) / spec-not-modelled
- Where: `Kernel.lean:76-84` (`KTm.hole`, `KTm.now`), `Exec.lean:61-74` (`Oracle.holes/fill/solve`), `:121-126` (`Gen.filling`), `:429-482` (`nowsHere`, `termHere`: "no fact in scope proves what the hole needs", rule `elab.hole`), `Kernel.lean:3132-3142` (`fillFn`, `Program.fill`: "elaboration writes these in before the program is checked"). `oracle.solve` (`Kernel.lean:2768-2771`) is "the newest fact in L of the wanted type". Spec: `core.syntax.none` (13-core.md:281: "no holes"), `elab.hole` (14-elaboration.md:109-112), `logic.hole.linear*` (05-logic.md:312-405).
- What: Holes are resolved by running the Core checker in a filling mode and then checking the filled program again. The Core checker therefore does search, and the costly symbolic execution runs twice. The compiler's Core crate also gathers the join-arrival facts of decisions 6 and 11 and the `:= t` join definitions inside the checker (`chapter13/fill.rs`, commits a2e4331f, 8eb9ab5d). The model implements only step 1 of `logic.hole`. `linear` (with its caps: 32 facts, 32 atoms, 3 splits, 256 rows), `logic.hole.length` and procedures have no Lean counterpart, so the Lean oracle cannot judge any program that needs them.
- Principle at stake: P3 (Core only checks; never run a costly analysis twice); P4 (the oracle must cover what it judges)
- Suggested resolution: Either state in ch14 that filling is a mode of the Core relation (and accept the cost), or move fill into the elaboration model and leave Core as a pure checker. Add a Lean model of `linear`, or declare it outside the oracle's scope in LOG.md.
- Impact: medium

#### CORE-11. `enter`/`exit` are identified by a signature flag, not by the `Scope` implementation; the built-in tuple `enter` is not modelled
- Kind: spec-not-followed / spec-not-modelled
- Where: `Syntax.lean:396-399` (`scopeEnter : Option String`, "An entry names its matching exit. The exit is instantiated with the entry's arguments and the freshly bound key"), `Exec.lean:1751-1781`. The extra shape requirements are `&self` alone, no `needs`, exactly one logical result that is a key, then a permission. Spec: `core.check.enter` (13-core.md:719-728: "`f` ... must be the function an implementation of the trait `Scope` names for `enter`, for the type of `x`"), `core.check.enter.pinned`, `core.check.enter.tuple` (spec/32-proposed-using-blocks.md:48-57, accepted via RFC 0030).
- What: Lean never consults an implementation of `Scope` for `x`'s type. Whatever elaboration flags is trusted as the enter/exit pair. The exit's arguments are "entry indices ++ [key]", a convention the spec does not state. The built-in tuple implementation (`gen.scope.tuple`) cannot pass, because `enter` must take exactly one `&self` and give one key.
- Principle at stake: spec authority; P2 (meaning from metadata, not from the trait)
- Suggested resolution: Check `f` against `implOf P T "Scope"`'s `enter` member (by language item), and derive `exit` from the same implementation. Model `core.check.enter.tuple`, or mark it unbuilt.
- Impact: medium

#### CORE-12. Writing through an enum payload part has a term the spec does not state
- Kind: lean-only semantics
- Where: `Kernel.lean:2226-2243` (`withPayload`: the write is a `cases` on the value that rebuilds the written variant from the new payload and leaves the other variants unchanged). Commit d8538fa1 (M1-202, "Decided by Nikhil (12-15)"). Spec: `core.check.call.part` (13-core.md:516-530) lists only field (`t{f := v}`), element (`update`) and range (`splice`).
- What: A `&mut` pass or a hold of `p@V` inside a whole place composes a payload step whose content update is this `cases` term. The update is visible in proofs: search reads `V(xs) = V(ys)` as component equations. Ch13 gives no update for a payload part. Only `core.check.replace` says the enclosing place is made whole with the arm's value first.
- Principle at stake: spec authority; P1
- Suggested resolution: Add a payload clause to `core.check.call.part` stating the `cases` update.
- Impact: medium

#### CORE-13. `static mut` is not modelled
- Kind: spec-not-modelled
- Where: `Kernel.lean:1067-1072` (`StaticDecl.mutable`), `:2739` (`statics` keeps only non-mutable statics). Nothing generates `X.addr`, `X::acquire` or `X::release`. Spec: `core.check.static-mut` (13-core.md:1061-1066), `core.ctx.own` (fourth home), `core.dyn.static`.
- What: A `static mut` is accepted as a declaration, but nothing reaches it. The trusted pair and its `PointsTo` home are absent, so no program using `static mut` can be judged by the oracle.
- Principle at stake: spec authority (oracle coverage)
- Suggested resolution: Model `X.addr` and the two trusted declarations, or list `core.check.static-mut` as unmodelled in LOG.md.
- Impact: medium

#### CORE-14. Kernel instance stubs: `destructible _ := True`
- Kind: spec-not-followed
- Where: `Kernel.lean:2724` and `:2757`, used at `Exec.lean:1436` and `Rules.lean:917`. Spec: `core.check.destruct` (13-core.md:439-445: "requires a whole owned struct and permission to take apart its fields").
- What: Every struct may be destructed anywhere. In particular, the explicit `!Discard` obligation of a type from another module can be consumed by any function that holds the value. The spec makes "permission to take apart" a condition (privacy), but nothing models it.
- Principle at stake: spec authority
- Suggested resolution: Decide what grants the permission (field visibility at the function's module), carry it in `StructDecl`, and check it. Otherwise, state in ch13 that the frontend alone enforces it.
- Impact: medium

#### CORE-15. The kernel prelude's contents are specified nowhere in the spec
- Kind: spec-not-modelled (Lean is the de facto definition)
- Where: `Integers.lean:653-667` (`definitions`): `u8.fits` to `i128.fits`; `Nat.div`/`Nat.mod` as fuel recursions `Nat.divGo`/`Nat.modGo` with fuel `n + 1` and divisor doubling (`:541-565`, "owner's decision, 2026-12-10"); `Nat.bitwiseGo` with fuel `a + b + 1` (`:585-593`); `Nat.land/lor/xor`, `Nat.countOnes/bitLength/trailingZeros`, `Int.le/lt/neg/add/sub/mul/tdiv/tmod/land/lor/xor/lnot/shl/shr/fdivNat/toBits/ofBits/toNat`, `pow2`, `shl`, `shr`, `Bool.not/and/or/xor`, `Int.beq/ble/blt` with soundness/completeness lemmas, plus `NatLemmas` and `LinLemmas` exported from Lean tactics. `Lists.lean:28-46`: `List` with constructors `List.Nil`/`List.Cons`, `List.length`, and `ListLemmas` (`get`, `modify`, `take`, `drop`, `replicate`). Spec: ch13 names "the prelude's" `Bool.xor`, `Int.tdiv`, `Nat.mod_lt`, `Int.wrap_fits`, `pow2` and the rest without a list. `core.check.bound` requires `std`'s twin to equal the prelude's "exactly" (constructor names included), so the prelude text is normative.
- What: Whoever writes `std`'s `List` must match `List.Nil`/`List.Cons` as stated only in Lean and RFC 0065. The Nat.div/mod-as-definitions decision is recorded only in a Lean comment. The Rust kernel computes these definitions natively on numerals (`Integers.lean:530-531`, `:579-580`), which is trusted computation outside `L |- t : A`'s replay and should be counted by `core.sound.kernel`.
- Principle at stake: spec authority; P1; trust surface
- Suggested resolution: Add a "Kernel prelude" section (or appendix) to ch13 listing each constant and definition with its type. State that the Rust native evaluation of `Nat.div`/`Nat.mod`/bit operations is part of the trusted kernel (or is checked against the unfolding).
- Impact: medium

#### CORE-16. Owner readings decided on 2026-12-09 were never written into ch13 (`case val p`, wording points)
- Kind: decision conflict
- Where: `issues/core-relations-readings.md:161-174` (reading 2: "`val` is removed from `case M p`"; readings 6 and 14 and "the two wording points" are to go "in a spec PR of their own"). `Syntax.lean:299-301` (`casePlace (exclusive : Bool)`: `&` or `&mut` only). Spec: `core.syntax.statements` (13-core.md:142, `case M p of` with `M ::= val | & | &mut`), `core.check.case` (13-core.md:730-737, `G[p@Vi -> ..]`), `core.check.put`/`pack` ("given proofs").
- What: Ch13 was edited on 2026-12-13 without these changes, so it still admits `case val p`, which the model and the owner reject. The promised spec PR has not landed.
- Principle at stake: spec authority
- Suggested resolution: Land the reading-2/6/14 spec PR. Narrow `case M p` to `B ::= & | &mut`, and name the kernel judgement (`conv`) in `put`/`pack`.
- Impact: medium-low

#### CORE-17. Types with no snapshot in the kernel instance: float, function pointers, root permission fields, `!`
- Kind: spec-not-modelled
- Where: `Kernel.lean:1684-1735` (`shapeOfTy`) has no case for `.float`, `.fnPtr`, `.externFn`, `.logical (.root _)`, `.logical (.held _)` or `.never`, so these are `.unrepresented` (`Kernel.lean:1490-1493`) and any proof that mentions such a value is rejected. LOG.md:1212-1214. Spec: `core.ctx.content` (every whole place has a term of `Snap T`), `core.check.fn-address` ("its content grants nothing").
- What: These types are not rejected, but no proposition about them can be stated. A user's contract that mentions a float's snapshot is rejected by the oracle, though the spec accepts it.
- Principle at stake: spec authority (oracle coverage)
- Suggested resolution: Give each an opaque snapshot type, as `Ptr` has (`Pointers.lean`), and a unit snapshot for root permissions, which `modelOfTy` already assumes (`Kernel.lean:1749`).
- Impact: medium-low

#### CORE-18. Interaction: defined primitive results × `linear`'s 32-fact cap
- Kind: decision conflict (P5 / P2)
- Where: `core.ctx` (13-core.md:313-324, each primitive result is a defined variable mentioning the previous ones; RFC 0074 row "results named SSA-style"); `logic.hole.linear.facts` (05-logic.md:328-346, at most 32 facts and 32 atoms). Commit 090d43dc (M1-136) split a test into two functions because "the single chain reached every earlier version of the local through the operator facts, past the 32-fact cap".
- What: Straight-line arithmetic of moderate length makes `linear` fail through reachability alone. The fix was to change the test, not the rule. Neither chapter warns that the SSA naming widens `linear`'s fact closure.
- Principle at stake: P2 (per-case workaround); P5; user-visible failure
- Suggested resolution: Specify that `linear` reaches a defined variable's definition only on demand (or counts a chain once), or raise the cap with measurements. Note the interaction in ch5.
- Impact: medium-low

#### CORE-19. Rule ids cited by Lean that exist nowhere, and misattributed citations
- Kind: spec-not-modelled (documentation)
- Where: Missing ids found in `CoreSpec`: `core.check.clear`, `core.check.erase`, `core.check.place-tuple`, `core.syntax`, `core.syntax.case-place`, `core.syntax.programs` (`Kernel.lean:1064`), `core.ty.int`, `core.ty.shape`, `core.type.int`, `fn.erase`, `fn.erase.body`, `fn.erase.generated`, `fn.erase.signature`, `logic.and.fact`, `logic.hole.linear.int`, `logic.if` (`Integers.lean:235`), `logic.int`, `logic.model`, `ops.int`, `ops.int.wrapping` (`Kernel.lean:625`, `Integers.lean:640`). Misattributions: `core.check.reserved` is enforced (via `ProofKernel.admitsAt … P.reserved`, `Kernel.lean:3333`) but documented as `core.check.bound` (`Kernel.lean:1204`). A linear permission left at a jump is reported as `core.check.return` (`Exec.lean:916`). `core.check.intrinsic` (17-generic-declarations.md:143) is implemented by `intrinsicOk` (`Exec.lean:311`, `Kernel.lean:3373-3392`) under the id `core.check.prim`.
- What: Rule coverage tooling (RULES.tsv) cannot match these, and three implemented rules look unmodelled.
- Principle at stake: spec authority
- Suggested resolution: Rename the citations to existing ids, or land the RFCs that define them (0023, 0024, 0032).
- Impact: low-medium

#### CORE-20. Spec rules of ch13 with no model at all
- Kind: spec-not-modelled
- Where: `core.ghost`, `core.ghost.linear`, `core.ghost.homes`, `core.ghost.heap`, `core.dyn.static` (ledger part), `core.sound.statement` and `core.sound.trusted` (13-core.md:1151-1238). `core.shape` is design prose. `core.check.alias` is a source-level rule with no Core form (it lowers to `hold`). `core.decl.inductive` lives in proposed ch33.
- What: No ledger, no soundness statement, and no ghost accounting exist in `CoreSpec`. LOG.md "What is not proved" covers the old model only. `Run.lean:31-32` says "Nothing is proved about this interpreter". The obligation `Exec` ⇒ `Checks` (LOG.md:1184-1187) is still open.
- Principle at stake: spec authority (Lean as oracle of soundness)
- Suggested resolution: Record in LOG.md, under the CoreSpec section, which ch13 rules are stated but not proved, so rule coverage does not read them as modelled.
- Impact: low-medium

#### CORE-21. Fuel caps in type traversals
- Kind: lean-only semantics
- Where: `Kernel.lean:1786` (`fuel := 64` for `shapeOfTy`, `modelOfTy`, `modelFnF`), `:2454`, `:2485`, `:2527` (`isCopyF`/`isPlainF`/`isDiscardF` at 64), `Kernel.lean:1259-1262` (supertrait closure stops at fuel). `Prim.lean:100` clamps a shift count at 256 (harmless).
- What: A type nested more than 64 deep silently has no snapshot (so proofs about it are rejected) and is not Copy/plain/Discard. The comment says fuel "only bounds a malformed program", but a legal, deeply nested type also hits it. Ch13 has no depth limit.
- Principle at stake: P4 (simplicity is fine, but the cap must not be meaning-bearing)
- Suggested resolution: Recurse structurally (types are finite by `types.decl.finite`, already checked in `Program.finiteOk`) or reject at the cap with an explicit error.
- Impact: low

#### CORE-22. `abort &k` accepts a permission lent `&mut` by the `needs` block
- Kind: spec-not-followed (minor)
- Where: `Exec.lean:1696-1699` checks only `permHeld S k true` (a `hold`), not `pv.lent = some .mut`. Spec: `core.check.abort` (13-core.md:842-845, "not held by `&mut`"), RFC 0038:28-30.
- What: A function with `needs(&mut Abort)` can abort. Whether "held by `&mut`" covers a `needs` loan is ambiguous, and the model takes the permissive reading without logging it.
- Principle at stake: spec authority
- Suggested resolution: Decide the reading and log it, or check `pv.lent != some .mut`.
- Impact: low

#### CORE-23. Empty `case` on `!`, and `TermStore` interning in the oracle
- Kind: lean-only semantics / decision conflict (P4)
- Where: `Kernel.lean:2729` (`variants .never => some []`), commit 5cb84e9a: a `case` with no arms eliminates `!`, a form ch13's `core.check.case` (enum or bool) does not list. `TermStore.lean` (161 lines) is a hash-consed store modelled to match the Rust `chapter13::terms`, a performance representation.
- What: The empty `case` is small and reasonable but unspecified. `TermStore` is a performance representation inside the oracle.
- Principle at stake: spec authority; P4
- Suggested resolution: Add `!` to `core.check.case` (zero arms). Keep `TermStore` out of the checker's path, or note in LOG.md that it is a Rust-parity artefact.
- Impact: low

---

#### Checked and found consistent (no entry)
- `core.check.replace` (RFC 0067): `o` is evaluated before the place's indices, the place must be whole, sized, not logical and writable, and the old value is the result (`Exec.lean:1092-1101`).
- `core.entry.held` (RFC 0071): `heldEntry` (`Kernel.lean:2572-2581`) follows the three cases after substitution. An opaque entry is linear (`Kernel.lean:2266`).
- `core.check.abort`/`absurd`/prim obligations (RFC 0038): obligations are compared by kernel conversion (`Kernel.lean:3380-3392`), and signed `+ - * <<` and signed conversions are now stated (`primBound`, `Kernel.lean:948-993`).
- `core.check.bound` (RFC 0065): implemented (`Kernel.lean:3243-3258`). Traits are compared with `==` on `TraitDecl`, so binder names matter, where the rule says "binders by position" (minor).
- Partly-moved shapes at joins (RFC 0074 row) match `core.check.join`.
- Dependent snapshot products / proof-flagged shape fields: not present on this branch in either ch13 or `CoreSpec` (`Shape.record` is a non-dependent product, `Kernel.lean:91-100`). A sibling-dependent field's type is instantiated per read, not in the snapshot type.


### ELAB: Elaboration and proof checking vs `lean/Reference/Check.lean` and the proof adapters


Scope read: `lean/Reference/Check.lean` (typer), `Resolve.lean` (name scopes it depends on),
`ProofPlan.lean`, `ProofControl.lean`, `ProofLoop.lean`, `SourceFactScope.lean` (all four are JSON
adapters onto the legacy `lean/Proverb/{ProofControl,ProofJoin,ProofLoop*,SourceFactScope}.lean`
models, which were read where the adapters delegate), `Unfolding.lean`, `DependentRewrite.lean`;
spec ch03-06, 14, 18, 22, 35, 37, 39-42; RFCs 0040/0042/0046; issues/m1-owner-decisions.md,
issues/chapter13-migration-expectations.md (M1-127/128/500..503), issues/loop-exits.md.

Framing fact for every entry below: **`Reference/Check.lean` computes no facts.** It is a type and
well-formedness checker; it types `decide!`, `unfold!`, named conditions, loop `gives`/`break #`,
`by`, but nothing in it decides which propositions are known where. The only Lean code that models
fact availability is the legacy `Proverb/ProofControl`, `ProofJoin`, `ProofLoopCondition`,
`ProofLoopSharedExit`, reached through the `Reference/ProofControl` and `Reference/ProofLoop` adapters.
Join/loop-exit fact discovery under decisions 6 and 11 exists only in the Rust compiler (M1-500:
"the final Core and the Lean model are unchanged").

#### Answers to the key questions (summary)

- **Implicit facts and P1.** Implicit facts in force today: condition/guard facts in branches
  (`logic.facts.flow`), operand facts in chains (RFC 0042), arm facts (`ops.match.facts`, revised by
  RFC 0039), the `else`-side `!C` / `!matches!` (unnamed for `if h: let` / `while let`), call
  guarantees not bound with `#`, join common facts (decision 6, M1-500), loop-exit common facts incl.
  lone `!C` (decision 11, M1-500), join-defined values `x -> v := t` (M1-503), enum reconstruction
  equations at joins (LOG.md "Checked current values after enum joins"), `ops.try.fact`,
  `ops.result-facts`, `decide!`'s `decider = true` (M1-128). Most can be *captured* by writing the
  proposition as a kept proof hole (`let k: @(P) = _;`, filled by `logic.hole` step 1), so P1 holds in
  principle. It fails where the proposition mentions a value that has no source spelling: the operand
  snapshot of `ops.try.fact`, an intermediate unbound call result, a `$commonN.k` join parameter.
  Those entries are listed below.
- **Decision 11 vs RFC 0040/ch40.** Yes, they contradict. Ch40 (`ops.loop.named`, revised
  `logic.facts.loop-exit`) and issues/loop-exits.md (2026-12-09) say that nothing about the condition
  is known after a loop, with or without a `break`. Decision 11 (2026-12-15) and M1-500 export `!C`
  unnamed after a loop whose only exit is the condition-false one. Decision 11 is the later decision and
  the compiler implements it. Ch5, ch14, ch40, the litmus fixtures and the legacy Lean model still give
  four different answers.
- **Uncited rule ids.** `logic.decide`, `logic.if` and `ops.reachable` are owner decisions 1 and 7.
  Their spec text was promised for a design PR that has not landed. `logic.fn.closure` is typing of
  logical closures and arrow types, with no spec or RFC. `logic.index` is a wrong id for
  `logic.index.list`, and the Lean code goes beyond that rule. `ops.trait.logic` cites an RFC 0037
  that is not in the repo; it is described only in std comments.
- **Seal (RFC 0063).** It is not modelled anywhere. There is no `open logic fn` syntax, and
  issues/opacity-across-core-interfaces.md is still open. Ch22 already keeps bodies closed in source
  proof search (only a written `unfold!` opens one), while kernel conversion stays transparent.

---

#### ELAB-1. Four incompatible statements of what a loop exit exports
- Kind: decision conflict
- Where: spec/05-logic.md:471 `logic.facts.loop-exit` (breakless loop exports `!C`); spec/14-elaboration.md:64 table row "exit carries the negated condition when the body has no `break`"; spec/40-proposed-loop-exits.md:13-28 `ops.loop.named` + revised `logic.facts.loop-exit` (:247-252, "nor after the loop, whether or not a `break` leaves it"); issues/loop-exits.md 2026-12-09 entries; issues/m1-owner-decisions.md decision 11; issues/chapter13-migration-expectations.md M1-500 (compiler: intersection over all exits, "A lone condition-false exit exports its negated condition. A `break` that knows less removes it. There is no breakless special case."); lean/Proverb/ProofLoopCondition.lean:10-31 (`retain`: any `break` → `return flow`, no export).
- What: Ch5 and ch14 state a breakless special case. Ch40 (accepted RFC 0040, revised by the owner on 12-09) exports nothing after the loop, and the litmus-packages/loop-exits/exit-fact-dropped.reject.json fixture requires that rejection. Decision 11 replaces that with decision-6 intersection over the normal exit and every `break`. The compiler implements this (M1-500), so exit-fact-dropped.reject now contradicts the compiler. The legacy Lean model is a fourth variant: a `break` always suppresses the export, even a `break` whose edge knows `!C`. That is the breakless special case that decision 11 forbids. Decision 11 explicitly asks for ch5, ch40 and both examples to be aligned, and none has been.
- Principle at stake: spec authority; P2 (breakless special case in ch14 and in ProofLoopCondition).
- Suggested resolution: Rewrite `logic.facts.loop-exit` (ch5) and ch40's revised text and `ops.match.while-let` as "exit facts are the decision-6 intersection over the condition-false exit and every `break`". Fix the ch14 row. Flip or replace exit-fact-dropped.reject with a break-without-the-fact negative. Retire or rewrite `ProofLoopCondition.retain` so that a `break` contributes its own facts.
- Impact: high

#### ELAB-2. Named compound `while h: a && b` cannot prove `!C` in its `else` (compiler), contrary to ch40; Lean model can
- Kind: spec-not-followed / decision conflict
- Where: spec/40-proposed-loop-exits.md:13-17 and :87-90 (`h` is a proof of `!C` in the `else` block); chapter13-migration-expectations.md M1-502; lean/ProofLoopConditionTests.lean:45-76 (Lean joins short-circuit failure witnesses into `!(a) ∨ !(b)`).
- What: M1-502 records that `&&`/`||` lower to short-circuit joins, so "even `while h: a && b gives(..)` cannot prove the disjunction in its `else`". The owner chose source migration to `loop gives` with explicit `break`s. Ch40, however, gives `h : @(!C)` in the `else` for any Boolean `c`, compound conditions included. The legacy Lean model already shows that the per-exit witnesses can be joined into the disjunction. So the spec promises something the compiler refuses, and the Lean oracle accepts what the compiler rejects.
- Principle at stake: spec authority; P1 (a named fact the user wrote cannot be had); P2 (compound conditions behave differently from atomic ones).
- Suggested resolution: Either restrict `ops.loop.named` to atomic conditions in the spec (with a diagnostic), or make elaboration supply `!C` to the `else` from the short-circuit exits as the Lean helper does. Raise this with the owner, because M1-502 chose migration without amending ch40.
- Impact: high

#### ELAB-3. Lean join model merges facts by origin, not by structural equality (decision 6)
- Kind: decision conflict (Lean oracle vs decision 6 / compiler)
- Where: lean/Proverb/ProofJoin.lean:291-296 (`mergeCommon`: a candidate survives only if every edge has a fact with the same `origin`, same `owner` and equal type); reached from lean/Reference/ProofControl.lean:126-134 (`join_mode = "common"` → `deriveCommon`); decision 6; M1-500 ("keeps the propositions that are the same interned term on every arrival").
- What: Decision 6 keeps any fact that is structurally equal on every incoming edge, and says users "can establish the same fact explicitly on each branch". In Lean, `FactOrigin` includes the site (`.runtime (.callGuarantee site)`, `.anonymous id`). Two branches that each call `keep(n)` (the decision's own examples 58167b and 787ff3), or that each write `prove!(P)`, therefore produce facts with different origins, and `mergeCommon` drops them. The Lean reference rejects exactly the programs decision 6 was made to accept. The compiler matches on terms instead.
- Principle at stake: spec authority (decision 6); P4 (the oracle disagrees with the decided rule).
- Suggested resolution: Change `mergeCommon` to match on the lowered type alone, keeping the owner check for lexical scope, and add 58167b/787ff3-shaped tests. Otherwise record ProofJoin as a superseded legacy model.
- Impact: high

#### ELAB-4. Decisions 6/11 fact discovery is unspecified and unmodelled in the reference
- Kind: spec-not-modelled
- Where: spec/14-elaboration.md:134-147 `elab.join` (only says one-branch facts are lost "unless passed"), `elab.decides` item 6; spec/13-core.md:760 `core.check.join`; M1-500/M1-501; lean/Reference/Check.lean (no fact state at all).
- What: No spec rule states that common facts survive a join or a loop exit. M1-501 also has scoping rules with no rule behind them: "a statement's facts end with its block, including on a `break`"; "the facts of a block's tail expression go where its value goes, and so do a match arm expression's"; "a join's or loop exit's facts belong to the block that holds it". These decide user-visible verdicts. For example, `slot => learn()` exports a fact and `slot => { learn(); }` does not. Neither the reference typer nor any Lean module models them, so there is no oracle for the most consequential implicit-fact rules in M1.
- Principle at stake: spec authority; P4 (Lean is the oracle); P1 (the scope of unnamed facts has to be stated before it can be named or relied on).
- Suggested resolution: Add `elab.join.common`, `elab.loop.exit-facts` and `logic.facts.scope` (block, tail and arm, `break`) to ch14/ch5. Add a small Lean model of the intersection and scoping over source events, which the ProofControl adapter is shaped to carry.
- Impact: high

#### ELAB-5. Join-defined variables `join J[x -> v := t]` are in Lean CoreSpec but not in ch13
- Kind: spec-not-modelled (spec lags the decided Core rule)
- Where: lean/Proverb/CoreSpec/Syntax.lean:128-137 (`Listed.value`, cites `core.check.join`); spec/13-core.md:140, :760-777 (grammar and rule have only `x -> v`); M1-503.
- What: The owner chose (12-15) a Core rule that a listed join or loop-exit variable may be defined as `v : A := t` when every arrival leaves the same value, with each arrival converting to `t`. Lean and Rust both implement it, and the Lean cites `core.check.join`, but ch13's grammar and rule text do not contain it. This is the mechanism behind the "value every break leaves" fact after loops (73c177 flipped to accept).
- Principle at stake: spec authority.
- Suggested resolution: Amend `core.check.join` / `core.check.loop` and the ch13 grammar with the `:= t` form.
- Impact: medium (high for the Core auditor; recorded here because it drives join and loop facts)

#### ELAB-6. Facts that P1 cannot capture: `ops.try.fact`, unbound call results, `$common` parameters
- Kind: decision conflict (spec vs P1)
- Where: spec/06-operations.md:325-329 `ops.try.fact`; spec/14-elaboration.md table row "An unnamed logical result: bound to a fresh name"; M1-500 (`$commonN.k`); M1-503 ("reads a primitive result named only on that path as its definition").
- What: `ops.try.fact` gives a fact about "the operand's captured entry snapshot", which has no source spelling when the operand is not a place (for example `f(x)?`). It also has no `#` binder, unlike call guarantees, so the user cannot state it to capture it with a hole. Likewise, the guarantee of a call whose result is never bound (such as `g(f(x))`, which knows `f`'s `gives` about an anonymous temporary) and the facts M1-500 splices in as `$commonN.k` parameters may mention values the user cannot write. Everything else on the implicit list can be captured with `let k: @(P) = _;`.
- Principle at stake: P1.
- Suggested resolution: Give `?` a binder (`e? # (h)`, as for calls), or define the fact over a written place. State in ch5 that every implicit fact is over source-nameable terms, and test that a hole can re-establish each implicit fact kind.
- Impact: medium

#### ELAB-7. `while true {}` legality: ch40 says code after it is unreachable; decision 7 / Lean say it finishes
- Kind: decision conflict
- Where: spec/40-proposed-loop-exits.md:97-100 ("`while true` with none … the code after it is unreachable"); decision 7 ("Constant folding and proof automation must not change source legality"); M1-127 (`while true {} 7` stays accepted); lean/Reference/Check.lean:2333-2360 (`ops.reachable` from `!` only), :1803-1810 (`while` is never `.never`).
- What: Decision 7 rejects unreachable statements, and Lean and the compiler treat a `while true` with no `break` as finishing, because no constant is folded. Ch40 calls the code after it unreachable and says its `gives` "holds trivially". Read with decision 7, ch40 would make `while true {} 7` a P0255 error. The `gives` claim is still sound, since the condition-false exit knows `!true`, but the unreachability sentence contradicts the decided rule.
- Principle at stake: spec authority; P2.
- Suggested resolution: Change ch40 to "a `loop` with no `break` does not end", and say that `while true` is an ordinary `while` whose condition-false exit knows `false`.
- Impact: medium

#### ELAB-8. No spec text for `logic.if`, `logic.decide`, `ops.reachable` (decisions 1 and 7)
- Kind: lean-only semantics
- Where: lean/Reference/Check.lean:2439-2447 (`logic.if`: a `Prop` condition is P0200), :2001-2007 (`decide!`), :2342-2348 (`ops.reachable`, P0255); spec has no `r[logic.if]`, `r[logic.decide]`, `r[ops.reachable]`; M1-127/M1-128 ("Spec text … goes in the design PR").
- What: Three user-visible rules, each with its own diagnostic, are implemented in Lean and Rust and cited by id, but stated nowhere normative. Several details exist only in the issue ledger: which propositions `decide!` accepts (numeric comparisons, `===` and `==` of bools, and connectives over them; P0325 otherwise), and the fact that "the then branch knows `decider = true`". The Lean `DecideExpr` accepts any `Prop` and never emits P0325, so that half of the rule is not modelled. M1-208 adds a third undocumented reading of `logic.if`: an `if` whose branches are proofs is a proof by cases, with the proposition taken from the goal.
- Principle at stake: spec authority; P1 (what `if h: decide!(p)` names is undefined: `p` or `decider(p) = true`).
- Suggested resolution: Land ch5/ch6 rules `logic.if`, `logic.decide` (including the decidable fragment, the fact given to each branch, and what a name on it proves) and `ops.reachable`. Model P0325 in Check.lean, or record it as elaboration-only.
- Impact: medium

#### ELAB-9. `if h: c` / `while h: c` with a condition that states no proposition is not rejected
- Kind: spec-not-followed
- Where: spec/40-proposed-loop-exits.md:27-28 ("As for `if h: c`, a condition that states no proposition makes the name an error"); spec/39-proposed-logical-matches.md:102-104, revised `ops.match.named`; lean/Reference/Check.lean:4007-4024 (`conditionLinks` binds `h` with no `statesProp` check); `statesProp` (:1366) is used only for match-arm guards (:1391).
- What: Lean reports P0244 for a named match arm whose guard calls a run-time function, but not for `if h: f(x)` or `while h: f(x)`, where `h` would prove nothing. The rule is applied in one place and not in its sibling forms.
- Principle at stake: spec authority; P2.
- Suggested resolution: Call `statesProp` on the condition (ignoring `let` links) in `conditionLinks` when a name is present.
- Impact: medium

#### ELAB-10. Loop `gives` permission entries are typed as proofs
- Kind: spec-not-followed
- Where: spec/40-proposed-loop-exits.md:30-36 and :184-189 (a loop `gives` holds "proofs and permissions", e.g. `break # {d: whole}`); lean/Reference/Check.lean:2510-2527 (`exitEntries` checks every entry `expr a (some .proof)`), :2576-2585 (`bindProofNames` binds every name as `.proof`), contrast with `returnEntries` :2529-2560 which distinguishes `ProofType`.
- What: A permission entry passed at a `break` or at the `else` tail is checked against `.proof` and is reported as a mismatch. The binder in `let r # (d) = loop gives(d: Deed<..>)` is given proof type. Function `gives` handles both kinds correctly; loop `gives` does not, even though the spec says loop `gives` "holds what a function's `gives` holds".
- Principle at stake: spec authority.
- Suggested resolution: Share `returnEntries`' per-entry kind logic with `exitEntries` and `bindProofNames`.
- Impact: medium

#### ELAB-11. `ops.trait.logic`: logical operator traits rest on a missing RFC 0037
- Kind: lean-only semantics
- Where: lean/Reference/Check.lean:589-608 (`logicMember`), :2788-2798, :2938-2980; std/logical/mod.prvb:80-160 (comment cites `ops.trait.logic`, RFC 0037, `ops.trait.model`); design/rfcs has no 0037; no `r[ops.trait.logic]` in spec.
- What: In logical code, `+ - * / % & | ^ << >>`, unary `-` and `!` on any non-`Nat`/`Int` logical type resolve to the single member of the lang-item trait `logic.sum` and its siblings. `!` on an `Int` is its complement. A `Nat` `!` is P0206. This decides the meaning of every operator over user models, and packages may implement the traits for their own types (`ops.trait.model`). No accepted text states it. The lang-item keying is correct with respect to P2.
- Principle at stake: spec authority; P6 (an operator extension point).
- Suggested resolution: Add RFC 0037 to the repo, or write `ops.trait.logic` / `ops.trait.model` into ch6, including `!` as Int complement and the `Widen` convention.
- Impact: medium

#### ELAB-12. `logic.fn.closure`: logical closures and arrow types have no rule
- Kind: lean-only semantics
- Where: lean/Reference/Check.lean:2022-2087 (`ClosureExpr` in logic typed `A -> .. -> B`, parameter types taken from the expected arrow), :3645 (application of a function-typed parameter); spec/05-logic.md:205 uses `f: A -> B` in `congr` but has no rule for the type former or for closures as values.
- What: Lean admits first-class logical functions: closure values, currying, inference of parameter types from the expected arrow, and application of a function-typed parameter. Only the proof reading (`logic.prop.forall`) is specified. Whether logical functions are values, how they compare, and whether they appear in models are all open.
- Principle at stake: spec authority.
- Suggested resolution: Add `logic.fn.closure` and a `types.logical.arrow` rule to ch5/ch2, or restrict closures in logic to proofs.
- Impact: medium

#### ELAB-13. `logic.index` cited; Lean also indexes std `List` values directly
- Kind: lean-only semantics
- Where: lean/Reference/Check.lean:1892-1905 (in logic, `e[i]` on an array, a slice, or an `adt` whose key is lang item `list` becomes `get`); spec/05-logic.md:411-414 `logic.index.list` ("for `e` whose model is a `List` (an array or a slice)").
- What: The rule id is misspelled (`logic.index` does not exist). The Lean also extends indexing to logical `List<T>` values themselves, which the rule does not cover (it covers runtime arrays and slices read through their model). The behaviour is reasonable but unstated.
- Principle at stake: spec authority.
- Suggested resolution: Cite `logic.index.list` and widen its text to "an array, a slice, or a value of `List`".
- Impact: low

#### ELAB-14. `unfoldAccess` silently allows an `unfold!` when no implementation is found, and picks the first by head constructor
- Kind: spec-not-followed
- Where: lean/Reference/Check.lean:4469-4498 (`w.instances.find?` by trait key + `unfoldHead`; `| none => pure none` then `let some … := impl? | return`); spec/22-logical-unfolding.md:31-44 `logic.unfold.lookup` ("resolve to one explicitly supplied member of a unique applicable implementation").
- What: For a trait member, the instance is selected only by the receiver's outermost constructor (for example `adt Foo`), so `impl Tr for Foo<u32>` and `impl Tr for Foo<bool>` are indistinguishable, and the first one decides whether the member is "supplied". When no instance matches the head, the function returns with no P0250 and the opening is permitted. The rule requires a unique applicable implementation chosen with full arguments.
- Principle at stake: spec authority (an access rule, so a source-level soundness boundary); P4.
- Suggested resolution: Select the implementation with the same evidence query used for calls (`Queries`), and report P0250 when none or more than one applies.
- Impact: medium

#### ELAB-15. Two independent oracles for unfold access (`Reference/Unfolding.lean` vs `Check.unfoldAccess`)
- Kind: lean-only semantics (duplication)
- Where: lean/Reference/Unfolding.lean:37-50 (`permits`: module-tree ancestry by `unit` and `parent`, receiver equality); lean/Reference/Check.lean:4458-4498 (ancestry by `pkg` + directory prefix, receiver by `unfoldHead`).
- What: The same rules (`logic.unfold.lookup`/`.helpers`) are modelled twice with different notions of module identity (a module tree vs file directories) and of receiver (a declaration id vs a type head string). They can disagree, for example on modules not laid out as directories or on tuple arity versus a declaration. Neither the self-opening ban (`logic.unfold.application` "A body may not open its own fn") nor the signature-order cycle check (`logic.unfold.signature`) is in either model.
- Principle at stake: P4 (one simple oracle); spec authority for the unmodelled cycle checks.
- Suggested resolution: Make `Check.unfoldAccess` call `Unfolding.permits` over resolved module ids, and add the self-open and signature-cycle checks.
- Impact: low

#### ELAB-16. Logic-fn sealing (`open logic fn`, RFC 0063) is not modelled
- Kind: spec-not-modelled (rule not in the repo)
- Where: no `open` modifier in Parse, Resolve or Check; issues/opacity-across-core-interfaces.md (open; RFC 0063 is linked only by URL); spec/22-logical-unfolding.md:133-148 `logic.unfold.open` ("where bodies are sealed, elaboration inserts a rewrite").
- What: The owner's rule that logic fns are sealed everywhere unless declared `open` has no RFC file, spec text, parser support or check. Ch22 already gives source-level opacity (nothing opens a body without a written `unfold!`), but kernel conversion is transparent, so a client can close a goal by reflexivity through a body it may not open (the open issue). Ch22 mentions sealed bodies conditionally, and ch23/ch25 use "open logical name" in an unrelated sense (`gen.any.closed`), which will clash with an `open logic fn` keyword.
- Principle at stake: spec authority; P3 (sealing has to be enforced before Core or in Core, not only in search).
- Suggested resolution: Add RFC 0063 to the repo with its decided form, resolve opacity-across-core-interfaces, and rename one of the two senses of "open".
- Impact: medium

#### ELAB-17. Legacy control-fact promotion lets guard facts outlive their lexical block
- Kind: lean-only semantics
- Where: lean/Proverb/ProofControl.lean:92-115 (`controlFacts`), :202-212 (on `leave`, branch guards, enum guards and their comparison and join-value dependencies are re-owned by the parent scope instead of dropped); M1-501 ("a statement's facts end with its block").
- What: When any scope closes, every branch-guard or enum-guard fact (and the comparison facts it depends on) is promoted to the enclosing scope, whatever that scope is. Neither ch5 nor M1-501 states this. It is how the legacy model gets `if x == 0 { return; }` → `x != 0` afterwards, which under decision 6 should instead come from the single-predecessor join. The two mechanisms can disagree on nested blocks that are left by `break`.
- Principle at stake: P2 (a special class of facts with its own scope rule); spec authority.
- Suggested resolution: Derive post-branch guard facts from the decision-6 join (one live predecessor) and drop the promotion. If the promotion stays, state it in `logic.facts.flow`.
- Impact: low (legacy model)

#### ELAB-18. Named match arms: the guard rule is a reading of a question still open; other checks are partly the pre-revision rule
- Kind: lean-only semantics
- Where: lean/Reference/Check.lean:1380-1392 (`namedArm`: P0244 if not a place, a sequence type, or an irrefutable pattern, or if the guard does not `statesProp`); spec/39-proposed-logical-matches.md:5 ("the guard of a named arm awaits his word"), revised `ops.match.named` :189-215.
- What: Lean implements the RFC 0039 proposal for guards (a guard that states no proposition makes the name an error) although the chapter header says the owner has not ruled on it. It rejects names on array and slice scrutinees ("sequence"), while the revised text says "a model that is not structural", and whether an array's `List` model is structural is unsettled. Alternatives and ranges are correctly allowed, per the revision.
- Principle at stake: spec authority.
- Suggested resolution: Get the owner's word on named-arm guards, and state whether arrays and slices have a structural model for `ops.match.named`.
- Impact: low

#### ELAB-19. `?` is unchecked in the reference typer
- Kind: spec-not-modelled
- Where: lean/Reference/Check.lean:1943-1945 (`TryExpr` → `.unknown`, operand typed with no expectation); spec/06-operations.md:310-329 `ops.try`, `ops.try.linear`, `ops.try.fact` (normative in ch6; ch18 blocks are proposed).
- What: Any `e?` is accepted with an unknown type. Residual matching, the designated Try implementation and linear discharge are not modelled, so the oracle cannot reject a residual mismatch.
- Principle at stake: P4; spec authority.
- Suggested resolution: Model `ops.try`/`ops.try.residual` typing via the Try lang item, or mark `?` as `unsupported` so the comparison reports a gap instead of agreeing by accident.
- Impact: low

#### ELAB-20. Name after loop: no "suggest a gives" diagnostic
- Kind: spec-not-modelled
- Where: spec/40-proposed-loop-exits.md:21-23; lean/Reference/Resolve.lean:1444-1470 (scope correct: `h` declared in body and `else` only).
- What: Scoping matches ch40 (12-09: names never leave the loop, and decision 11 keeps this). A use after the loop is an ordinary unresolved name, without the required suggestion of a `gives`.
- Principle at stake: spec authority (diagnostic); P7.
- Suggested resolution: Add the hint to the unresolved-name path when the name was a loop's condition name.
- Impact: low


### FE: Frontend: parse, resolve, types, generics, modules vs `lean/Reference`


Scope: `lean/Reference/{Parse/*,Cst,Resolve,Types,GenericQueries,Coherence,Usefulness,Organization/*,Foreign,ContractLookup}.lean`. `Check.lean` is cited only where a lead or a type-checking rule leads there. Chapters: 02, 07, 16, 17-packages, 17-generic-declarations, 19, 20, 30, 31, 36, 44, 51, 57. Accepted RFCs: 0028/0029/0031/0035/0044/0045/0050/0051/0056/0064/0068/0073/0074. Owner decisions 2, 3, 4, 7, 9, 10.

Method: I listed every backticked rule id in the area files and checked it against all `r[..]` ids in spec/, design/ and issues/. Ids cited in the area files with no rule anywhere: `gen.param.default`, `gen.param.default.order`, `gen.param.default.type`, `mod.std.lang`, `ops.match.let-chain`, `types.struct.tuple`. `Check.lean` adds `gen.param.default.call`, `gen.param.default.check`, `types.struct.tuple.constructor`, `types.struct.tuple.literal`, `types.struct.fields` and `ops.reachable`. Each claim below was checked by reading the code.

Note on how the model gets its input: `Resolve`/`Types`/`Check` do not parse source for the comparison. They take the Rust compiler's syntax tree after configuration selection and derive expansion (`compiler/xtask/src/reference.rs:184-200`). `Reference/Parse` is only compared at the syntax stage. Finding 15 follows from this.

---

#### FE-1. Visibility follows the pre-RFC 0006 model, and every `pub(..)` form becomes fully public
- Kind: spec-not-followed (contradiction)
- Where: `Resolve.lean:160-167` (`visOf`), `Resolve.lean:262-268` (`World.visible`), `Types.lean:325-331` (`visibility`), `Types.lean:461-466` (`visibleFrom`). Spec `mod.vis` (16-modules.md:116-132), `mod.vis.default` (:134), `mod.vis.method` (:163)
- What: `visOf` reads the words inside `Vis`. If they contain `mod` the result is module, if `pkg` it is package, otherwise it is public. So `pub(crate)`, `pub(self)`, `pub(super)` and `pub(in crate::a)` all become `.pub`, visible from every package. No modifier gives `.file`, which means file-private. The spec says the opposite on every row: no modifier or `pub(self)` reaches the declaring module and its descendants, `pub(crate)` reaches the crate, and `pub(mod)`/`pub(pkg)` are rejected. `.modl` checks `it.module == fm` and ignores descendants. The Rust compiler also disagrees with the Lean model: `compiler/crates/resolve/src/package.rs:153-162` maps `pub(crate)` to Package, `pub(self)` to File, and `pub(in ..)` to Ancestor. The Lean oracle is therefore wrong both against the spec and against the code it is supposed to check. `Types.visibleFrom` has the same mapping (`mod` gives 1, `pkg` gives 2, anything else gives 3 = public).
- Principle at stake: spec authority; P4 (the oracle must be right before anything else)
- Suggested resolution: Replace `Vis`/`visOf`/`visible`/`visibleFrom` with the RFC 0006 `Visibility`/`visibilityAt` already in `Organization/Modules.lean:15-55` (descendant containment). Add fixtures for `pub(crate)` used across packages and `pub(self)` used from a sibling.
- Impact: high

#### FE-2. Modules come from directories: `mod` declarations are parsed but ignored, inline modules are dropped, imports belong to the file
- Kind: spec-not-followed (contradiction)
- Where: `Resolve.lean:195-210` (`moduleAt`, which makes "a module of a package at a list of directories"), `Resolve.lean:224-245` (`build`: the module comes from `f.dirs`; only `itemKinds` are registered), `Resolve.lean:213-222` (`fileDecls` looks inside `ForeignBlock` only), `Resolve.lean:64-66` (`itemKinds` has no `ModItem`/`SpecModItem`/`ImplModItem`). `Parse/Grammar.lean:536-553` parses `mod`, `spec mod` and `impl mod`. Spec `mod.module` (16-modules.md:8), `mod.no-declaration` (:33), `mod.path` (:43), `mod.names.lookup` (:69), chapter 51 (`spec mod`/`impl mod`)
- What: The spec says a module is declared by `mod`, that "source directories alone introduce no names", and that "declarations and imports belong to that module, not to a physical file". The Lean model builds the module tree from directory names. No Reference file outside the parser mentions `ModItem`. As a result, items inside an inline `mod m { .. }` are never registered, and `#[path]` and the `name.prvb`/`name/mod.prvb` choice have no effect on resolution. Spec/impl module pairing (chapter 51) is modelled only abstractly over JSON in `Organization/Specs.lean`. Lookup searches the file's imports before the module's declarations, because imports are kept per file. `Organization/Modules.lean` has the RFC 0006 model (crate ids, `chooseFile` at :266), but neither `Resolve` nor `Types` imports it: the same subject has two disconnected models. `issues/code-organization-build.md` (open) lists this migration as task 1.
- Principle at stake: spec authority; P4 (two models of one rule)
- Suggested resolution: Make `Resolve.build` take its module tree from `mod` declarations through the `Organization/Modules` functions, and retire the directory model. Until that lands, record the gap in LOG.md as a known divergence so comparisons are not read as conformance.
- Impact: high

#### FE-3. The orphan rule is checked per module, not per crate with the ordered local-type test
- Kind: spec-not-followed (contradiction)
- Where: `Resolve.lean:1305-1337` (P0109: `im != here && tm != here` over module indices). `diagnostics/P0109.md`. Spec `mod.coherence.orphan` (16-modules.md:402-417), `gen.impl.coherence` (07-generics.md:129)
- What: The spec makes the crate the unit of ownership: "the implementing crate must define Trait, or satisfy this ordered type test … first local type L". The Lean model rejects every trait implementation that is not in the module (here: the directory) of the trait or of the receiver's head. So `impl Area for Square` in a sibling module of the same crate is rejected, although the spec accepts it. The ordered test over `A1..An` is not modelled at all: `impl ForeignTrait<Local> for ForeignType` is rejected, although the spec accepts it. Only the first two path heads are looked at. Generic or reference receivers are skipped (the P0109 page says so). P0109's own text states the module-level rule.
- Principle at stake: spec authority
- Suggested resolution: Implement `mod.coherence.orphan` as written, at crate level with the ordered local-type test, and rewrite `diagnostics/P0109.md`. If the owner wants the module rule, it needs an RFC revising `mod.coherence.orphan`.
- Impact: high

#### FE-4. Generic parameter defaults have no normative text; the Lean model invents five rule ids and departs from decision 2
- Kind: lean-only semantics + decision conflict
- Where: `Parse/Grammar.lean:762`, `Resolve.lean:770-776` (`noDefaults`, P0116), `Resolve.lean:1117-1134` (`gen.param.default.order`), `Resolve.lean:1281-1287` (where P0116 applies: impl generics, associated-type generics, generics of members of trait impls), `Types.lean:1073-1084` and `:1326-1340` (`withDefaults`/`readTraitArguments`: trailing defaults read in their declaring scope; const defaults become `.unknown`), `Check.lean:676-694` (`callDefaults`), `Check.lean:4710-4725`, `:5084` (`gen.param.default.check`). Spec: only the grammar line `default = '=' generic-arg -- gen.param.default` (30-proposed-surface-grammar.md:196) and :187. Chapter 30's header (:13-16) calls RFC 0027 "accepted", but RFC 0027 is not in `design/rfcs/`. Decision 2.
- What: The ids `gen.param.default`, `gen.param.default.order`, `gen.param.default.type`, `gen.param.default.call` and `gen.param.default.check` exist only in Lean. These questions are decided in Lean alone: which declarations may carry defaults (fns, types, traits and aliases may; impls, associated types and trait-impl members may not), the order rule (no default may mention its own or a later parameter, and none may be missing after the first), the scope a default is read in, and that defaults on `const` parameters are parsed but never used. Decision 2 says: "When the argument list is omitted, infer what the call determines and fill remaining defaulted parameters afterward." `callDefaults` (Check.lean:679-694) adds a case the decision does not have: a parameter mentioned in a `needs`/`gives` entry takes its default *before* inference ("takes its default now"), and only the others wait. Decision 2 says it "supersedes the initial preference for defaults before inference". Decision 2 also covers only functions, while the Lean model also gives defaults to types and traits.
- Principle at stake: spec authority; P2 (special case for contract-mentioned parameters); P1
- Suggested resolution: Put RFC 0027 (or a new RFC) in the repository with rules for placement, order, scope, const defaults and decision 2's inference order, and correct chapter 30's header. Remove the contract-mentioned exception, or have the owner approve it explicitly.
- Impact: high

#### FE-5. Decision 4 (`ModelOf<T>` in logical signatures) is not in the spec, and the Lean model adds exceptions the decision does not state
- Kind: spec-not-modelled (decision without spec text) + lean-only semantics
- Where: `Check.lean:5047-5082` (`bareParameter`, `runtimeParameters`, P0225). Spec `types.logical.model` (02-types.md:202-220) and `gen.std` (07-generics.md:192) do not say this. Decision 4.
- What: No spec rule says that a bare runtime type parameter is rejected in a logic fn signature, or that `T: Copy` does not help. Only decision 4 says so. The Lean model adds three readings of its own. (a) Only by-value parameters and the result are checked; receivers and `&T`/`&mut T` parameters are exempt ("places, read through their models"). (b) The walk goes through tuples, arrows and `#[derive(Logical)]` ADTs only, and stops at any runtime ADT. So `logic fn f<T>(x: (T, u8))` is rejected, but `logic fn f<T>(x: Option<T>)` and `x: Vec<T>` are accepted, even though the runtime `T` is just as bare inside them. (c) A parameter counts as logical if any trait bound on it has `Logical` as a supertrait. None of (a)-(c) is in the decision or the spec. Reading (b) makes the rule depend on the outer type constructor, which is not self-consistent.
- Principle at stake: spec authority; P1 (self-consistency); P2
- Suggested resolution: Add the rule to chapter 2 (or chapter 5) with decision 4's text, and decide explicitly how `&T`, `self`, and runtime ADTs that contain `T` are treated. Then make `bareParameter` walk runtime ADT arguments, or document why it does not.
- Impact: high

#### FE-6. Std items are found by name or file path in several places
- Kind: lean-only semantics (P2 violations)
- Where:
  - `GenericQueries.lean:280-286`: `Drop` is recognised when `declaration.path == "marker/drop.prvb"` and the identifier text is `"Drop"`. `Drop` has no lang item.
  - `Check.lean:2591-2594`: the iteration protocol is found as the std file in directory `["iter"]` whose trait identifier equals `protocol` (a string), even though `iterator` and `consume` lang items exist (`std/iter/iter.prvb:15,30`).
  - `Types.lean:1121-1122`: root permissions are read as `.adt name []`, with the bare name as the ADT key. `GenericQueries.lean:151` then tests `["Abort","Heap","Globals"].contains k`. `Check.lean:4800-4802` (`implicitTy`) tests the same names through `standardItem`, which calls `w.locate "Abort"`; that fails because the key has no `#node`. So that branch is always false and root permissions are never treated as used implicitly by `names.unused`.
  - `Resolve.lean:146-151` (`builtinType`: a hand-written list of value names), `:400-404` (`logicalType`: `"Lifetime","AllocId","Addr","Asset","Bool"` by spelling), `:441-442` (`argumentSpaces` keyed on `"Ref","RefMut","VecIn","Lent","Alive",..`).
  - `Foreign.lean:11-17`: `bound` compares the bound's token text with `"Discard"`/`"Logical"`, unlike `Types.hasClass`, whose comment says "Class markers and logical bounds follow resolved declaration identity". A user trait named `Logical` would change extern admission.
  - `Types.lean:676,907,863`: `.adt "Deed"` and `.adt "Alive"` are string keys. They are reached through lang items, but the snapshot rule then matches on the string.
- What: P2 says meaning never comes from spellings and std is tied to the language by lang items. Each site above decides meaning from a name or a path. The spec's `mod.std.builtin` legitimately declares some names (primitives, `Nat`, `Abort`, ...), so matching on `.builtin m n` is fine. `Drop`, the iterator traits, and the planned names are source or library items, not specification builtins.
- Principle at stake: P2
- Suggested resolution: Add lang items for `Drop` and for the root permissions, and look up all of these through `w.lang`. Use resolved identity in `Foreign.bound`. Give root permissions real keys so `implicitTy` works.
- Impact: high (the `implicitTy` dead branch and the `Foreign` spelling test change verdicts); the rest medium

#### FE-7. RFC 0031 (recursive logical types, P0239) is not modelled in the reference, though the compiler enforces it
- Kind: spec-not-modelled
- Where: No `types.logical.recursive*` or `P0239` anywhere in `lean/Reference`. The `Check.lean:5034-5036` code list has no P0239. The compiler has it: `compiler/crates/types/src/recursive.rs`. Spec 33-proposed-recursive-logical-types.md:11-75
- What: The source rules for self-reference (direct or nested, positive positions, uniform application, no mutual cycle, no permission or runtime fields) and `types.logical.size` are checked by Rust only. The Lean oracle accepts programs the compiler rejects, so the compiler's check of this accepted RFC has no oracle.
- Principle at stake: P4 (oracle coverage); spec authority
- Suggested resolution: Model `types.logical.recursive*` in `Types`/`Check` and add it to the types comparison.
- Impact: medium-high

#### FE-8. Decision 9 conflicts with chapter 31's text and examples
- Kind: decision conflict
- Where: Spec `ops.pat.modes` (31-proposed-patterns-and-matching.md:71-79: "a slice pattern on a `&[T]` binds each part as `&T`", example `[x, ..] => *x`), `ops.pat.slice` example (:141: `*first + *last`). Decision 9. `issues/chapter13-migration-expectations.md` M1-11, M1-131 ("Chapter 31's `[x, ..] => *x` example goes in the Design PR")
- What: The owner's decision is to write `[x, ..] => x` and to reserve `*` for real dereference. The reference typer now gives a non-identifier `let` pattern the mode of the place it reads (M1-131). The normative chapter still writes `*x` in two accept examples, and still says parts bind "as `&T`", which a reader takes to require `*`. The ledger records that two of the migrated litmus packages still stop at P0300.
- Principle at stake: spec authority; P1
- Suggested resolution: Update `ops.pat.modes` and the two examples in chapter 31, and say what the type of a borrowed binding is when it is read as a value.
- Impact: medium-high

#### FE-9. The lang-item mechanism (`mod.std.lang`) and the builtin inventory are not what the spec says
- Kind: lean-only semantics / spec-not-followed
- Where: `Types.lean:1645-1651` (builds `w.lang` from `#[attr(Lang { item })]` in std files), `Types.lean:449-450` and `:832-836` (`isLang`, cites `mod.std.lang`). `Resolve.lean:29-39` (`builtin`) against spec `mod.std.builtin` (16-modules.md:425-443). Chapters 30:148 and 41:13,137 cite RFC 0018 for `#[attr(Lang ..)]` and `mod.std.lang`, but RFC 0018 is not in the repository.
- What: The model's whole tie between std and the language (model, cmp.*, deed, alive, lifetime, logic.equiv, logic.partial_equiv, list, range, ...) rests on a rule id that no spec chapter or RFC in the repository defines. Its inventory also differs from `mod.std.builtin`. The spec lists `Seq` as declared by the specification in `std::logical`, but the Lean `builtin` list omits it and the compiler's `PLANNED` table calls it "ordinary library code (RFC 0020), not yet written". `std/logical/mod.prvb:5` says it is builtin. The Lean list adds `snap` and `final` as builtins; the spec has them as prelude names "until their uses move to the bang forms". `Deed` is source-declared (`std/perm/perm.prvb:35`) and is listed in the spec next to the builtins.
- Principle at stake: spec authority; P2 (the lang-item tie P2 asks for has no rule behind it)
- Suggested resolution: Bring RFC 0018 into the repository or write `mod.std.lang` (the attribute, the item table, uniqueness, members found by name). Settle whether `Seq` is a builtin or a library type, and align `mod.std.builtin`, `std/logical/mod.prvb` and `Resolve.builtin`.
- Impact: medium-high

#### FE-10. "Planned" std names are injected by the harness, with meanings keyed on their spelling
- Kind: lean-only semantics
- Where: `Resolve.lean:117,127,224,284-287` (`World.planned`, `byRule`), `ReferenceMain.lean:51-57` (the planned list comes from the JSON input), `compiler/crates/resolve/src/names.rs:11-16,129-175` (`PLANNED`, including `("ModelOf","logical",Standing::Trait)`), `Types.lean:1124-1130,1370-1371`
- What: The resolver accepts names that std does not declare, such as `Vec`, `String`, `Box`, `PointsTo`, `Range`, `ModelOf`, ..., as if they were declared. Type checking knows nothing of them except what is hard-coded by spelling (`ModelOf` becomes `<T as Model>::M`; `argumentSpaces`; `logicalType`). The spec has no such category. `mod.std.pending` covers `{ .. }` bodies, not missing declarations. Chapter 2 writes `type ModelOf<T> = <T as Model>::M;` as a declaration, while the compiler lists `ModelOf` as a planned *Trait*. Decision 4 tells users to write `ModelOf<T>`, yet the name exists only through this table, and fixtures must import it (`use std::logical::ModelOf;`).
- Principle at stake: P2; spec authority
- Suggested resolution: Declare `ModelOf` (and the other planned names) in std source as the spec writes them, or add a spec rule for "declared by rule, pending source", and remove the spelling-keyed handling.
- Impact: medium

#### FE-11. Special case for std's relation impls on `ModelOf<S>` (orphan owner and termination carrier)
- Kind: lean-only semantics (per-case patch)
- Where: `Resolve.lean:1312-1325` (if the trait has lang item `logic.partial_equiv`/`logic.equiv` and the receiver is planned `ModelOf`, the owner becomes the inner type: "Only std's marked relations get this coherence rule"), `Check.lean` `Founded.check` (the `relation` carrier swapped to `structuralSource`, around :5236-5243), `Coherence.lean:49-70`. RFC 0044 (design/rfcs/0044-impl-termination.md:153): "Nothing about `ModelOf` is special."
- What: An impl of std's two marked relations for `ModelOf<S>` is treated as owned by `S`'s module and exempt from the "names no associated type" form check. The same impl of any other trait, or of a user relation trait, is rejected (P0109 or P0236). This is a two-lang-item exception with no rule, and it contradicts the RFC's statement. It is how `#[model(derive(PartialEquiv))]` is made to pass.
- Principle at stake: P2; spec authority (RFC 0044)
- Suggested resolution: Either state a general rule (for example, an impl on a structural model is owned by and measured as its source type, for every trait), or have the derive generate impls on an ordinary nominal model type.
- Impact: medium

#### FE-12. Tuple structs are modelled with no spec rule, and chapter 2 says structs have named fields
- Kind: lean-only semantics (spec gap with an internal spec conflict)
- Where: `Resolve.lean:93-96,131-133,241` (`ctor`: a tuple struct is in both namespaces), `Types.lean:355-358`, `Check.lean:2280` (`types.struct.tuple.constructor`: constructor as a function value), `Check.lean:3397` (`types.struct.tuple.literal`), `Check.lean:5005` (`types.struct.fields`). Spec `types.struct` (02-types.md:29: "A struct has named fields"), `syntax.data` (30:217-219, which has the tuple form), `mod.names.struct` (16:84, which covers named-field structs only), `ops.pat.forms` (31:18, which mentions tuple-struct patterns)
- What: The grammar accepts `struct S(T, ..);`, and patterns mention tuple structs. No rule gives their fields (`0`, `1`, ...), their namespace (Lean: both), their constructor's function-pointer use, its visibility, or what happens with logical fields (Lean: a constructor with a logical field cannot be used as a function value). These come from RFC 0025, which is not in the repository. `types.struct` contradicts the grammar. `types.struct.fields` (logical code in field types, `small: @(n < 100)`) is also cited with no rule.
- Principle at stake: spec authority
- Suggested resolution: Accept RFC 0025 (or a successor) with these rules and revise `types.struct` and `mod.names.struct`. Add `types.struct.fields`, or cite `types.struct.dependent`.
- Impact: medium

#### FE-13. Comparisons on tuples, arrays, slices, pointers and `str` are hard-coded, not found as library impls
- Kind: spec-not-followed
- Where: `Check.lean:2911-2927` (`hasComparison`). Spec `gen.std.tuple-impl` (07-generics.md:248-261), RFC 0064
- What: The spec says tuple comparisons are "ordinary library implementations … There is no trusted comparison shortcut", and that arrays, slices, `Option` and `Result` "use ordinary conditional library implementations". The Lean model returns `true` for every integer, `bool`, `char` and raw pointer, accepts tuples up to arity 12 by a numeric cap, decides arrays and slices structurally by element, and gives `str` only `PartialEq`/`Eq`. Only `.adt` goes through `implements`. A std change (for example removing `impl PartialOrd for [T]`) would not change Lean verdicts. The 12 cap duplicates the library's content as a constant.
- Principle at stake: P2; spec authority
- Suggested resolution: Find comparisons for every type through the trait solver against std's impls (lang items `cmp.*`), and keep built-in shortcuts only for spec builtins whose impls live in `std::prim`.
- Impact: medium

#### FE-14. Impl termination: three versions of `core.check.impl.founded` live side by side, the reference adds a depth cap, and P0247 is implemented twice
- Kind: decision conflict / lean-only semantics
- Where: Spec 17-generic-declarations.md:90-103 (size-change analysis; "A resolution depth limit is not the acceptance rule"). Spec 44 (form-based; "runs no other termination analysis, and no limit on depth is a rule of the language"; header: "None is implemented yet"). `Check.lean:5183-5288` (`Founded`, which implements chapter 44). `Check.lean:4658-4676` (`holds`, with fuel; called with `257` at :4703 and :5324; running out of fuel gives `false`, which gives P0225). `GenericQueries.lean:331-345` (`requiresItself`, which throws) and `Check.lean` `Founded.acyclic` (P0247): two implementations of `core.check.trait.acyclic`. `lean/Proverb/Check.lean:1966` still runs size-change `checkResolutionTermination`. `lean/LOG.md:510-513` says GenericQueries "validate[s] … size-change termination".
- What: The reference implements chapter 44, while chapter 44 says it is unbuilt and chapter 17 still states the size-change rule. The older Proverb model runs size-change, so the two Lean models check different rules. `holds` gives up after 257 levels and rejects. Under RFC 0044 a deep but founded goal (a type of size above 257) is valid, so this is a hidden depth limit, which both chapters forbid. Two separate trait-acyclicity checks is a duplicated analysis.
- Principle at stake: spec authority; P3 (no analysis run twice); P4
- Suggested resolution: Move the chapter 44 revision into chapter 17 and mark chapter 44 built. Retire size-change in `Proverb/Check.lean` or state why it remains. Bound `holds` by the goal's size measure instead of a constant. Keep one acyclicity check.
- Impact: medium

#### FE-15. Configuration selection and derive expansion are not modelled in the resolve/type pipeline
- Kind: spec-not-modelled
- Where: `compiler/xtask/src/reference.rs:184-200` (the reference gets "syntax after selection and expansion"). `Organization/Source.lean:1-60` and `Organization/Features.lean` model `cfg` only over abstract JSON predicates. No `cfg` handling in `Resolve.lean`/`Types.lean`. Spec `cfg.*` (19-configuration-and-tests.md), `mod.names.collision` ("Inactive configuration branches contribute no declarations"), `cfg.placement` (RFC 0050 C1′), decision 12 (expansion separate from resolution)
- What: The oracle trusts the Rust compiler for which declarations exist and for what derives produce. A wrong `cfg` selection or derive template in Rust gives Lean wrong input, and Lean still agrees with Rust. The `Organization` model checks predicate evaluation and placement on its own inputs, but is never applied to the trees `Resolve` consumes.
- Principle at stake: P4 (independent oracle); P6
- Suggested resolution: Apply `Organization.evaluate` and selection to the CST before `Resolve.build`, or at least compare the selected item set independently. Record the trusted boundary in LOG.md.
- Impact: medium

#### FE-16. Decision 3 cycles are caught by the Core checker (P0900), not by the frontend
- Kind: spec-not-modelled / decision conflict
- Where: `issues/chapter13-migration-expectations.md` M1-41, M1-124 ("Both cycles currently get P0900. A scratch mutual-trait cycle gets P0312."). `GenericQueries.lean:213` (any impl with a `where` clause raises "unrepresented implementation requirements", so the query model does not cover it). Spec `gen.recursion` (17-generic-declarations.md:81-88: "Unchanged-type runtime recursion is allowed"). Decision 3, decision 12
- What: Decision 3 asks for cycles through the same receiver and through growing wrappers to be rejected, across traits, "explain[ing] the relevant call chain". No frontend reference model does this. Rejection happens in Core, with "the input is not valid checked core" (P0900). That is a Core-only rejection (against P3: the Core checker only checks) with a message meant for compiler bugs (against decision 12). The spec has no rule for decision 3. Read literally, `gen.recursion` allows unchanged-type recursion, which the decision rejects for witness selection; the scope of each needs stating.
- Principle at stake: P3; P7/decision 12; spec authority
- Suggested resolution: Write the decision 3 rule (dictionary or witness cycles) into chapter 17 next to `gen.recursion`, model it in the frontend reference with a source diagnostic, and treat P0900 for it as a bug.
- Impact: medium

#### FE-17. Decision 7 (`ops.reachable`, P0255) has no spec rule, and the diagnostic records no terminator
- Kind: spec-not-modelled + small divergence from the decision
- Where: `Check.lean:2333-2360` (`blockInner`). Ledger M1-127 ("Spec text for `ops.reachable` goes in the design PR"). Decision 7
- What: Rejecting unreachable statements is enforced with no spec rule. The Lean model has these readings: reachability means a statement's type is `!` (so `while true {}` can finish); bare `;` statements and item declarations are exempt; one report per block. Decision 7 says to "point to the terminator where possible", but Lean reports only the unreachable statement's node and keeps no reference to the statement that diverged.
- Principle at stake: spec authority; P7
- Suggested resolution: Add `ops.reachable` to chapter 6 with these readings, and carry the terminator as a secondary location.
- Impact: medium

#### FE-18. `gen.impl.no-blanket` is not modelled
- Kind: spec-not-modelled
- Where: No check in `Resolve`/`Types`/`Coherence`/`GenericQueries`/`Check` (no `blanket` anywhere apart from unrelated `specialized` in `Usefulness`). Spec `gen.impl.no-blanket` (07-generics.md:124-127)
- What: `impl<T: A> B for T` is not rejected by the reference, and the "derived trait, exactly one blanket implementation" exception is not modelled. `Coherence.overlap` would only catch a blanket impl that overlaps another impl of the same trait.
- Principle at stake: spec authority
- Suggested resolution: Add the check, with the derived-trait exception, beside `coherenceErrors`.
- Impact: medium

#### FE-19. Built-in form inventory: the parser accepts forms outside `builtin.syntax`
- Kind: lean-only semantics / spec drift
- Where: `Parse/Grammar.lean:401-411` (`forms`: includes `assume`, `decide`, `matches`), `:1710-1712` (`prove` with an optional `!`). Spec `builtin.syntax` (20-builtin-forms.md:5-18, a closed list) and `syntax.expr.builtin` table (30:410-425)
- What: `decide!` exists only through decision 1 and ledger M1-128 ("Spec text for `logic.decide` goes in the design PR"). `matches!` is from RFC 0039 (accepted), but chapter 20's closed list and chapter 30's table were not updated. `assume!` comes from RFC 0011, whose status is "proposed", though `trust.assume.local` is already in chapter 11. `prove (..)` without `!` parses. The closed list `builtin.syntax` therefore does not match what the reference accepts.
- Principle at stake: spec authority
- Suggested resolution: Add `decide!` and `matches!` to `builtin.syntax` and `syntax.expr.builtin`, settle RFC 0011's status, and decide whether bare `prove (..)` remains.
- Impact: low-medium

#### FE-20. Trusted body marker refused in std
- Kind: lean-only semantics
- Where: `Resolve.lean:1176-1181` (`.source => if hasBody then standard || c.inHeader else !standard`). Spec `mod.std.trusted` (16-modules.md:452-460: "RFC 0011 also permits a source function in any package to mark its checked body with `trusted "reason"`")
- What: A std function with a body and a `trusted "reason"` note is rejected. The spec's "any package" includes std.
- Principle at stake: spec authority
- Suggested resolution: Allow it in std, or state the restriction in `mod.std.trusted`.
- Impact: low

#### FE-21. Cited rule ids that do not exist (beyond the leads above)
- Kind: lean-only semantics (citation drift)
- Where: `Resolve.lean:1408` (`ops.match.let-chain`; let-chains are part of `ops.match.if-let`, 31:235-258). `Organization/Modules.lean:266` / `Checks.lean:286` (`mod.prvb` is a file name, fine).
- What: `ops.match.let-chain` is cited, but the rule is a paragraph of `ops.match.if-let`. This is minor, but `pr-check`-style tracing cannot match it.
- Principle at stake: spec authority (traceability)
- Suggested resolution: Cite `ops.match.if-let`, or split the let-chain paragraph into its own rule id.
- Impact: low

#### FE-22. Stale status lines in the spec for rules the reference implements
- Kind: decision conflict (documentation)
- Where: 36-proposed-comparison-chains.md:5 ("None is implemented yet"), while `Parse/Grammar.lean:1444-1472` implements `ops.compare.chain`. 44-proposed-impl-termination.md:5, while `Check.lean` `Founded` implements it. 30-proposed-surface-grammar.md:13-16, which calls RFC 0029 "proposed" (it is accepted) and RFC 0027 "accepted" (it is not in the repo).
- What: Readers of the normative chapters get the wrong picture of which version of a rule is in force. This matters most for chapter 17 against chapter 44 (finding 14).
- Principle at stake: spec authority
- Suggested resolution: Update the headers and move built chapters into their target chapters as each header promises.
- Impact: low

---

Checked and found consistent (no finding): lexer keywords and marks against `syntax.lex.names`/`marks`; comparison-chain direction and `!=` rejection (`ops.compare.chain`); `Usefulness` against `ops.match.exhaustive`/`unreachable` (char surrogates excluded, `usize`/`isize` given an unbounded domain); `ContractLookup.select` against `fn.contract.find.choice` (unnamed and newest first, explicit places reserved); decision 10 (`pow2` not in the Lean prelude); the prelude table against `mod.prelude` (including `Drop`); RFC 0068 numerals (`types.logical.snapshot.int` in Check); RFC 0073 (`mod.method.clash` in Check); RFC 0045 (`types.decl.finite`, P0248).


### LEG: Older Lean models outside CoreSpec


Scope: `lean/Proverb/*.lean` outside `CoreSpec/` (Check, Syntax, DeedSteps, AuthSet,
ProofJoin, ProofLoop*, ProofControl, ProofKernel, TypedPostcondition, TypedRequirement*,
Dyn, Generic*, LogicalWitness, RuntimeModel, EnumModel, RecordEdit, SharedProjection,
LifetimeCharter, SourceFactScope, TermStore, Fuzz), `lean/RULES.tsv`, `lean/lakefile.toml`,
against spec ch03, 04, 08, 09, 10, 11, 18, 23, design/TRUST.md, RFCs 0003, 0010, 0012/0053, 0017.
Commit 2dbde71. Read-only: nothing was built.

#### Wiring summary (question 1)

Every file in scope is still wired in. None is dead code.

| Group | Files | How it is wired | Status |
|---|---|---|---|
| Legacy pre-ch13 Core oracle | Syntax, Check, DeedSteps, Dyn, Fuzz, GenericInstantiation (+ Litmus, GenericLitmus, *Litmus) | `Proverb.lean` imports them (lakefile `defaultTargets = ["Proverb"]`). The `litmus` exe (`Main`), CI step "The model's litmus" (ci.yml:152), `export litmus` writes `litmus-core/*.json` with `checkProgram` verdicts and the `Dyn.runMain` outcome (Export.lean:468-478, 557-566), and `export fuzz`. `cargo xtask diff-core --fuzz 20000` (ci.yml:168; xtask/src/main.rs:1165-1256) compares the compiler's **legacy** `proverb_core::check_program` (crates/core/src/check.rs) against these files. The compiler still calls that checker from `erase::Checked::new` (crates/erase/src/lib.rs:96). | Legacy duplicate of CoreSpec, still the CI oracle for the legacy Rust checker |
| Legacy certificate layers | TypedPostcondition, RecordEdit, ProofLoop, ProofLoopTrace/Source/Exit/Head/Condition/SharedExit, ProofJoin, ProofControl, SourceFactScope | Check.lean imports TypedPostcondition, ProofLoop and DeedSteps. Reference/ProofPlan, ProofControl, ProofLoop and SourceFactScope import them. The exes `proof-plan`, `proof-control`, `proof-loop` and `source-fact-scope`, plus `diff-proof-*` (ci.yml:171-180), compare them against `proverb_core::typed_postcondition::*` and `source_fact_scope`. `compiler/crates/elab/src` still imports the Rust twins (grep: elab/src/lib.rs, logic.rs, lower.rs, replay.rs). | Live, built on the legacy `Syntax.Program` |
| Generics | GenericTypes → Resolve → Termination → Environment → Calls → Declarations → Instantiation, GenericHead | Dyn and Check import them. Reference/Coherence imports GenericHead and Reference/GenericQueries imports GenericDeclarations. | Live, shared with the Reference frontend |
| Shared with CoreSpec | ProofKernel, TermStore, RuntimeModel, EnumModel, LogicalWitness | CoreSpec/Exported imports ProofKernel. CoreSpec/TermStore imports TermStore. CoreSpec/Kernel imports RuntimeModel and EnumModel (it uses only `project`, `marker` and `integerSnapshot`, Kernel.lean:456-459, 1971-1982). CoreSpec/Deeds imports LogicalWitness (`charterInterface`). CI runs `diff-proof` and `diff-store`. | Live infrastructure, not legacy |
| Stand-alone proofs | AuthSet, LifetimeCharter, SharedProjection | Only `Proverb.lean` and BorrowedCaseTests import them. They are theorems, not oracles. | Live and checked on every build, but no tool consumes them |

LOG.md:1151-1203 states the intent: `CoreSpec.Exec` is meant to replace `Check.lean`. It also counts that 1123 of the 1450 litmus programs use forms chapter 13 lacks, and 715 rest on search or matching. `issues/retire-pre-chapter13.md` keeps "Remove obsolete implementations" open.

---

#### LEG-1. Two parallel executable models of chapter 13 Core (Check.lean vs CoreSpec), both CI oracles
- Kind: decision conflict
- Where: lean/Proverb/Check.lean:1-8 (header says "The ownership checker of chapter 13"), Check.lean:1890 `checkProgram`; Export.lean:468, 557-566, 595-601; .github/workflows/ci.yml:152-168; compiler/xtask/src/main.rs:1165-1256; lean/Proverb/CoreSpec/{Rules,Exec,Kernel}.lean; LOG.md:1151-1203; RULES.tsv rows 3-17
- What: The repo has two executable Core checkers that both claim the rules of ch13. (1) `Check.lean`/`Syntax.lean`/`Dyn.lean` work on a different syntax: implicit joins, untyped `Term`, search-based facts, lifetime intrinsics. (2) `CoreSpec` follows the chapter's syntax. Each has its own Rust twin (`crates/core/src/check.rs` vs `crates/core/src/chapter13`) and its own CI corpus (`litmus-core`, 1450 files, vs `litmus-chapter13`, 1715 files). There are also two run-time interpreters, `Dyn.lean` and `CoreSpec.Run`. RULES.tsv attributes every `core.check.*` and `core.dyn.*` rule to the legacy files only. The two models can and do disagree: see the loop, join and `core.syntax.none` findings below.
- Principle at stake: P4 (single oracle), spec authority
- Suggested resolution: Make CoreSpec the only ch13 oracle. Repoint RULES.tsv at CoreSpec. Retire `Check.lean`/`Dyn.lean`/`Fuzz.lean` and the `diff-core` legacy leg together with `crates/core/src/check.rs`, as `retire-pre-chapter13.md` plans. Until then, mark Check.lean's header and RULES rows "legacy, pre-ch13".
- Impact: high

#### LEG-2. Check.lean contradicts `core.syntax.none`: search, implicit logical arguments and lifetime knowledge inside the checker
- Kind: spec-not-followed
- Where: Check.lean:1383-1386 (`let_` proved by `Term.provable`), :259, :267, :662, :756-762, :987, :1318 (bounds, division, call preconditions and pack invariants proved by search); Syntax.lean:480-500 (`provable`), :991 (`lparams` "found by matching the permission arguments"), Check.lean:555-569 (`matchT`); Check.lean:1621-1720 (lifetime intrinsics, `aliveStake`, `$held referent`, `pairedIntrinsic` scopes); spec/13-core.md:271-276 `core.syntax.none`; spec/10-lifetimes.md:5-9
- What: `core.syntax.none` says the Core has no holes, no implicit search for permissions, and knows no lifetime, reference or lending. The legacy checker breaks all three. It discharges every proposition by a built-in search (`provable` → `Lin.linear`) instead of checking a proof term. It infers a callee's logical parameters by one-way matching of permission types. It validates a fixed set of lifetime intrinsics (`beginSharedLifetime`, `endMutableLifetime`, …) whose meaning it knows. The certificate layers (TypedPostcondition.lean:6-9, ProofLoop.lean:3-10) also *derive* the obligation from the body inside the checker. That is verification-condition generation, not checking.
- Principle at stake: P3 (Core only checks), spec authority
- Suggested resolution: No change to the spec. Mark these files as a pre-ch13 model and stop treating them as evidence that ch13 rules are "modelled" (see RULES.tsv below).
- Impact: high

#### LEG-3. Loops and joins are modelled differently from `core.check.loop` / `core.check.join`
- Kind: spec-not-followed
- Where: Syntax.lean:802-847 (`loop (l) (body)`, `brk (l)`, `cont (l)`, no `join` statement); Check.lean:1343-1366 (two-pass loop), :889-899 (`joinSym`), :1362 ("the state does not settle (limit of this model)"); SourceFactScope.lean:279-300 (a copy of the same algorithm); spec/13-core.md:760-793; issues/m1-owner-decisions.md decisions 6 and 11
- What: The spec's loop is an explicit join point with listed places and parameters, `continue L(t..)` and `break L(t..)`. Check.lean has no loop signature and no arguments. It checks the body once to find the locals that change, then checks it again with those locals freshened. If the state still differs, it rejects with a model limit that no spec rule states. Every loop is checked twice, so nested loops cost 2^depth. Joins are implicit: `joinSym` keeps `x.facts.filter y.facts.contains`, a structural intersection done in Core. Decision 6 instead puts the intersection in elaboration, which supplies "explicit evidence to existing Core join parameters". RULES.tsv lists `core.check.loop` and `core.check.join` as "modelled" by this code.
- Principle at stake: spec authority, P3, P5, P4
- Suggested resolution: Point both RULES rows at CoreSpec (`Rules`/`Exec`). Treat the legacy behaviour as non-normative. If the legacy checker must live longer, record the two-pass loop and its "does not settle" rejection in LOG.md as a non-spec limit.
- Impact: high

#### LEG-4. `Alive`, `Dead`, `Deed` and the reference shape are recognised by name in the legacy checker, and they disagree with std
- Kind: lean-only semantics
- Where: Check.lean:1621-1624 (`aliveStake k = .perm "Deed" (.app (.const "std::lifetime::exclusive stake") k)`, `deadLifetime = .const "std::lifetime::Dead"`), :1626-1636 (`referencePointee` requires the fields to be exactly `[("pointer", .ptr t)]`), :1652 (`$held referent`); Rust twin compiler/crates/core/src/intrinsics.rs:5-30, 101; std/lifetime/lifetime.prvb:15-31 (`Ref { pointer, captured: ModelOf<T> }`, `#[attr(Lang{item:"alive"})] perm Alive(k)`); spec/10-lifetimes.md `life.types`, `life.shared-model`; RFC 0010
- What: Legacy Core identifies the lifetime capability by a constant's *spelling* ("std::lifetime::exclusive stake") under a permission named "Deed". It identifies a reference struct by a field *named* `pointer` that must be its only field. std now declares `Alive` as a nominal `perm` tied to a lang item, and declares `Ref` with two fields (`pointer`, `captured`) per RFC 0010. So the legacy intrinsic validation would reject the real std `Ref` as an intrinsic carrier: `referencePointee` returns `none` because the field list is not a singleton. The legacy model of a reference's model is an uninterpreted `$held referent`, not the `captured` field.
- Principle at stake: P2 (meaning never from names), P4
- Suggested resolution: Do not port this to CoreSpec. Retire it with Check.lean. Until then, note in LOG.md that the legacy intrinsics model a pre-RFC 0010 `Ref`.
- Impact: high (user-visible meaning differs between the two oracles. Only legacy fixtures are affected.)

#### LEG-5. RULES.tsv rows point at functions that do not exist
- Kind: spec-not-modelled
- Where: lean/RULES.tsv rows `ops.using` (Check.lean lend, unlend), `ops.using.deed` (unlend, checkReturn), `ops.using.key` (lend), `life.lend` (lend), `life.lend.final` (unlend), `life.alive-explicit` (Check.lean deref)
- What: `grep -n "def lend\|def unlend\|def deref"` finds nothing anywhere in lean/. Check.lean has `enter`/`release` (`core.check.enter`) but no `using` or lending functions, and nothing about `&Alive(k)` for a deref. By `core.syntax.none` and `life.rules`, these six rules belong to std declarations plus elaboration, not to Core. The rows claim modelling that does not exist.
- Principle at stake: spec authority, P1
- Suggested resolution: Delete the six rows. Or repoint them at what actually tests them: CoreSpec `core.check.enter` fixtures or the litmus `life-lend/*` programs, with status `tested`.
- Impact: medium

#### LEG-6. RULES.tsv lists only legacy code, and nothing in CoreSpec
- Kind: decision conflict
- Where: lean/RULES.tsv (41 lines; every `core.*` row cites Check.lean or Dyn.lean); CoreSpec cites `core.check.move` in 5 files, `core.check.join` in 7, `core.check.enter` in 5 (grep)
- What: The ledger of modelled rules records the oracle that is to be retired and omits the one meant to be authoritative. `core.check.element`, `core.check.apart`, `core.check.call.part`, `core.check.closure`, `core.any.*` and the other CoreSpec rules have no rows. Other rows are loosely sourced: `core.ctx.initialized` says "pack and operands (represented active fields only)", and `types.zero-size` cites "runtime IR/C tests", which is not Lean. `perm.rules` is marked `proved` by Ledger.lean, but TRUST.md:30 still says the proof covers only "the existing nonempty-ledger formulation". Ledger.lean:15-18 and :44-45 already include `valid_empty` and an invariant over empty lists, so either RULES or TRUST.md is stale.
- Principle at stake: P4, spec authority
- Suggested resolution: Regenerate RULES.tsv from CoreSpec citations. Add a `legacy` status or drop the Check.lean rows. Update TRUST.md `trusted.deeds` to match Ledger.lean.
- Impact: medium

#### LEG-7. `Deed::cast` (and the legacy `transfer` step) is trusted but not listed as trusted
- Kind: decision conflict
- Where: DeedSteps.lean:623-635 (`.transfer` built-in step), Syntax.lean:768; CoreSpec/Deeds.lean:166-198 (`trusted := rules ++ [("Deed::cast", cast)]`); std/perm/perm.prvb:64-67 (`pub trusted ... logic fn cast`); design/TRUST.md `trusted.deeds` (six rules); spec/08-permissions.md `perm.rules` ("the whole trusted interface to deeds"), `perm.index-eq` ("A library function `cast` exists"); spec/16-modules.md:452-457 `mod.std.trusted`
- What: `perm.rules` and TRUST.md say the six deed rules are the whole trusted interface. `mod.std.trusted` says every bodiless std function is one of the TRUST.md rules. Yet std declares `cast` as `trusted`, CoreSpec adds it to the trusted signatures, and the legacy DeedSteps has a primitive `transfer` statement that does the same job. Cast is derivable from `Eq.rec` and so is sound. It is still a trusted step that the trust model does not list. The CoreSpec rule table is keyed on the spellings `"Deed::create"` and others ("under the names `std` gives them"), not on lang items.
- Principle at stake: spec authority (TRUST.md), P2, P1
- Suggested resolution: Either give `cast` a checked body (rewrite by `Eq.rec`) and drop the trusted marker, or add it to TRUST.md `trusted.deeds` and to `perm.rules`. Key the CoreSpec table on the lang items `deed.*`.
- Impact: medium

#### LEG-8. `linear` limits and facts differ from `logic.hole.linear`
- Kind: spec-not-followed
- Where: Syntax.lean:251-256 (`maxRows := 256`, `maxSplits := 16`), :485-492; LOG.md:417-474; spec/05-logic.md:312-346 (`logic.hole.linear`, "At most 32 facts and 32 atoms"; "Each `Nat` atom also has the fact `0 <= x`"; pow2, div and mod facts); issues/linear-procedure-scope.md (open)
- What: The legacy procedure caps rows (256) and splits (16), not facts and atoms (32/32). It takes no atom to be non-negative (LOG.md:438), while the spec gives every Nat atom `0 <= x`. It has no pow2, div or mod facts. It runs inside the Core checker, not as elaboration's hole filler. RULES.tsv still says `logic.hole.linear modelled Syntax.lean Lin.linear`. So the Lean "oracle" and the spec answer differently on, for example, `a <= a + b` over Nat.
- Principle at stake: spec authority, P3
- Suggested resolution: Repoint the RULES row to the elaboration-side implementation that follows the current text, or mark the legacy `Lin` as a pre-spec reading. Close linear-procedure-scope.md against the current spec text.
- Impact: medium

#### LEG-9. The legacy interpreter gives trusted functions meaning by name prefix
- Kind: lean-only semantics
- Where: Dyn.lean:328-351 (`accessTrusted`: `f.startsWith "lend"`, `"Ref.deref"`, `"RefMut.deref"`; `scopeTrusted`: `"Lending.enter"`, `"LendingMut.enter"`, `"Lending.exit"`)
- What: Any trusted accessor whose name begins with `lend` runs as "return the address of the argument". `Lending.enter*` runs as "make a reference to the place". The run-time semantics of the lifetime library thus come from spellings. `Dyn.runMain` produces the `outcome` field of every `litmus-core` fixture (Export.lean:476).
- Principle at stake: P2
- Suggested resolution: Retire with Dyn.lean. If kept, select by `Intrinsic` or lang item as `callIntrinsic` (Dyn.lean:353-359) already does.
- Impact: medium

#### LEG-10. SourceFactScope duplicates the legacy loop and join algorithm and runs the checker twice
- Kind: lean-only semantics
- Where: SourceFactScope.lean:279-300 (a copy of Check.lean:1343-1366), :339-345 (`Proverb.checkFn` and then `run` over the same body), :392-395 (`checkTarget` runs `Proverb.checkProgram` on the whole program, then `checkFn` again on the target)
- What: Source fact scoping re-implements the two-pass loop fixed point and the "does not settle" limit. It runs the full ownership check of the target function twice: once inside `checkProgram`, once in `checkFn`, and then a third body walk. The model is therefore two copies of one rule that can drift. The Rust twin compared by `diff-source-fact-scope` copies the same shape.
- Principle at stake: P4, P3 ("never run a costly analysis twice"), P5
- Suggested resolution: When moving to CoreSpec, express lexical fact visibility as elaboration metadata over one Core check. Do not port this layer as a second walk.
- Impact: medium

#### LEG-11. `&R` logic parameters ("snapshot-only") against RFC 0010 and ch03/ch05/ch08/ch18
- Kind: decision conflict
- Where: Syntax.lean:991 (`lparams : List String`, no type or mode), :673-677 (`LArg.shr` only for permissions); TypedPostcondition.lean:291-314 (`entryOperand`: `.shr (.loc x)` ↦ `.copy (.loc x)`); DeedSteps.lean:474, :506-528 (a `.shr` deed is borrowed authority); spec/03-values-and-places.md:14-21 `values.modes.meaning`; spec/05-logic.md:442-452 `logic.capture` (bare `x` is the *model*; `snap!(x)` is the snapshot); spec/10-lifetimes.md:44-50 `life.shared-model`; spec/08-permissions.md:96-104 `perm.rules.validate-two.borrowed`; spec/18-proposed-fungible-contracts.md:16-35 (`same(a: &Self, b: &Self)`, `perm.fungible.same.kind`); issues/fungible-law-call-kind.md (decided 2026-12-06)
- What: I found no record of the owner's recent "`&R` logic parameter is snapshot-only" decision anywhere in spec/, design/, issues/ or LOG.md. It is therefore not nameable from the repo. The legacy Lean cannot express it either way, because logical parameters there have no type and no mode. Where the legacy code meets `&` it splits two ways. (a) A shared *runtime* argument is read as a copy of its current value (TypedPostcondition), which fits snapshot-only, `values.modes.meaning` ("whether a pointer or a copy is passed is not observable") and RFC 0010 (a `Ref` carries the referent's snapshot model taken at creation). (b) A shared *permission* argument is a borrow that keeps authority (DeedSteps; Validate-two borrowed). The spec needs (b): `Fungible::same(a: &Self, b: &Self)` on an abstract `T` is a permission step under the 2026-12-06 decision, and Validate-two takes `&Deed`. A blanket "snapshot-only" reading would make those signatures meaningless. There is also an unresolved mismatch with `logic.capture`: bare `x` in logic denotes the *model*, so a snapshot-only `&R` parameter would denote `Snap<R>` where users read `ModelOf<R>`.
- Principle at stake: P1, spec authority
- Suggested resolution: Record the decision as an issue or a ch05 rule. Limit it explicitly to non-permission `R` (permission-typed `&R` stays a borrow, as ch08 and ch18 require). State whether a bare use of the parameter means `snap!` or `model!`.
- Impact: medium

#### LEG-12. The legacy RuntimeModel does not give `ModelOf<Ref<k,T>> = ModelOf<T>`
- Kind: spec-not-followed
- Where: RuntimeModel.lean:37-41, :97-103 (a shared or mutable reference struct is modelled structurally from its fields), :104-115 (`.ptr` falls to "this runtime type is not represented"); RFC 0010 "Interactions" (`ModelOf<Ref<k, T>>` is `ModelOf<T>`); spec `life.shared-model`
- What: In the legacy certificate path, a `sharedReference` struct gets the product of its field models. The pointer field then fails, so a typed postcondition over a `Ref` parameter is not representable rather than equal to the referent's model. CoreSpec uses only `project`, `marker` and `integerSnapshot` from this file, so the gap is confined to the legacy oracle. It does mean the legacy oracle cannot check RFC 0010 programs.
- Principle at stake: spec authority, P4
- Suggested resolution: Retire with the legacy path, or special-case by the `ref` lang item, not by name, if the legacy path must check RFC 0010 fixtures.
- Impact: low

#### LEG-13. Lifetime proofs exist but TRUST.md says "Assumed", and they are built on the legacy interpreter
- Kind: decision conflict
- Where: LifetimeCharter.lean:11-140 (End, Dead and no-revive theorems over a `Piece` charter); SharedProjection.lean:1-80 (Project over `Dyn.StorageAddress`); design/TRUST.md:38 `trusted.lifetimes` "Discharged by: Assumed"; std/lifetime/lifetime.prvb:84-95 (`State` charter, same shape as `Piece`)
- What: Parts of `life.rules` (End, Dead persistence, Project's path selection) are proved in Lean, but the trust table does not cite them. SharedProjection's theorems are about `Dyn.lean`'s storage addresses. When Dyn is retired these proofs lose their subject, and CoreSpec.Run has no counterpart.
- Principle at stake: P1, P4
- Suggested resolution: Cite LifetimeCharter in TRUST.md `trusted.lifetimes`. Plan to restate SharedProjection over `CoreSpec.Run` before Dyn is removed.
- Impact: low

#### LEG-14. `trusted` with a body: legacy rejects it, while ch11 and ch16 cite a merely proposed RFC 0011
- Kind: decision conflict
- Where: Check.lean:1611-1618 (`checkTrust`: "a trusted declaration needs a reason and no checked body"); spec/11-trust-and-c.md:5-44 (`trust.base`, `trust.assume.local`, `trust.assume.report`); spec/16-modules.md:458-460; design/TRUST.md `assumed.source-sites (RFC 0011)`; design/rfcs/0011-local-proof-assumptions.md (Status: proposed)
- What: Normative ch11 and ch16 text and the TRUST.md assumption table carry RFC 0011's trusted-body and `assume!` rules, although RFC 0011 is not accepted. `trust.no-assume` itself says "RFC 0011 proposes". The legacy model rejects every trusted body, so on this point the spec text is aspirational.
- Principle at stake: spec authority
- Suggested resolution: Either accept RFC 0011 or move its rules into a `NN-proposed-*` chapter and drop `assumed.source-sites` from TRUST.md until it is accepted.
- Impact: low

#### LEG-15. Pre-RFC 0017 vocabulary still appears in diagnostics
- Kind: spec-not-followed
- Where: LogicalWitness.lean:195, :209 ("checked Loc family"), :259, :264 ("Resource location family"); GenericLitmus.lean:4262; RFC 0017 table (Loc → Asset, Resource → Charter)
- What: Error strings still use the retired words. The Rust twins print the same strings, so they can reach users of the legacy path.
- Principle at stake: P7, RFC 0017
- Suggested resolution: Rename to "asset family" and "charter".
- Impact: low

#### LEG-16. Hard caps in the shared ProofKernel and the legacy interpreter
- Kind: lean-only semantics
- Where: ProofKernel.lean:140 (`(List.range 64)` auxiliary recursors `T.rec_k` registered), Dyn.lean:598 (`runMain` fuel 100000), Check.lean:437 (a runtime integer literal outside u32 is rejected in the legacy path)
- What: An inductive with more than 64 nested auxiliary types silently leaves `rec_65…` out of `known`, so names that Lean's kernel accepted become unknown. No spec states this cap. The other two are model limits in the legacy path.
- Principle at stake: P4 (keep the oracle simple, no silent caps)
- Suggested resolution: Enumerate the auxiliary recursors from the environment instead of probing 0..63, or document the cap in LOG.md.
- Impact: low

#### LEG-17. Trait values (ch23/ch25, RFC 0012/0053) and fungible contracts (ch18, RFC 0003) are absent from the legacy model
- Kind: spec-not-modelled
- Where: no `Any`/trait-value form in Syntax.lean (grep); trait values exist only in CoreSpec (TraitValueTests.lean imports `CoreSpec.Kernel.TraitValueLitmus`); no `Fungible` check on `needs`/`gives` in Check.lean
- What: The legacy oracle and its random-program comparison (`diff-core`) cover neither feature. This is expected for a model being retired. It does mean those features have only one oracle, and the 20,000-program fuzz in CI never exercises them.
- Principle at stake: P4
- Suggested resolution: None beyond retirement. Make sure CoreSpec's own random-program comparison covers trait values.
- Impact: low


### RUST: Rust compiler on PR #242: behaviour neither the spec nor Lean states


Scope: `compiler/crates/{core/src/chapter13, elab/src/from_typed*, types, resolve, erase/src/chapter13}`, the new pipeline. The legacy path (`core/src/check.rs`, `core/src/search.rs`, `core/src/linear.rs`, `elab/src/lib.rs`, `elab/src/logic/`, `elab/src/lower/`) is mentioned only where noted. Paths below are relative to `compiler/crates/` unless they start with `spec/`, `lean/`, `issues/` or `std/`.

Note: there is no `READING_JOINS` thread-local in this commit. The only `thread_local!`s are `types/src/record.rs:80` (dependency recording), `core/src/chapter13/terms.rs:968` (serde store) and `resolve/src/package.rs:39` (codec). None of them changes what is accepted.

---

#### RUST-1. The hole search does far more than "exactly three things"
- Kind: lean-only semantics (Rust-only semantics)
- Where: `elab/src/from_typed/search.rs:1154-1254` (`solve`), `:2210-2322` (`derive`); spec `logic.hole` spec/05-logic.md:267-272, `logic.hole.fact` :274-284, `elab.hole` spec/14-elaboration.md:109-112
- What: The spec says a hole "tries exactly three things, in order, and nothing else: a fact …; `compute`; `linear`" (plus the array-length rewrite). `solve` first tries `comparison_iff` and `ordering_prefix`, then the rewrites, then `pow2_equations`, the array lengths, `bounded_numerals`, `derive`, `forward_step`, `equality_step` and `case_values`. `derive` itself chains about 25 more procedures (`:2242-2266`): `equation`, `reflect`, `bool_branch`, `double_negation`, `not_both`, `modus_ponens`, `rewrite` (depth 4, `:2733`), `nat_difference`, `congruence` (`:3239`), `same_constructor`, `same_record`, `cases_along`, `refine`, `contradiction`, `absurd`, `constructors_differ`, `ex_falso`, `complete`, `intro` (introduces the premise of a `==>` goal, `:2634`), `cases`, `bool_split`, `or_cases` and `if_split`. After those come `order` (prelude lemmas `Nat.le_trans`, `Nat.lt_le`, `Nat.sub_le`, `Nat.le_add` chained over up to `ORDER_DEPTH = 3` facts, `:2413-2440`), `opening` (applies the generated theorem `f.unfold`, `:849-871`) and `int_nonneg`. Several of these change which programs are accepted: congruence, `==>` introduction, enum case analysis, the order-lemma chains, and applying `f.unfold`, a library lemma, which `logic.hole.linear.never` rules out for `linear`.
- Principle at stake: spec authority, P1 (the user cannot know or reproduce what search proves), P3 (the knowledge lives in ad hoc procedures and is not stated as built-in facts)
- Suggested resolution: Either restate `logic.hole`/`logic.hole.fact` to list every procedure with its bounds (congruence, intro, case analysis, the order chain, opening) or cut the search to the spec. Make the Lean reference search the oracle for the order of the procedures.
- Impact: high

#### RUST-2. Search opens any `::equiv` head by spelling: derived relations are see-through, but no rule says so
- Kind: Rust-only semantics / decision conflict
- Where: `elab/src/from_typed/search.rs:874-903` (`component_comparisons`: `name.ends_with("::equiv")` → `k.unfold_head`), `:2219-2227` (`derive`: the same suffix test, unfold, then `reflexivity`); `elab/src/from_typed.rs:485-496` (`structural_comparison` logic fns are left out of `source_logic`, so they are transparent); `types/src/typed_out.rs:1246-1253` (`structural_comparison` = a logic fn whose span starts after `expansion.written`); spec `logic.fn.opaque` spec/05-logic.md:59-66, `gen.derive.model.relations` spec/07-generics.md:350-353, `logic.hole.fact` ("never opens a definition")
- What: A logic fn counts as generated purely by byte position: its declaration starts after the end of the written text, in the derive expansion. Such a fn is exempt from `logic.fn.opaque`. The search then unfolds every goal head whose path ends in `::equiv`. The kernel refuses opaque heads, so in effect only generated relations are opened. The owner's decision of 12-15 20:47Z (keep derived relations see-through) is not in the spec, and `gen.derive.model.relations` says nothing about transparency. This is a generated-code privilege that handwritten code cannot have: a user cannot write an equally transparent `equiv`, and there is no `open logic fn` (RFC 0063 is not in the repo). It also conflicts with "derives only through macros" (P6): a macro's output should be ordinary code, yet here generated code has a different opacity. The trigger is the `::equiv` member name, not the lang item `logic.partial_equiv`.
- Principle at stake: P2 (name suffix), P6, P1, spec authority
- Suggested resolution: Add a rule (in `gen.derive.model.relations` or RFC 0063) saying that derived relations are transparent, and give users the same means (`open logic fn`). Key the unfolding on the impl of the `logic.partial_equiv` lang item, not on the `::equiv` suffix.
- Impact: high

#### RUST-3. Search hard-codes `std::cmp::Ordering.model` for lexicographic comparisons
- Kind: Rust-only semantics
- Where: `elab/src/from_typed/search.rs:973-1047` (`ordering_prefix`: `rec != "std::cmp::Ordering.model.rec"`, `konst("std::cmp::Ordering.model")`), `:1052-1150` (`comparison_iff`), called at `:1196`; `std/cmp/cmp.prvb:7` (`enum Ordering` has no lang attribute)
- What: For derived or tuple `PartialOrd`/`Ord` contracts, search has a dedicated procedure. It eliminates the `Ordering` model's recursor, joins the proofs of the equal prefix and transports refutations along constructor facts. The procedure is selected by the literal path `std::cmp::Ordering.model.rec`, and `Ordering` is not a lang item. No spec rule describes it. Renaming or moving `Ordering` would silently change which comparison contracts are proved.
- Principle at stake: P2, P3, spec authority
- Suggested resolution: Make `Ordering` a lang item and state the lexicographic step as a built-in fact or a library lemma that the derive macro emits. Better, have the derive emit the proof so that search needs no special case.
- Impact: high

#### RUST-4. `pow(2, n)` → `pow2(n)` rewriting unfolds library fns up to two layers
- Kind: Rust-only semantics
- Where: `elab/src/from_typed/search.rs:1659-1910` (`pow2_equations`, `k.unfold_head` at `:1767` and `:1849`, a `for _ in 0..2` layer loop at `:1755`, an `Eq.refl` "read through body" equation at `:1885-1900`); `elab/src/from_typed.rs:643-646` (the `pow` lang item), `:2872` (`pow2_lemma` = `"{pow}.pow2"`); spec `logic.hole` and `logic.hole.linear.never` spec/05-logic.md:383-386
- What: When the context mentions the prelude's `pow2`, search finds `pow(2, n)` occurrences, including ones one or two layers inside other library fns, which it finds by unfolding those fns' heads. It then rewrites goal and facts along the theorem `pow.pow2` and along `call = body` equations. This opens definitions, which `logic.hole.fact` and `linear` both forbid, and it depends on the name convention `<pow>.pow2` for the generated theorem. None of it is in the spec. Decision 10 says "keep arithmetic reasoning independent of source imports"; this procedure is how that is achieved, but its depth (2) and its unfolding are unstated.
- Principle at stake: spec authority, P1, P3
- Suggested resolution: State in `logic.hole` that `pow(2, n)` is identified with `pow2(n)` by the lang item's theorem. Drop the body-unfolding layers, or state them with their depth.
- Impact: medium

#### RUST-5. `linear` adds built-in atom facts that `logic.hole.linear.facts` does not list
- Kind: Rust-only semantics
- Where: `elab/src/from_typed/linear.rs:1138-1203` (`nat_facts`), `:1205-1260` (`sequence_length_facts`), `:1082-1123` (`normal`: snapshot field projection, and `std::logical::pow2` at a numeral recognised by path at `:1110`); spec `logic.hole.linear.facts` spec/05-logic.md:328-346 ("No other call is computed")
- What: Besides the facts the spec lists (`0 <= x`, `pow2(numeral)`, div/mod), `linear` also adds the following for each atom: an integer snapshot's range bound through `PSigma.snd` (for example `x <= 2^32-1`); a defined variable's value (`core.ctx` let-definitions, by `Eq.refl`); a field of a defined variable's model reduced by iota; `PSigma.fst (PSigma.mk x p) = x`; slice/array length facts from the sequence snapshot's refinement; and `Int.toNat(subNatNat m s) + s = m` when search's `order_le` proves `s <= m`. The last one runs the `order` search inside `linear`. All of these change which goals are proved. The user cannot name them (P1), and they are not in the spec or, as far as `RFC 0047` goes, in the Lean model.
- Principle at stake: spec authority, P1, P3
- Suggested resolution: List these facts in `logic.hole.linear.facts`, or move them into built-in facts that the context states explicitly (for example, have the snapshot introduce `x_bound : x <= MAX`).
- Impact: high

#### RUST-6. `linear` failures lose the reason; the required diagnostic is not produced
- Kind: spec-not-followed
- Where: `elab/src/from_typed/linear.rs:40-54` (`GaveUp` carries the reason), discarded by `.ok()` at `elab/src/from_typed/search.rs:153, 2280, 2286-2293, 2906`; `core/src/chapter13/check.rs:616-622` (generic `ElabHole`); `elab/src/diagnostics.rs:273-277` ("no fact in scope proves what this needs"); spec `logic.hole.linear.fail` spec/05-logic.md:388-401, `elab.hole` spec/14-elaboration.md:109-112 ("fails with the goal and the known facts")
- What: The spec requires the error to name the goal, list the facts considered, give the reason (which cap and its value, the non-linear terms, an inexact elimination, or not implied) and suggest `by`. The Rust code builds the reason, then throws it away. Users get one fixed message with neither the goal nor the facts.
- Principle at stake: spec authority, P7 (the related obligation that diagnostics connect to failing obligations, decision 12)
- Suggested resolution: Carry `GaveUp` and the considered facts through `Search::solve` (return a `Result`) into `CoreError.cause` and render them.
- Impact: medium

#### RUST-7. `linear` has a fifth cap ("coefficient bits" = 512) the spec does not list
- Kind: Rust-only semantics
- Where: `elab/src/from_typed/linear.rs:33-35` (`BITS = 512`), `:131`, `:354`, `:784`, `:832` (`GaveUp::Cap("coefficient bits", 512)`), `:1112`, `:1695` (`pow2(e)` evaluated only for `e <= 512`); spec `logic.hole.linear.facts` :345-346, `.split` :348-352, `.method` :354-371, `.fail` :393-394 (caps are "facts, atoms, splits or rows")
- What: The 32/32/3/256 caps match the spec (`linear.rs:29-32`). A further cap makes the procedure give up when any coefficient or constant exceeds 512 bits, and stops `pow2(e)` for `e > 512` from being read as a numeral. Neither is stated. The legacy `core/src/linear.rs` says that numbers have "no limit on their size" (`:15`).
- Principle at stake: spec authority
- Suggested resolution: Add the bit cap to `logic.hole.linear.method` and `.fail`, or remove it.
- Impact: low

#### RUST-8. Core's checker does the hole filling, and the spliced result is not re-checked
- Kind: Rust-only semantics / decision conflict
- Where: `core/src/chapter13/check.rs:291-316` (`Checker.search`, `fills`, `splices`, `defines`), `:411-447` (`trait Search` with `solve`/`complete`/`common`), `:572-633` (`term_here` calls search, then `k.check`), `:2372-2400` (`placeholder`: a join parameter whose type is a bare hole is treated specially only when `self.search` is set), `:7010-7034` (`check_and_fill` → `apply_fills` → `body.splice`); `core/src/chapter13/fill.rs:395-466` (`splice` rewrites join/loop parameter lists, jump/break arguments and `Listed.value`); `driver/src/testing_session.rs:175-186`; spec `elab.untrusted` spec/14-elaboration.md:275-278
- What: There is no separate elaboration-side filling pass. The Chapter 13 checker runs with a `Search` callback and resolves holes, join common facts and listed values while it checks. It then rewrites the body: one placeholder parameter becomes N parameters `x.0..x.n`, one hole argument becomes N proofs, and listed variables become defined. The rewritten program is never checked again; the doc comment at `:6912-6915` asserts that "the program with them written in is the one this pass checked". The checker also behaves differently with a search present (`placeholder` returns `None` when `self.search` is `None`), so the trusted checker has a mode that exists only for filling. That contradicts P3 ("elaboration does search/hole filling; the Core checker only checks"), and `elab.untrusted` holds only through an unchecked claim that splicing preserves the verdict.
- Principle at stake: P3, spec authority (`elab.untrusted`), P4 (if the Lean CoreSpec checker has no such mode, the oracle comparison does not cover it)
- Suggested resolution: Either re-check the spliced program (at P5 cost), or state in ch13/ch14 that Core checking has a filling mode and prove (in Lean) that `splice` preserves the judgement. Long term, move filling into elaboration as P3 asks.
- Impact: high

#### RUST-9. Every search proof is kernel-checked twice
- Kind: Rust-only semantics (P3/P5)
- Where: `elab/src/from_typed/search.rs` (many `has_type(k, …)` calls before a term is proposed, e.g. `:1197`, `:1708`, `:2306`); `elab/src/from_typed/linear.rs:16-17` ("checked before it is proposed, and again where the hole stands"); `core/src/chapter13/check.rs:624-628` (`k.check` on the returned term)
- What: Search type-checks its candidate terms with the kernel, often at each intermediate step. The checker then checks the final term again at the hole. This is the "costly analysis run twice" that P3 forbids. It is the price of the untrusted-search design, but the cost is paid on every hole.
- Principle at stake: P3, P5
- Suggested resolution: Keep the search's own `has_type` only where it is needed to choose between alternatives, and let the final check at the hole be the only check of the chosen term. Record the cost.
- Impact: medium

#### RUST-10. Join "common facts" are implicit and cannot be named by users
- Kind: Rust-only semantics (decision 6/11 not in spec)
- Where: `elab/src/from_typed/common.rs:1-264` (placeholder `$common{id}`, facts `$common{id}.n`, `PLACEHOLDER` at `:30`, `found_for` at `:47-51`); `elab/src/from_typed.rs:6292-6306` (a placeholder on every `Join` and loop exit); spec `elab.join` spec/14-elaboration.md:134-142 ("A fact known in only one branch is not available after the merge unless it is passed"), `core.check.join` spec/13-core.md:760-779, `core.check.loop` :781-791; `issues/m1-owner-decisions.md` decisions 6 and 11
- What: Every join and loop exit receives the structural intersection of the facts its arrivals know, after renaming listed contents and reading primitive results through their definitions (up to `DEFINITION_DEPTH = 8`, `common.rs:93`). The facts are named `$common{id}.n`, which no source can spell, so a user cannot refer to them in a `by`, a `using` or a named proof (P1). Decisions 6 and 11 approve the behaviour, but no `elab.join.common` rule exists in spec/14. The Rust doc comments cite `elab.join.common` as if it were a rule (`common.rs:1`, `core/src/chapter13/check.rs:229, 310, 365, 393, 438, 449`). The cap of 8 for reading through definitions is also unstated.
- Principle at stake: P1, spec authority
- Suggested resolution: Write `r[elab.join.common]` (decisions 6 and 11) into spec/14 with the depth bound. Give a surface way to name a join's common facts (for example, a label on the `if`/`match`/loop result), or document that they are search-only.
- Impact: high

#### RUST-11. Joins also define listed variables as values (`x -> v := t`), which ch13 does not have
- Kind: spec-not-modelled (in spec), Rust-only semantics
- Where: `elab/src/from_typed/common.rs:19-23, 142-159` (`common_values`); `core/src/chapter13.rs:552-564` (`Listed.value`, "`x -> v := t`"); `core/src/chapter13/check.rs:2465-2495`; `core/src/chapter13/fill.rs:430-444` (`define`); spec grammar spec/13-core.md:141-144 (`join J[x -> v, ..]`, no `:=`), `core.check.join` :760-779; decision 6 (which is about facts)
- What: Beyond decision 6 (shared facts), when every arrival leaves a listed place the same value, the join variable is defined as that value. Everything known about the value before the join then holds of the place after it, by conversion. This adds a Core syntax form and a typing rule (each arrival's content must convert to `t`) that spec/13 lacks. The Rust comment says it follows `CoreSpec.Syntax.Listed`. Because the equation is definitional, there is also no fact to name.
- Principle at stake: spec authority, P1
- Suggested resolution: Add the `:= t` form and its check to `core.check.join`/`core.check.loop`, and add the value rule to the planned `elab.join.common`. Alternatively, express it as an ordinary common fact `v === t`.
- Impact: medium

#### RUST-12. Block scoping of facts is a search-only filter, using generated `$end.` bindings
- Kind: Rust-only semantics
- Where: `elab/src/from_typed.rs:7879-7892` (facts from a block's tail flow to the enclosing continuation), `:7935-7973` (`end_facts`/`end_fact` emit `let $end.<x> : True := True.intro`; `end_facts_from` on `break`); `elab/src/from_typed/search.rs:159-181` (`visible` hides ended facts); `elab/src/from_typed/common.rs:183-198`
- What: Core "retains the entire telescope" (`search.rs:160`). A fact goes out of scope only because search filters it out by the `$end.` name prefix. Two consequences follow. (a) What Core would accept (a written proof term naming a fact past its block) and what search may use differ, and no rule says which facts the surface can still name. (b) The facts a block's tail establishes are exported to the enclosing continuation ("they go where its value goes"), an implicit fact flow that neither `elab.join` nor any other rule mentions.
- Principle at stake: P1, spec authority, P2 (meaning carried by a generated-name prefix)
- Suggested resolution: State the fact-scope rule (block end, `break`, tail export) in spec/14. Represent the end of a scope structurally (a Core `end` of a logical variable) rather than by a name prefix.
- Impact: medium

#### RUST-13. Equivalence laws are "proved" by a syntactic classifier on source text, and std is exempt
- Kind: Rust-only semantics
- Where: `types/src/founded.rs:197-247` (`Law`, `Shape`), `:249-268` (`relation_shape` reads the parsed source block), `:274-337` (`classify`: compares `l.text(text) == r.text(text)`, literal `"true"`/`"false"`), `:339-430` (`classify_match`, `other.text(text) == "false"` at `:418`), `:893-903` (PartialEquiv: "cannot establish symmetry and transitivity", skipped when `world.in_std`), `:952-959` and `:1040-1080` (Equiv reflexivity, skipped when `in_std`); spec spec/07-generics.md:182-184 (PartialEquiv "symmetric and transitive", Equiv "reflexive as well")
- What: `PartialEquiv`/`Equiv` have no law members (`std/logical/mod.prvb:17-27`). Their laws are instead established by a pattern match on the text of the relation's single-expression body: `&&` of field `==`s, `===` of both operands, a nested `match` on the same variant, or literals. A relation that is lawful but written differently (two statements, a helper call, `a.x === b.x` through a let) is rejected. Bodies in std are not checked at all. No spec rule states this classifier. The law is never a nameable proof (P1), and the analysis runs in the type checker, outside proof search (P3).
- Principle at stake: P1, P2 (meaning from spelling and text), P3, spec authority
- Suggested resolution: Make the laws ordinary lemma obligations (law members of the traits, discharged by the derive macro's generated proofs or by the user), and drop the syntactic classifier and the std exemption. At the least, state the accepted forms in spec/07.
- Impact: high

#### RUST-14. The derive expansion matches attribute and trait spellings, not resolved items
- Kind: Rust-only semantics
- Where: `resolve/src/comparison_derives.rs:10-14` (`model_relation`: `w.item(id).name == name`), `:65-88` (the token pattern `["#","[","model","(","derive","(", args.., ")",")","]"]`, single-token args only), `:108-114` (`model_relation(world, bound.text(text))`), `:16-24` (std files are never expanded); spec `gen.derive.model.relations` spec/07-generics.md:350; decision 12 ("token templates selected by language item")
- What: `#[model(derive(PartialEquiv, Equiv))]` is recognised by its exact token spelling. Each argument is matched by comparing its text with the name of the `logic.partial_equiv`/`logic.equiv` lang item. So `std::logical::Equiv` written as a path, or an alias `use std::logical::Equiv as E`, fails to match, while a user's own unrelated trait spelled `Equiv` is treated as std's. Decision 12 asks for selection by language item, which is done only for the outer `Model`/`PartialEq`/`Eq` bounds (`:98`, `:121-124`).
- Principle at stake: P2, P6
- Suggested resolution: Resolve the derive arguments as paths (`resolve::derive_paths`) and compare the resolved item with the lang item.
- Impact: medium

#### RUST-15. Shared-lifetime primitives get their meaning from std paths
- Kind: Rust-only semantics
- Where: `elab/src/from_typed.rs:5414-5415` (`SHARED_BEGIN/END = "std::lifetime::begin_shared"/"end_shared"`), `:1550-1555` (sets `sig.scope_enter`/`scope_exit` by name for bodyless fns), `:7539-7556`; `erase/src/chapter13/body.rs:2090-2160` (runtime implementation chosen by `"std::lifetime::begin_shared"`, `"end_shared"`, `"read"`, `"std::lifetime::Alive"`, `"std::lifetime::Ref"`)
- What: Whether a function is a scope `enter`/`exit` pair in Core (`core.check.enter`), and which runtime code erase emits for it, is decided by comparing paths with string constants. The comment at `body.rs:2088` says "Selection uses the declaration, never the caller's syntax", but the declaration is selected by its spelling. Other std items (`Deed`, `fungible`, `pow`, `list.get`, `ref.deref`) use lang items.
- Principle at stake: P2
- Suggested resolution: Give `begin_shared`, `end_shared`, `read`, `Alive` and `Ref` lang items and key both elaboration and erase on them.
- Impact: medium

#### RUST-16. Other std items known by path or member name in the new path
- Kind: Rust-only semantics
- Where: `elab/src/from_typed.rs:405-413` (`MODEL = "std::logical::Model"`, "until language items name it", although `resolve` already uses `is_lang(id, "model")` at `resolve/src/comparison_derives.rs:98`), used at `:730, :748, :1787, :1795`; `elab/src/from_typed/logic.rs:5945-5951` (`root_perm`: `"std::perm::Abort"`, `Heap`, `Globals`); `elab/src/from_typed.rs:9801` and `elab/src/from_typed/linear.rs:1110` (`"std::logical::pow2"`); `elab/src/from_typed.rs:3328`, `types/src/check.rs:2960`, `types/src/founded.rs:1350`, `types/src/queries.rs:290` (the Model trait's associated type found by the member name `"M"`); `types/src/check.rs:7131` (fungible `same` by member name); `types/src/items.rs:2191, 2840` and `types/src/check.rs:6214-6221`, `types/src/typed_out/logic.rs:39-50` (`ModelOf`, `False`, `True` recognised by spelling in the `PLANNED` table, `resolve/src/names.rs:181-187`)
- What: Several meanings come from a string: the Model trait (path), root permissions (path), the Model associated type (`"M"`), `ModelOf` (a "provisional" PLANNED entry checked by spelling, though decision 4 makes `ModelOf<T>` the required form), and `False`/`True` (`True` is matched at `typed_out/logic.rs:42` but is not in `PLANNED`, so that arm is dead). Each one is small, but together they contradict "std tied by lang items, not names".
- Principle at stake: P2
- Suggested resolution: Give `Model`, `ModelOf`, the root permissions and `False`/`True` lang items. Find associated types and members through the lang item's declaration order, or a member-level lang key. Move `ModelOf` out of `PLANNED`.
- Impact: medium

#### RUST-17. Tuple comparison arity 12 is hard-coded in the type checker
- Kind: Rust-only semantics
- Where: `types/src/check.rs:47-48` (`MAX_COMPARABLE_TUPLE = 12`), `:9091-9097`; RFC 0064 (accepted, "in the library")
- What: RFC 0064 puts tuple comparisons "in the library". The type checker nevertheless refuses comparison of tuples longer than 12 by a constant, independently of which impls std declares. A library change (13-tuples) would need a compiler change, and the same fact lives in two places.
- Principle at stake: P6 (library over language feature), P2
- Suggested resolution: Decide comparability by impl lookup alone and drop the constant.
- Impact: low

#### RUST-18. Result-block shape special case: `let x = <if/match>; x` checks the postcondition per arm
- Kind: Rust-only semantics
- Where: `elab/src/from_typed.rs:5999-6022` (`result_temp` when the block ends `let x = e; x` and `e` has arms), `:6046-6047` (`result_operand` for a tail `if`/`match`); decision 6 ("Retain per-edge checking of written postconditions")
- What: Whether a written `gives` is checked on each branch or after the join depends on the surface shape. A tail `if`/`match`, or exactly `let x = <arms>; x` with a by-value binding and no subpattern, is checked per edge. Any other shape (a typed pattern, `let x = …; (x)`, an intervening statement) is checked after the join, where only the common facts survive. Equivalent programs can therefore get different verdicts. No spec rule describes the shapes.
- Principle at stake: P2 (per-case patch), spec authority
- Suggested resolution: State the rule in spec/14 in terms of the dataflow ("the value that reaches the return"), not the syntax, or always push the postcondition to the arrivals.
- Impact: medium

#### RUST-19. Unstated depth and fuel caps that affect acceptance
- Kind: Rust-only semantics
- Where: `core/src/chapter13/kernel.rs:840` (`FUEL = 64` for `shape_of_ty`/`model_of_ty`/`model_fn`, `:2639, :2655, :2788`; this is in the trusted checker); `elab/src/from_typed/search.rs:2413` (`ORDER_DEPTH = 3`), `:2733` (`REWRITE_DEPTH = 4`); `elab/src/from_typed/common.rs:93` (`DEFINITION_DEPTH = 8`); `elab/src/from_typed/opening.rs:20` (`STEPS = 64` head reductions per `unfold!`); `erase/src/chapter13/link.rs:782` (`INSTANCE_DEPTH = 64`); `types/src/founded.rs:1034` (`ASSUMED_LIMIT = 256`), `types/src/queries.rs:1423` (`CLOSURE_LIMIT = 256`)
- What: Each cap changes what is accepted or compiled. A type nested more than 64 deep has no model or snapshot in Core. An order chain longer than 3 facts, or a payload rewrite deeper than 4, is not found. Common facts more than 8 definitions deep are lost. An `unfold!` past 64 steps stops. Polymorphic recursion deeper than 64 is rejected at erase. None of these appears in spec/05, /13 or /14 (contrast `logic.hole.linear`, which states its caps). The Core `FUEL` matters most because it sits in the trusted checker.
- Principle at stake: spec authority, P4 (the oracle must have the same limits)
- Suggested resolution: State each user-visible cap next to its rule, as RFC 0047 does for `linear`. Remove `FUEL` from Core, or model it in CoreSpec.
- Impact: medium (high for the Core `FUEL` if the Lean CoreSpec has no matching bound)

#### RUST-20. Breakless loops get a `False` exit parameter
- Kind: Rust-only semantics / decision conflict
- Where: `elab/src/from_typed.rs:9113-9130` (`never = cx.breaks.is_empty().then(...)`, an exit parameter of type `False`), `:9168-9171` (`Absurd` after the loop); decision 11 ("Never introduce a special case for breakless loops")
- What: When no `break` targets a loop, its exit takes a proof of `False` and the code after it is ended with `absurd`. The result is sound, but it is a branch on "no breaks", which decision 11 explicitly asks to avoid. No spec rule states it. It interacts with decision 7 (unreachable code after the loop).
- Principle at stake: decision 11, P2
- Suggested resolution: Derive this from the general common-facts rule (an empty set of arrivals shares every fact, including `False`) and write that into `elab.join.common`, so that it is no longer a separate case.
- Impact: low

#### RUST-21. Two `linear` implementations with different split caps (legacy core vs new elab)
- Kind: decision conflict
- Where: `core/src/linear.rs:40` (`MAX_SPLITS = 16`, "step for step" `Lin.linear` of `lean/Proverb/Syntax.lean:256` `maxSplits := 16`); `elab/src/from_typed/linear.rs:31` (`SPLITS = 3`); spec `logic.hole.linear.split` spec/05-logic.md:348-352 (3 splits)
- What: The legacy Core procedure and its Lean model allow 16 splits; the spec and the new elaboration procedure allow 3. `core/src/linear.rs` is reached only through `core/src/search.rs` (`core/src/check.rs:29`, legacy), so the new path is consistent with the spec. The old Lean model `lean/Proverb/Syntax.lean` still encodes the superseded cap, and `cargo xtask diff-core` compares against it.
- Principle at stake: P4 (oracle consistency), spec authority
- Suggested resolution: Delete `core/src/linear.rs`/`core/src/search.rs` together with the legacy elaborator, and either update or retire `Lin.linear` in `lean/Proverb/Syntax.lean`.
- Impact: low

#### RUST-22. debug_asserts and fallbacks
- Kind: Rust-only semantics (checked, minor)
- Where: `elab/src/from_typed/steps.rs:418`, `elab/src/from_typed.rs:2428, 4976`, `erase/src/chapter13/live.rs:59`; `core/src/chapter13/kernel.rs:3304-3311` (an unknown permission is treated as linear: `unwrap_or(true)`, conservative); `types/src/check.rs:9068` (`Unknown | Error | Var` comparable: error recovery)
- What: The `debug_assert`s guard elaboration invariants whose output Core re-checks, so a release build cannot silently accept because of them. One exception is `erase/src/chapter13/live.rs:59`: a mismatch there would patch the wrong static's initializer in the incremental IR, after checking, and a release build would not notice. The fallbacks found are conservative.
- Principle at stake: P5/soundness of the incremental path (erase only)
- Suggested resolution: Make `live.rs:59` a hard check (it is cheap).
- Impact: low

---

#### Summary
- The new search (`elab/src/from_typed/search.rs`) adds about 35 procedures, with depth caps, beyond the spec's "fact, compute, linear". Some are keyed on spellings (`::equiv` suffix, `std::cmp::Ordering.model.rec`) or unfold library definitions (`pow2_equations`).
- `linear` matches RFC 0047's 32/32/3/256 caps but adds unstated atom facts (snapshot bounds, defined values, sequence lengths, `toNat` facts) and a 512-bit cap. It discards its failure reason, so `logic.hole.linear.fail` is not followed.
- Hole filling runs inside the Chapter 13 checker, which has a search-only mode. The spliced output is never re-checked, and every proof is kernel-checked twice (search, then hole), against P3.
- Implicit facts (join/loop-exit common facts `$common{id}.n`, defined listed values `x -> v := t`, tail-fact export, `$end.` scope filtering) are in no spec rule and cannot be named (P1). `elab.join.common` is cited in the code but missing from spec/14.
- Generated-code privileges and name keys: derived relations are transparent by byte position. Equivalence laws are decided by a text classifier with std exempt. Derive arguments, shared-lifetime primitives, `Model`, `ModelOf`, root permissions and `"M"` are matched by spelling, not lang item (P2, P6).

## Log

### 2026-12-16

Raised at the owner's request: a register of every decision, the conflicts among them and with the standing principles, and the gaps between the spec and the Lean model in both directions. Read-only: no rule, example or code is changed by this record.
