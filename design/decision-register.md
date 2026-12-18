# Decision register

- **Status:** accepted

Every decision the owner makes about Proverb, one row each, in the order made. The register says *that* something was decided, when, by whom and where it binds; the specification, the RFCs and the issues say *what* it means. A decision that is not in this table is not a decision.

## How to maintain it

- **Who adds a row.** Any agent or person whose pull request acts on an owner decision, or records one. The row goes in the same pull request. A design pull request that records a decision adds the row; a build pull request that implements a decision not yet in the table adds the row too.
- **What a row holds.**
  - **Id:** the next `Dn`. Ids are permanent; a row is never deleted or renumbered.
  - **Date (UTC):** when the owner decided, to the minute where known.
  - **Decision:** one sentence, in the owner's terms.
  - **Rules or area:** the rule ids it affects (`ops.loop.gives`), or the area when no rule exists yet.
  - **Source:** where the owner said it: an accepted RFC, a closed `decision` issue, a pull request, or the project thread (name the thread and time).
  - **Serves:** the standing principle it serves (P1-P9 in [the consistency audit](../issues/consistency-audit.md#the-principles-checked-against)), or `—`.
  - **Recorded in:** where it binds in the repository: `spec`, `RFC nnnn`, `issue <name>`, `PR #n` while unmerged, or `notes only` when nothing in the repository records it yet. A `notes only` row is a debt: the next pull request in its area records it.
  - **Audit:** the conflict row in the consistency audit, if any, or another decision it conflicts with.
- **Superseding.** A later decision that reverses an earlier one adds a new row and edits the old row's Decision cell to end with `(superseded by Dn)`. Nothing else in an old row changes.
- **Provisional calls.** A call an agent makes on the owner's behalf (a reversible choice built and logged for review) is not a decision. It goes in the row's Decision cell as `PROVISIONAL (agent): ...` and becomes a decision only when the owner confirms it; then the cell is reworded and the Source names the confirmation.
- **Before proposing.** Read the rows for the rules a question touches. A proposal that conflicts with a row says so and names the row.

## Register

Rows D1-D113 were seeded on 2026-12-16 from [the consistency audit](../issues/consistency-audit.md), Part 2, which cites the conflicts in its Part 1 (A, B and C rows).

| Id | Date (UTC) | Decision | Rules or area | Source | Serves | Recorded in | Audit |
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
| D18 | 12-09 | Array/slice model = std `List` via RFC 0031, no prelude List (superseded by D57) | Core | notes | — | — | — |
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
| D37 | 12-09 20:52Z | Built-in Nat `^`; `std::class` → `std::marker` (the Nat `^` part superseded by D40) | std | notes | — | — | — |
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
| D79 | 12-13 23:45Z | RFC 0002 try blocks and `?` built together; char snapshot carries `n <= 0x10FFFF` (RFC 0078) | ch18, ch02 | RFC 0002 accepted 12-14 (#249); 0078 not in repo | — | RFC 0002, ch18; char in #248 | C1 |
| D80 | 12-14 01:10Z | Try's view is `ModelOf<Self> -> ModelOf<Branch<..>>`; logic reads values as models, no snapshot constructors | ch18, ch05 | PR #249 | P1 | **PR only** | **B2** |
| D81 | 12-15 17:29Z | Decision 4 reading A (uniform); `&T` non-receiver params allowed; by-value `self` like `&self` | ch05 | RFC 0079 (partly) | P1 | PR #255 | **B10** |
| D82 | 12-15 19:05Z | Derived model relations opaque, like handwritten ones (drop `structural_comparison`) (superseded by D83) | derive, search | notes | P2 | — | — |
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
| D104 | 12-16 02:11Z | PROVISIONAL (agent): `&R` logic parameter = snapshot only (coordinator, under delegation) | ch05 | notes | — | **notes only** | **B2**, B18 |
| D105 | 12-16 | Logical index defaults after M1 (issue to file); `mut` on `needs`/`#` names (M1-137); unnamed permissions lent like temporaries (agent call) | ch04 | notes | — | **notes only** | B18 |
| D106 | 12-16 06:08Z, 06:09Z | Struct fields kept at joins (`v.f === t`); scrutinee rebuilt through arm facts | ch14 | notes | P3 | **notes only** | **B5** |
| D107 | 12-16 06:08Z | Map array fields in Core (M1-207) | Core | notes | — | **notes only** | B6 |
| D108 | 12-16 06:09Z, 06:54Z, 07:26Z | Dependent snapshot products in Core; shapes gain a proof form; a field's type may name earlier fields; proof-ness is a flag set by elaboration | Core | notes | — | **notes only** (WIP) | **A1**, B6 |
| D109 | 12-16 07:04Z | `sym`/`trans`/`congr`/`subst` are real std logic fns with kernel-checked bodies (M1-212) | std | notes | P6 | — | D36 (search must not use them) |
| D110 | 12-16 07:04Z | A proof argument sees the state at its position (M1-612); a pinned permission stays in L across jumps (M1-613) | elab, Core | notes | — | **Lean only** | CORE-5 |
| D111 | 12-16 07:33Z | A named proof is captured once where written (`logic.capture`) and stays valid after the value moves | ch05 | notes | P1 | **notes only** | — |
| D112 | 12-16 07:34Z | An unannotated proof-closure parameter takes its type from the goal's `forall` | ch05 | notes | — | **notes only** | ELAB-12 |
| D113 | 12-16 07:42Z | Legacy tests that would need a new decision are migrated and logged; cards only for real gaps, one proposal per topic | process | notes | P9 | — | — |
| D114 | 12-16 08:19Z | C type names follow the target triple, as Rust's `core::ffi` does; an unknown architecture is an error; the header probe asserts the C compiler agrees (M1-138) | ch11 `trust.import.types` | lead thread, card | P8 | RFC 0079 | — |
| D115 | 12-16 09:20Z | RFC 0080 (permissions as regular structs) accepted; permission-shaped legacy programs are deferred to its migration and never deleted; parity is measured without them | ch08, M1 | RFC 0080, coordinator thread | — | RFC 0080 | — |
| D116 | 12-16 09:20Z | M1 exit: every surviving parity-corpus program becomes an ordinary litmus program; legacy harness sources are verified in the corpus before deletion | process | coordinator thread | P9 | issue chapter13-migration-expectations | — |
| D117 | 12-16 09:28Z | Every owner decision goes in this register in the pull request that acts on it | process | coordinator thread | — | AGENTS.md | — |
| D118 | 12-16 15:42Z | 6a1c9e is written with a dependent pair `(r: T, @(P(r)))`, designed with RFC 0080; stays legacy-only until then (M1-506) | ch05 | lead thread | — | **notes only** | — |
| D119 | 12-16 17:06Z | A rewrite's terms are evaluated like the propositions it compares before `t` is matched (M1-316) | ch05 `logic.rewrite.compare` | lead thread, card | P1 | RFC 0079 | — |
| D120 | 12-16 20:09Z-20:12Z | Parity corpus becomes ordinary `litmus/<topic>/*.prvb` files (existing machinery, no new format); files carry no legacy references; programs with `main` get `//~ run:` lines | litmus | lead thread | P9 | **notes only** | — |
| D121 | 12-16 20:10Z, 20:41Z | All permission programs in the corpus (deferred and passing) are rewritten now in RFC 0080 syntax as decided examples, recorded as gaps until the build | litmus, ch08 | lead thread, card | — | RFC 0080 Rules table | — |
| D122 | 12-15 19:05Z / 12-16 | Decision 3 cycles are reported as P0326 "a logical definition that depends on itself" with the chain (M1-318) | ch17 `core.check.generic-logic` | lead thread | P7 | PR #255 (planned page) | D89 |
| D123 | 12-17 17:58Z, 18:00Z | RFC 0080 amendments (its D20-D23): type indices are variables or literals, other expressions (nullary calls included) are bound as a logical parameter or field plus an equality proof; Deed functions are called fully inferred; logic fns take logical types only (`Snap<T>` for `&T`) and `Fungible::same` takes `Snap<Self>`; P0230 is kept, reworded; former P0322 programs are P0310 | ch02 `types.param.index`, ch08 | perms thread "Redesign perms as ordinary structs" | P1 | PR #257 | — |
| D124 | 12-17 19:12Z | Agents proceed with the migration without waiting for RFC acceptance or merges; the owner accepts afterwards | process | coordinator thread | — | notes only | — |
| D125 | 12-17 19:13Z | PROVISIONAL (agent): seven Chapter 13 acceptances that legacy rejected stay accepted: 0d1d08/1cdf3e/aa1480 (a snapshot carries its type's range), c8811d (legacy implementation limit), 30f34a (`_` arm does not read a moved place), 9b83fb (a Copy payload is copied through `&`), 471c47 (constructed receiver is not a cycle) | ch03 `values.match.move`, ch05, ch17 | lead thread card (closed on the agent's recommendation) | P1 | issue chapter13-migration-expectations | — |
| D126 | 12-17 19:13Z | C `const T *` is written as a `const` mark on a pointer type in import blocks only (`buf: const Ptr<u8>`, nestable), changing only the C spelling the header check compares; no new type | ch11 `trust.import.types` | lead thread card; confirmed by accepting RFC 0079, 12-18 06:34Z | P6 | RFC 0079 | D103 |
| D127 | 12-17 21:30Z | PROVISIONAL (agent): RFC 0080 Core build: a permission type's seal covers its declaring module and that module's descendants; a `Phantom` enum has at most one variant; transport proofs pair with the changed indices in pre-order | ch02 `types.param.index`, ch08 | thread "Build RFC 0080 in Core and erasure" | P1 | PR #242 (M1-700..704) | — |
| D128 | 12-17 19:40Z | PROVISIONAL (agent): RFC 0080 build plan: `Phantom` lives in `std::marker`, `Fungible` and `Remains` in `std::perm`; the only trusted functions erasure may drop are the six deed functions and lifetime begin/end; erased functions may not recurse; forging a deed stays trusted | ch08, ch10, ch11 | lead thread, RFC 0080 build plan | P1, P6 | PR #242 | — |
| D129 | 12-17 23:59Z | PROVISIONAL (agent): new Core form `bind x := p` (core.check.bind) names a place's logical value as a defined variable, so a pattern can bind a proof field of an opened struct | Core `core.check.bind`; RFC 0080 slice 5 | thread "Build RFC 0080 in Core and erasure" | P1 | PR #242 (M1-705) | — |
| D130 | 12-18 00:09Z | PROVISIONAL (agent): Core functions with bodies may give logical results (core.check.logical-results no longer limited to bodiless fns), for RFC 0081 result tuples in std and user fns; RFC 0081 is a draft (PR #259) | Core `core.check.logical-results`; RFC 0081 | thread "Build RFC 0080 in Core and erasure" | P1 | PR #242 (M1-706) | — |
| D131 | 12-18 06:34Z | RFC 0079 (rules for the M1 owner decisions) accepted, confirming D126 | ch05, ch10, ch11, ch31 | lead thread card | — | RFC 0079 | — |
| D132 | 12-12 07:30Z | Use the exact IEEE model in proofs and keep it in std. | `types.float.model` | PR #187, owner log in `issues/floats.md` F1 | P4 | RFC 0060 (proposed) | — |
| D133 | 12-12 07:30Z | Keep every bit in the snapshot, including NaN payloads. | `types.float.model` | PR #187, owner log in `issues/floats.md` F3 | P1 | RFC 0060 (proposed) | CORE-17 |
| D134 | 12-18 09:08Z | A let binds only the outermost operation’s outputs, so `let x # known = f()?;` names the continuing proof from `Try::branch` and a separate let can name what `f` gives. | `fn.contract.explicit`, `ops.try.fact`, `elab.table` | PR review thread on nested proof bindings, 12-18 09:08Z | — | RFC 0002, PR #249 | — |
| D135 | 12-12 08:53Z | Use IEEE partial comparison on floats and bitwise equality with totalOrder on Total. | `gen.std.float` | PR #187, owner log in `issues/floats.md` F4 | P6 | RFC 0060 (proposed) | — |
| D136 | 12-12 09:09Z | Supply the core primitive set in F5 and implement the remaining methods in std. | `ops.float.prims` | PR #187, owner log in `issues/floats.md` F5 | P6 | RFC 0060 (proposed) | — |
| D137 | 12-12 09:32Z | Start with f32 and f64 only (confirmed 18:15Z). | `core.syntax.float` | PR #187, owner log in `issues/floats.md` F6 | P8 | RFC 0060 (proposed) | — |
| D138 | 12-12 09:56Z | Keep as value-preserving. Float-to-integer as requires an integral value in range and trunc_from truncates (clarified 18:53Z). | `ops.float.convert` | PR #187, owner log in `issues/floats.md` F7 | P6 | RFC 0060 (proposed) | — |
| D139 | 12-12 10:00Z | Round decimal literals to nearest even, reject overflow and nonzero values rounded to zero, and require exact hexadecimal literals. | `types.float.literal` | PR #187, owner log in `issues/floats.md` F8 | P1 | RFC 0060 (proposed) | — |
| D140 | 12-12 10:03Z | Fix the default rounding mode to nearest even and hide the floating-point environment. | `ops.float.env` | PR #187, owner log in `issues/floats.md` F9 | P8 | RFC 0060 (proposed) | — |
| D141 | 12-12 10:04Z | Defer elementary functions until proved correctly rounded in Proverb without libm. | `ops.float.routines` | PR #187, owner log in `issues/floats.md` F10 | P6 | RFC 0060 (proposed) | — |
| D142 | 12-12 16:02Z | Evaluate every core float primitive in constants and reject NaNs produced by operations with unspecified NaN bits. | `const.eval.supplied` | PR #187, owner log in `issues/floats.md` F12 | P4 | RFC 0060 (proposed) | — |
| D143 | 12-12 16:15Z | Exclude float values from patterns. | `ops.float.pattern` | PR #187, owner log in `issues/floats.md` F13 | P6 | RFC 0060 (proposed) | — |
| D144 | 12-12 18:15Z | Use proved Proverb routines wherever hardware cannot supply the exact operation. | `ops.float.routines` | PR #187, owner log in `issues/floats.md` F14 | P8 | RFC 0060 (proposed) | — |
| D145 | 12-12 18:17Z | Put the bit definitions in the core prelude and define Ieee in std over them. | `core.check.float` | PR #187, owner log in `issues/floats.md` F11 | P4 | RFC 0060 (proposed) | — |
| D146 | 12-12 18:53Z | On foreign entry check, set and restore control settings, including callbacks. Trust external callees to preserve controls (refined 18:57Z). | `ops.float.env` | PR #187, owner log in `issues/floats.md` F15 | P8 | RFC 0060 (proposed) | — |
| D147 | 12-12 07:44Z | An arithmetic NaN may have any NaN encoding on each execution. | `ops.float.nan` | PR #187, owner log in `issues/floats.md` F2 | P8 | RFC 0060 (proposed) | — |
| D148 || 12-16 10:33Z | Library Corps supply their own interpretation of machine memory and prove each access against it (expressiveness over a fixed base points-to) | `corp.trait` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D149 || 12-16 16:11Z | The machine model is the processor only; memory enters and leaves through trusted declarations of the environment (birth, retire) | `mach.model`, `env.birth` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D150 || 12-16 16:26Z | Default layout stays opaque to proofs; exact layout only under `repr(C)` and similar, as in Rust | `mach.value` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D151 || 12-16 18:01Z-18:31Z | The trusted memory core is a separate crate, Rust `core`'s counterpart, named `foundation` | `corp.trait`, `place.trait` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D152 || 12-16 18:26Z | RFC 0080's build renames `Deed` to `Share` and holders to Corps | ch08, `corp.trait` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D153 || 12-16 18:30Z | RFC 0061 (memory deeds) is superseded; there is no `PointsTo` | ch09 `mem.deeds` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D154 || 12-18 02:41Z | The first memory slice is Heap and everything below it; `Box` only as an experiment; heap borrows are named methods returning `Ref<k, T>`, and plain `&`/`&mut` stay place loans | `heap.grant` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D155 || 12-18 02:46Z | libc `malloc` is the default allocator, with a way to name another; loads and stores move a whole `T` with opaque layout (replacing scalar-only loads) | `mach.value`, `env.birth` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D156 || 12-18 03:04Z | Fractions stay in the Heap's cell permission, with `Ref`/`RefMut` on top | `heap.grant` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D157 || 12-18 04:58Z-06:08Z | `union Slot<T> { Uninit, Init(T) }`; one cell permission `Grant<T, a, f>` with `slot: Snap<Slot<T>>`; the memset operation is `write_bytes` | `heap.grant`, `mach.model` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D158 || 12-18 06:03Z-06:06Z | A pointer is used only through the built-in `p.via(&g)`/`p.via_mut(&mut g)`; no `*` on `Ptr` | `ptr.via`, `place.trait` | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D159 || 12-18 06:10Z | Order of memory work: up to Heap (unlocking `Box`/`Vec`), then transmute and its relatives, then threads and atomics; the machine RFC carries the plan | RFC 0082 plan | project thread "Brainstorm storage protocols for the resource algebra" | — | RFC 0082 (PR #261) | — |
| D160 || 12-18 08:34Z | Every assignment installs the new value, then drops the old one, for locals, fields, elements and places reached through references alike | `mach.assign`, `values.open.assign`, ch14 `p = e`, `values.element.move` | project thread "Brainstorm storage protocols for the resource algebra" (card) | — | RFC 0082 (PR #261) | — |
| D161 || 12-18 19:16Z | `copy`, `move` and `write_bytes` count elements of `T`, not bytes | `mach.model` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D162 || 12-18 19:38Z | The machine model has two layers: layer 0 is raw bytes only (no types, ghost data or Corps); layer 1, typed memory in `foundation`, adds `encode`/`decode`, block tags and global ghost records, and each of its steps is a layer-0 step | `mach.model`, `mach.value` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D163 || 12-18 19:57Z | Every write (`store`, `copy`, `write_bytes`) may overwrite a stored value whose ghost part is copyable (nothing linear, no Share), and faults over any other | `mach.model` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D164 | 12-18 20:38Z | A Corp's Shares are RFC 0080's `Share` at one reserved asset per Corp (`corp_asset<C>()`): `create` never lands there, `update` is replaced by a books-keeping `exchange`, Shares stay affine and books must survive a dropped part of a stake (`books_drop`) | `corp.trait` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D165 | 12-18 20:38Z | `Place` and `Corp` obligations are logic members returning proofs (`load_ok`, `store_ok`, `books_empty`, ...), not contracts on hidden runtime members | `corp.trait`, `place.trait` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D166 | 12-18 20:39Z | An implementation's stake is bounded by the compiler-computed `stakes<C>`: the `C`-Shares a type owns, never counting a `Snap`, logical or proof field | `corp.trait`, `place.trait` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D167 | 12-18 20:39Z | Step 1d builds only `size_of`/`align_of` (Core intrinsics, and opaque logic functions with their layout facts); generated `encode`/`decode` wait for phase 2 (transmute) | `mach.value` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261) | — |
| D168 | 12-18 21:25Z | A program names its allocator two ways: Heap's allocation takes an `Allocator` (chapter 9's trait), and a language item, like Rust's `#[global_allocator]`, names the default, the system allocator | `env.birth`, `heap.grant` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261, #282) | — |
| D169 | 12-18 21:26Z | The root permission `Heap` and the Heap Corp are one type: the root's meaning (may obtain blocks from the system allocator) is the Corp's | `heap.grant` | project thread "Build the sequential machine model up to Heap" (card) | — | RFC 0082 (PR #261, #282) | — |
