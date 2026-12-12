# Which logic bodies proof search sees

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0063 on 2026-12-12 18:54Z, recorded on PR #191
- **Blocks:** RFC 0063; std coverage with sealed search (546 declarations on `claude/search-sealing-wip`); `std::logical`'s `open` marks
- **Rules:** `logic.search.bodies`, `logic.rewrite.unfold`, `logic.rewrite.compare`, `logic.unfold.open`, `logic.fn.open`, `logic.fn.open.privacy`, `logic.fn.recursive`, `logic.prop.opaque`, `logic.fn.opaque`

## Scope

On 2026-12-11 the owner decided logic fn bodies are opaque only in proof
search; the kernel stays transparent. Sealing every body in search broke
546 std declarations. On 2026-12-12 he chose a narrower rule (D1-D4
below). [RFC 0063](../design/rfcs/0063-search-visible-bodies.md) states
it. Two details are left (S1 was dropped with module scope).

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | Are recursive logic fns seen by search? | never; with fuel | never: decided 2026-12-12 |
| D2 | Where is a body seen by default? | everywhere; crate; module; impl; nowhere, with stated `unfold!` equations opening their application | nowhere + local openings: decided 2026-12-12 08:36Z (module scope chosen at 06:01Z, then replaced); the local opening is `rewrite E => unfold!(E);` (no separate statement since 18:40Z) |
| D3 | How is a body opened wider, and how far? | binary `open logic fn`, reach = name visibility; levels; attribute; `logic abbrev`; `transparent` | `open logic fn`, binary: decided 2026-12-12 |
| D4 | What is `prop P(..);`? | opaque proposition; require arms; empty proposition | opaque proposition: decided 2026-12-12 |
| S3 | May an `open` fn's body name a declaration less visible than the fn? | (a) no, as a signature; (b) yes, the call stays closed to the user | (a): decided 2026-12-12 09:22Z |
| S4 | Do seen bodies and `unfold E;` count where a proof is passed to an expected type (`h: @(small(i))` where `@(i < 10)` is wanted), not only in a hole? | (a) yes; (b) holes only | (a): decided 2026-12-12 09:22Z |
| S5 | Add `unfold E;` as sugar for `prove!(E === unfold!(E));`? | (a) yes; (b) no, keep the `prove!` form; (c) reuse `rewrite E => unfold!(E);` | (a) at 09:22Z, then (c) at 10:00Z: stated openings dropped, `unfold E;` is `rewrite E => unfold!(E);`; then (c) without the statement at 18:40Z: only `rewrite E => unfold!(E);` |

## Log

### 2026-12-12, thread on sealing logic fns

The owner rejected sealing only recursive fns (it hides nothing), asked
how other verifiers do it, and chose module scope with a binary knob
(06:01Z), spelled `open logic fn` as a qualifier (06:06Z), and opaque
propositions for body-less `prop`s (06:09Z). RFC 0063 drafted with S1
and S3 open. A fresh review (same day) raised S4.

### 2026-12-12 08:2x-08:36Z, same thread

The owner asked what sealing every body unless `open` would cost. A
scratch build measured 228 std declarations broken with `std::logical`
open: the compound assignments, whose bodies state both openings
(`prove!(X === unfold!(X))`) that search did not use. He agreed to
sealed-unless-`open` plus stated openings: a fact `E === unfold!(E)` in
scope opens that one application for the hole's search, one layer
(`logic.search.opened`). S1 no longer applies. He asked whether `open`
should be fixed by the trait, as `async` is in Rust; the answer given:
no, an impl member's `open` adds facts only where that impl is known,
and changes no signature. RFC 0063 revised; the decided example
`equation-no-effect.reject` gets its equation in an inner block; its old
source is `equation-opens-application.accept`.

### 2026-12-12 08:58Z, same thread

The owner kept the qualifier `open logic fn` (not `#[open]`): `open` is
part of the signature. A trait's member decides it, and every
implementation's member matches (P0258 on a difference). Recorded on
the agent's stated reading, open to his objection: members of inherent
implementations may be `open` like free fns; an `open` trait default
inherited by an implementation is seen where that implementation is
selected.

### 2026-12-12 09:14Z, Codex review (forwarded by the owner)

Agreed with the design; yes on S3 and S4. Precision added to the rules:
lexical stated openings, resolved application identity, idempotent
openings, privacy on the expanded `open` body, opaque-proposition
conversion tests, spec reconciliations (`gen.trait.default.contract`,
`logic.eq.use`, `logic.hole.linear.facts`), a provisional unfolding cap,
local-first diagnostics, guidance on `open` trait members. Raised S5.

### 2026-12-12 09:22Z

The owner decided S3 (a), S4 (a) and S5 (a) on cards in the thread.
Every question of this issue is decided; RFC 0063 awaits his acceptance
after std is measured with stated openings built.

### 2026-12-12 09:58Z-10:00Z

A second Codex note proposed dropping stated openings: `unfold E;`
becomes sugar for `rewrite E => unfold!(E);` (chapter 5's rewrite
already applies to facts, later facts and goals to the end of the
block), and an unfolding equation opens nothing, as RFC 0046 says. The
agent agreed, noting that the scratch search step built to measure std
(moving goal and facts along the equation) is how the rewrite is built.
The owner chose it on a card at 10:00Z. Rules: `logic.search.opened`
is replaced by `logic.rewrite.unfold`; `logic.rewrite.compare` is
revised to evaluate after each rewrite, so unfolding outside in works
(the agent's reading, open to objection). The `equation-no-effect`
expectation change is withdrawn. Measured (scratch, `std::logical`
open): the 228 compound-assignment rows pass.

### 2026-12-12 18:16Z-18:40Z

The owner walked the open questions. A further note proposed the
reverse: drop the `unfold!` term and keep only `open logic fn` and the
`unfold E;` statement. The agent measured std (94 `unfold!`: 87 body
equations in the int template, 4 in `Range` signatures, 3 in
`std::logical`) and litmus (85 files use `unfold!`), and laid out three
shapes: (A) term and statement, (B) term only, (C) statement only. The
owner worried that a statement can be used in no signature and cannot
be bound, and chose (B) at 18:40Z: `unfold!` stays as RFC 0046 has it;
no `unfold E;` statement; opening one application for search is written
`rewrite E => unfold!(E);`. `logic.rewrite.unfold` now states that
rewrite's properties (proof by reflexivity, scope, order) and the
diagnostic points at it when an unused unfolding equation is in scope.
No parser change. The search-visible examples are rewritten with
`rewrite`; no expectation changes.

### 2026-12-12 18:41Z-18:43Z

The owner asked how closed fns open. The agent set out the two rules
(free fn: declaring module and descendants; implementation member: also
the same receiver, from an implementation member) and asked whether the
module should be the unit for both. The owner chose yes on a card at
18:43Z: `logic.unfold.lookup` revised so any declaration in the member's
module or a descendant may open it. Three RFC 0008 rejections are
expectation changes (sources moved; see the RFC).

### 2026-12-12 18:54Z, acceptance

The owner accepted RFC 0063 as revised (card "Accept RFC 0063 as
revised, with the three readings?"): D1-D5, S3, S4, S5 reversed (no
statement), the module as the unit of body access, and the agent's three
readings (inherent members may be `open`; an inherited `open` default is
seen where its implementation is selected; comparison evaluates after
each rewrite). Build: agent 1 parses `open`; agent 3 builds sealing,
the module rule, the rewrite hint and the std migration.

