# RFC 0074: Decisions recorded during the subset build

- **Status:** accepted
- **Issue:** issues/subset-build-decisions.md
- **Supersedes:** none

## Summary

While the language subset was built end to end (December 2026), the owner
settled a number of questions in the build threads, and the specification
was changed to say what he decided. Those changes never went through an
RFC, so `pr-check` cannot match them to one. This RFC is the record: each
changed rule is listed with the decision behind it and examples that cite
it. Nine more rules changed only in spelling, when the capture forms
became `final!`, `snap!`, `model!`, `held!` and `prove!`, and one did not
change at all; they are listed under [Reworded rules](#reworded-rules).

Accepting this RFC confirms that the specification text now in the
repository is what was decided. It changes no rule beyond that text, and
authorizes nothing new. Where a decision here is only the build's own
reading of an owner decision, the row says so and the issue asks for
confirmation.

`core.ctx.own` is not listed here: its change belongs to RFC 0067
(`replace`), which lists it.

## Motivation

`pr-check` requires every added or changed rule to be listed by an RFC
that the same pull request changes, and decided RFCs are immutable. The
integration branch changes 23 rules that no RFC lists, so landing it fails
that check. Writing a separate RFC for each decision after the fact would
add 13 records for choices already made and built. One record keeps the
history readable and gives the owner one place to confirm them.

## Design

Each decision below was made by the owner, or recorded by the build as
his reading, on the date given. The specification text is the authority;
the summary here is for review.

| Rule | What changed | Decision |
|---|---|---|
| `types.class.copy` | A `Copy` type is `Discard` and has no `Drop` implementation; declaring `Copy` with `!Discard` or with a `Drop` implementation is an error. | Owner, 2026-12-09 (commit a803dddac). |
| `types.slice` | A slice's length fits `usize`, and its snapshot carries that fact. | Owner, 2026-12-12 15:22Z: "Length < 2^W in the snapshot". |
| `core.check.len` | `len(&p)` of a slice is a `usize` value, from the fact in its snapshot. | Same decision as `types.slice`. |
| `values.match.move` | A scrutinee that is not plain is moved in every arm if any arm moves it. | Owner, 2026-12-09 (commit 73a01df54). |
| `values.open.join` | An owned local that is not plain may be whole on some paths to a join and moved on others; it is dropped at the end of the paths where it is whole. | Owner, 2026-12-09 (commit 73a01df54). |
| `core.check.join` | A local partly moved in the same shape at every jump to a join enters the join in that shape. | Owner, 2026-12-12 06:13Z (join question 3, option A). |
| `core.check.drop-def` | A `Drop` implementation is written for the type at its own parameters with exactly the bounds the type declares. | Owner, 2026-12-09: a `Drop` implementation's bounds equal the type's. |
| `core.check.accessor-def` | The components an accessor yields with one exclusive are apart from each other. | RFC 0005 (accepted), decision T8: the Core form of `fn.accessor.one`'s "coexisting exclusive results must be disjoint" (commit d53f40b6b). |
| `core.check.select` | `select` on a union by value moves the payload out. | Not yet decided: the build's choice of Core form (commit b3a6a2aab), logged for the owner; decision L2 in the issue. |
| `core.check.trait` | Implementation selection, coherence and witnesses: generic witnesses instantiated at selection, index parameters, interfaces over `Self`. | Builds of RFC 0022 and the index-parameter decision; to be cited, see the issue. |
| `core.ctx` | A primitive operation's result is a defined logical variable (a context `let`), not a restated term. | Owner, 2026-12-11 04:32Z (results named SSA-style). |
| `core.syntax.decls` | The kernel admits logical declarations first; library bodies are checked once, when the library is built. | Owner, 2026-12-10 16:41Z (std checked once). |
| `core.syntax.terms` | Core has its own `cases` and `model` terms over the snapshot encoding. | Owner, 2026-12-09 (models of runtime structs and enums). |

## Rules

| Rule | Examples |
|---|---|
| `types.class.copy` | `litmus/types-class/copy-not-discard.reject.prvb`, `litmus/types-class/copy-with-drop.reject.prvb` |
| `types.slice` | `litmus/types-slice/length-is-usize.accept.prvb` |
| `core.check.len` | `litmus/types-slice/length-is-usize.accept.prvb` |
| `values.match.move` | `litmus/values-match/match-moves-per-arm.accept.prvb` |
| `values.open.join` | `litmus/core-semantics/plain-join-unused.accept.prvb`, `litmus/core-semantics/plain-join-read.reject.prvb` |
| `core.check.join` | `litmus/core-semantics/plain-join-reinitialize.accept.prvb`, `litmus/core-semantics/plain-join-read.reject.prvb` |
| `core.check.drop-def` | `litmus/values-drop/drop-same-bounds.accept.prvb` |
| `core.check.accessor-def` | `litmus/type-numeric/accessor-forward.accept.prvb`, `litmus/type-numeric/accessor-forward.reject.prvb` |
| `core.check.select` | `litmus/ops-union/union-known-variant.accept.prvb` |
| `core.check.trait` | `litmus/gen-impl/two-types.accept.prvb`, `litmus/gen-impl/identity-differs.reject.prvb` |
| `core.ctx` | `litmus/ops-proved/chained-adds.accept.prvb` |
| `core.syntax.decls` | `litmus/ops-union/union-known-variant.accept.prvb` |
| `core.syntax.terms` | `litmus/ops-union/union-known-variant.accept.prvb` |

`core.check.drop-def`, `core.check.len`, `core.check.select`,
`core.ctx`, `core.syntax.decls` and `core.syntax.terms` have no rejection
example. The Core rules reject only what elaboration should never emit, so
a source program cannot reach those rejections; `types.slice` states a
fact and rejects nothing. A source program that breaks the `Drop` bound
rule (`impl<T: Copy> Drop for Wrap<T>` for `struct Wrap<T>`) is accepted
today; that is a missing front-end check, recorded in the issue, and its
rejection example waits for it.

## Reworded rules

| Rule |
|---|
| `values.alias.result` |
| `fn.accessor` |
| `fn.accessor.final` |
| `fn.contract.final` |
| `logic.rewrite` |
| `ops.float.bits` |
| `mem.trusted` |
| `mem.containers` |
| `life.final` |
| `logic.unreachable` |

The first nine rules changed only in spelling: `final(x)`, `snap(x)`,
`model(x)`, `held(x)` and `prove(..)` became the bang forms (commit
34f361588, coordinator-approved 2026-12-11). The text of
`logic.unreachable` did not change at all: RFC 0055 added the rule
`logic.unreachable.logic` after it, and the check counts the text up to
the next rule as part of the rule before.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond the recorded text. |
| Contracts, logic and proofs | None beyond the recorded text. |
| Ownership and permissions | None beyond the recorded text. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | `core.syntax.decls` records that libraries are checked once. |
| C interoperability | None. |
| Diagnostics | The `Drop` bound check needs a front-end error (issue). |
| Trust model and Lean model | Each Core change was made in the Lean model first; nothing new. |

## Alternatives

- One RFC per decision: the same content in 13 records, written after the
  fact.
- Reverting the specification text until each decision has an RFC: the
  compiler and the Lean model already follow the text, so they would
  disagree with the specification.

## Prior art

None: this is a record of decisions, not a design.

## Unresolved questions

None. The owner accepted this RFC on 2026-12-13, including L2: Core
`select` reads a union's variant by value. The citation behind the
`core.check.trait` row is still to be added to the issue's log; acceptance
confirms the text as written. The missing front-end error for a `Drop`
implementation whose bounds differ from the type's is a build item
(issues/subset-build-decisions.md).
