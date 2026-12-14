# Align the Chapter 13 migration fixtures with the recorded decisions

- **Kind:** task
- **Status:** open
- **Blocks:** removing the two exceptions from the source acceptance gate
- **Rules:** `logic.facts.loop-exit`, `ops.loop.gives`, `values.match.move`, `values.open.join`, `core.check.case`

## Goal

Reconcile two decided examples with the later owner decisions in a
design PR. Keep the build gate explicit about the discrepancy until the
owner authorizes the fixture changes.

## Loop exits

[The last entry in the loop decision](loop-exits.md) and
[chapter 40](../spec/40-proposed-loop-exits.md) require a loop to export
its facts through `gives` even when it has no `break`.
[The package rejection](../litmus-packages/loop-exits/exit-fact-dropped.reject.json)
checks that boundary. [Chapter 5](../spec/05-logic.md) and
[the single-file acceptance](../litmus/logic-facts/negated-condition-no-break.accept.prvb)
still allow the negated condition to escape implicitly.

Update chapter 5 and make the positive example export the exit fact.
Retain a rejection at the use of the missing fact. Check the reason and
location so an earlier failure cannot satisfy the rejection.

## Matching a generic enum

[The original issue](core-case-consume.md) left K2 open. The later
[owner decision](../CHANGELOG.md#moves-on-some-paths-only-owner-decisions)
and [chapter 3](../spec/03-values-and-places.md) require every arm to
consume the non-plain scrutinee if one arm moves it. The
[generic enum rejection](../litmus/core-case-consume/generic-enum-matched.reject.prvb)
still requires P0305 at that join. Both checkers accept the program.

Keep a positive case for the match. Add a negative control that tries
to use the consumed value afterwards. Verify that the program rejects
at that use and that unbound payloads are dropped exactly once. Retain
the distinct Core rule for a bare tag pattern and an empty binder list.

## Log

### 2026-12-13, PR #242

Found during comparison of the two source checkers. The migration
does not change either decided example. The later enum decision was
implemented in dcd36a2d69.

### 2026-12-14, PR #242

The [driver gate](../compiler/crates/driver/tests/chapter13_rejections.rs)
now pins both outcomes directly. A compiler-only control checks P0310
on the use after the match. The decided programs are unchanged. The
remaining work is to reconcile them in a design PR and check drop counts.
