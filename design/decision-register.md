# Decision register

- **Status:** accepted

Every decision the owner makes about Proverb has a file under [decisions/](decisions/). The register says *that* something was decided, when, by whom and where it binds; the specification, the RFCs and the issues say *what* it means. A decision that is not in the register is not a decision.

## How to maintain it

- **One file per decision.** A decision is `design/decisions/<slug>.md`, where the slug is a few lowercase words joined by hyphens that say what was decided (`assignment-installs-then-drops`). The slug is its permanent name: a decision file is never deleted or renamed. Two branches that record decisions add different files, so they never edit the same line.
- **Who adds a decision.** Any agent or person whose pull request acts on an owner decision, or records one. The file goes in the same pull request. A design pull request that records a decision adds the file; a build pull request that implements a decision not yet in the register adds it too.
- **What a file holds.** Its title (`# ...`) is the decision, in one sentence and in the owner's terms. Then these lines, in this order:
  - **Aliases:** the `Dn` numbers the decision had in the old one-table register (D1-D167), so references to them still resolve, or `—`. A new decision has no number; refer to it by its slug.
  - **Date (UTC):** when the owner decided, `YYYY-MM-DD`, then the time to the minute where known (`2026-12-18 08:34Z`).
  - **Rules or area:** the rule ids it affects (`ops.loop.gives`), or the area when no rule exists yet.
  - **Source:** where the owner said it: an accepted RFC, a closed `decision` issue, a pull request, or the project thread (name the thread and time).
  - **Serves:** the standing principle it serves (P1-P10 in [the consistency audit](../issues/consistency-audit.md#the-principles-checked-against)), or `—`.
  - **Recorded in:** where it binds in the repository: `spec`, `RFC nnnn`, `issue <name>`, `PR #n` while unmerged, or `notes only` when nothing in the repository records it yet. A `notes only` decision is a debt: the next pull request in its area records it.
  - **Audit:** the conflict row in the consistency audit, if any, or another decision it conflicts with.
  - **Superseded by:** only on a decision a later one reverses: a link to the later decision's file.
- **The index.** Run `cargo xtask decisions` from `compiler/` to generate a local `design/decisions/INDEX.md` from the current decision files. Git ignores the index. `cargo xtask check` validates the decision files directly, including aliases and supersession links. `cargo xtask pr-check` fails when a decision file is deleted or renamed or when a branch commits the generated index.
- **Superseding.** A later decision that reverses an earlier one adds a new file and adds a `Superseded by` line to the old file. Nothing else in an old file changes.
- **Provisional calls.** A call an agent makes on the owner's behalf (a reversible choice built and logged for review) is not a decision. Its title begins `PROVISIONAL (agent): ...`, and it becomes a decision only when the owner confirms it; then the title is reworded and the Source names the confirmation.
- **Before proposing.** Read the decisions for the rules a question touches (`grep -l 'ops.loop' design/decisions/*.md`). A proposal that conflicts with one says so and links it.

Decisions D1-D113 were seeded on 2026-12-16 from [the consistency audit](../issues/consistency-audit.md), Part 2, which cites the conflicts in its Part 1 (A, B and C rows). Decisions D1-D167 were one table in this file until 2026-12-18, when they were split into one file each so that branches stop colliding on the next number.
