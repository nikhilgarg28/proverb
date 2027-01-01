---
name: rfc
description: Draft or revise a numbered Proverb RFC, with rules and boundary examples.
---

# Drafting an RFC

1. Read AGENTS.md and [the RFC process](../../../design/rfcs/README.md).
   Read the affected rules with `cargo xtask context`, their accepted
   records and related issues. State conflicts with existing decisions.
2. Copy the template to the next unused number. Keep it `draft` while
   writing and reviewing. Only the owner authorizes acceptance/rejection.
3. Start from concrete programs. Give precise rules, alternatives, costs
   and all interactions. List the decisions and recommendations in the
   linked decision issue.
4. Include proposed spec text and examples in the same PR. Every added or
   changed rule has a Rules row with acceptance/rejection examples. Follow
   the litmus playbook, or use package cases for manifest/package behavior.
   Preserve existing expectations. Paper examples are not test executions.
   List each added or changed rule in `lean/Reference/rule-unbuilt.tsv`.
5. Run repository checks, commit, and run pr-check. Open a design PR using
   the template, identifying its dependencies and validation limits.
6. Obtain an adversarial review in a fresh session. A separate review
   agent is appropriate; it reads the proposal and affected rules and
   reports findings without writing the proposal. Fix or answer the
   findings, then mark the RFC proposed. Report review limitations.
7. Record an owner decision only when asked. Build PRs implement accepted
   rules, with the Lean model first when the core semantics are affected.
