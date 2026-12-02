---
name: design-record
description: Draft or revise a design record for a change to the language.
---

# Writing a design record

For a new proposal or a substantive revision, use the [RFC playbook](../rfc/SKILL.md).
The instructions below describe maintenance of legacy unnumbered records;
their existing decisions and paths are preserved.

1. Start from the problem, with a program that shows it. Say what other languages do.
2. Give the options, each with what it costs. Recommend one.
3. List the decisions the owner must make as a table: the decision and your recommendation.
4. Set `- **Status:** proposed`. Only the owner accepts.
5. When it is accepted and you are asked to record it: add the rules to `spec/`, list them in the record under `## Rules`, add an accepted and a rejected example for each, add a `CHANGELOG.md` entry that says what was true before, update `design/TRUST.md` if trust changed, and close or extend the issues it answers.
6. Write canonically: the record describes the design, not the conversation that led to it, and names no other project.
