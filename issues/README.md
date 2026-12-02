# Issues

An issue records work that is not done: a question only the owner can
answer, a piece of design work, a task, or a soundness problem. One file
each, changed only through pull requests.

## Format

```markdown
# Cleanup on early exit

- **Kind:** decision
- **Status:** open
- **Blocks:** the first worked example
- **Rules:** `ops.try.linear`

## Question
...

## Log

### 2026-11-30, PR #4
Raised while writing the decoder example.
```

A file is `<name>.md`, lowercase and hyphenated. The name is permanent:
examples and other issues link by it.

| Kind | Meaning | Body |
|---|---|---|
| `decision` | A question only the owner can answer | Question, what it blocks, options, an example if one helps |
| `design` | Design work: a design record, rules, examples, or a spike | Scope, and the questions it must answer |
| `task` | Implementation or tooling work, written as a contract | Goal, required behavior, what is out of scope, how it is verified |
| `soundness` | Something accepted that should not be, or a hole in [the trust model](../design/TRUST.md) | What is accepted, why it should not be, a reproducer, the impact |

| Status | Meaning |
|---|---|
| `open` | To be done or decided |
| `later` | Recorded so it is not forgotten; not scheduled |
| `closed` | Done; a `- **Closed by:**` line says what closed it |

The last section is `## Log`: what was found, asked, answered and decided,
each entry headed `### YYYY-MM-DD, <where>`. Entries are added, never
changed. A `decision` closes only when the owner decides it.

`cargo xtask check` validates the header lines and that every rule named
exists. `cargo xtask questions` writes `QUESTIONS.md`, a list of the open
decisions, soundness problems and design work, from the issues as they
stand; it is generated when wanted and not kept in the repository. `cargo xtask context <rule>` lists the open issues about a rule.
