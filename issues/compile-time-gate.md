# How the compile-time gate is set

- **Kind:** decision
- **Status:** open

## Question

Continuous integration fails a pull request if a measured stage executes
over 5% more instructions than at the base, unless the pull request has
the label `compile-time-change`. Are the limit, the label and the
instruction to agents what is wanted?

## What was done

- `cargo xtask bench-gate` counts instructions with valgrind on the core
  checker (two generated programs), the parser (a megabyte of the litmus
  programs) and name resolution (20 copies of them as a package), built at
  the base and at the branch on the same machine.
- The limit is 5%, changed with `--limit`.
- The label `compile-time-change` skips the job. It does not exist in the
  repository yet; nor does `expectation-change`, which skips the
  expectation guard. A label has to exist before it can be put on a pull
  request.
- AGENTS.md tells agents to record a run of `cargo xtask bench` before and
  after changing a measured stage, and to say in the pull request what
  the two lines show.

## Options

- The limit: 5%, or another figure, or one per stage.
- Create the two labels, or name others.
- Keep the instruction to record runs, or drop it in favour of the gate
  alone.

## Log

### 2026-11-30, PR #5

Set when the gate was added; listed in that pull request's description and
not recorded as an issue until the open questions were gathered in one
list.
