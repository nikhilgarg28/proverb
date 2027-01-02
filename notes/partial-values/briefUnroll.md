Build RFC 0256, the proof strategy `unroll`. Nikhil accepted it on 2027-01-02. Read design/rfcs/0256-unroll.md, spec/256-proposed-unroll.md, litmus/logic-unroll, spec/101-proposed-proof-strategies.md and compiler/crates/elab/src/from_typed/strategy.rs. Your branch starts from claude/rfc-0256-unroll (PR 1366), which has main of this evening in it.

What to build
1. The built-in step `Goal::unroll` and the fn `unroll(g)` in `std::proof`, next to `linear` (foundation declaration, std re-export, prelude entry, `STEPS`, `goal_step`).
2. The range forms exactly as the rule's table gives them, on the goal as the kernel has it, without opening a definition. Evaluate each bound as `compute` does, without facts, to a number.
3. For each number in rising order: the goal with the number for `i` and proofs of the bounds at it in place of the bound premises (also inside `t[i]`), proved by `check` with the facts of the goal. Charge each goal to the run before the next is made. Assemble one proof that the kernel checks. Prefer a proof term that stays linear in the number of cases and not too deep: 1,024 cases must check without overflowing the stack.
4. The failure: the first number without a proof is the goal that the error shows. If the form doesn't fit or a bound isn't a number, the error shows the goal itself.
5. The hint on P0312 (`logic.strategy.unroll.hint`), with the spelling for its place: `prove!(_) by unroll` for a hole, `f(..) # (prove!(_) by unroll)` for the `needs` of a call. It must not run `unroll`.
6. Rendered tests for the hint, for a goal with an unknown bound (no hint), and for the first number that fails. Add `usize` and `Int` ranges, `hi > i`, `U && L`, and an extra premise after the bounds to the tests.

Rules
- `_` must not change: no new step in `check`, and no cost for a program that doesn't use `unroll`. Nothing new is trusted. If you need a kernel rule, stop and say why.
- litmus/partial/finish-array.* need `std::partial`'s array `finish`, which is in PR 1359 and not on main. Leave them as they are and don't build that here.
- Follow AGENTS.md: remove the two rows from lean/Reference/rule-unbuilt.tsv and update the chapter's "not built" text, since this build finishes both rules. Don't change accepted examples.
- Run builds and tests with ~/.local/bin/qcargo in the job queue, not directly on the Mac: its disk is tight. Only the time measurements run on the Mac. Don't run the full Lean kernel test, the full type comparison, or work on floats. Use no subagents.
- Measure `check` for a range of 4, 64 and 1,024 numbers, each with one fact in scope or a fact that covers them, and say how it grows.

Finish with a draft PR against main (base branch main; say that it contains PR 1366), with headings Kind, What authorizes it, Expectation and trust changes, Verification. Start its description with these two lines exactly:
<!-- claude-projects-attribution: {"github_login":"nikhilgarg28"} -->
_Requested by **Nikhil** · [project thread](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAH46QD8GPKCifo4wcRUTjWmT)_
Don't merge it. Report what you built, what you tested, the times, and anything uncertain.
