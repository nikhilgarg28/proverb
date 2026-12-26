# Operators as declared functions

- **Kind:** decision
- **Status:** open
- **Blocks:** [the build](declared-operators-build.md)
- **Rules:** `ops.declared`, `ops.declared.value`, `ops.declared.proof`, `ops.declared.scope`, `ops.result-facts`, `core.check.prim`, `core.check.prim.gives`

## Question

The owner asked on 2026-12-26 for an RFC and a plan that move all integer operators to
declared functions, with what they give in `gives`.
[RFC 0164](../design/rfcs/0164-declared-operators.md) is that RFC. Is it accepted, with these
choices?

| # | Question | Options | Recommended |
|---|---|---|---|
| Q1 | Is `r === a + b` a fact in scope after each `+`? | (a) No. The core defines `r` as `a + b`, and the declaration's first entry says so. (b) Yes, as after an ordinary call | (a). (b) needs no rule of its own, but it refuses programs that check today: a proof after two branches that compute the same, and any proof about a variable after 64 sums of it |
| Q2 | How does a declaration prove a fact that `_` can't, such as `a / b <= a`? | (a) It has a body that runs the operator and names the proof. (b) A table of proofs in the compiler | (a). A new fact is then a change of foundation only. It costs about 40 lines in the trusted checker, which has to see that the body does nothing else. (b) needs the same lines |
| Q3 | Does `/`, `%` or `>>` by a numeral put its fact in scope? | (a) No, as today, since `linear` knows more about these. (b) Yes, so that there is no exception | (a). (b) refuses a proof about a variable after 20 different quotients of it |
| Q4 | Do std's methods that are one instruction, such as `wrapping_add`, change too? | (a) Yes, in the last step of the build. (b) Not now | (a). Dev builds then run them in place, about twice as fast in a loop of them. It first needs [a bug with large arrays](operators-on-elements-of-large-arrays.md) fixed, which `^` has today |

## Log

### 2026-12-26, project thread "Move integer operators to intrinsics"

The owner: "For bitwise &, do we not return this from std/foundation or wherever else that
intrinsic is defined?", and "I want you to write an RFC + plan for it - we will have Codex
work on it and do the migration for all the operations. Also include in your plan how to
measure performance etc."

A trial compiler declared the 330 operators on integers and used them. Its numbers are in the
RFC, and the trial is in [spikes/declared-operators](../spikes/declared-operators/README.md).
