# RFC 0165: `linear` counts only facts that can help towards its limits

- **Status:** accepted
- **Issue:** issues/linear-counts-facts-that-help.md
- **Supersedes:** none

## Summary

`linear` considers at most 64 facts and 64 atoms (RFC 0122). A fact that can't
be part of any refutation no longer counts, and neither do the atoms that only
such facts name.

## Motivation

A run-time `m = x & 15` puts `m <= x && m <= 15` in scope (RFC 0156). In a
function with 32 masks of one variable `x`, those are 64 facts that mention
`x`. Before this RFC, `linear` then proved nothing more about `x`, not even
`x + 1 <= n` from `x < n`. Yet none of the 64 says anything about `x`: `m` may
be 0, and then they all hold.

## Design

A fact can't help when some value of an unknown makes it hold, whatever the
other facts say. There are two cases:

- It bounds from **below** an unknown that nothing bounds from above. The
  unknown may be as large as the fact needs.
- It holds once every unknown that it bounds from **above** is 0, and nothing
  bounds one of those from below. Every atom is at least 0, so 0 is the value
  that is easiest to meet.

Such facts are dropped until none is left, since dropping one can leave another
unknown bounded on one side only. The rest are counted.

The goal's denial always counts. So does an unknown of a `!==` fact or of a
subtraction, on both sides, because the cases of `logic.hole.linear.split` can
bound it on either.

What `linear` proves below the limits is the same with and without the dropped
facts, so a compiler only has to look for them past a limit. Ours does that, in
one pass over the facts.

Measured on 2026-12-26 with the build, on main at 39f0b68dde:

| | Before | After |
|---|---|---|
| Masks of one variable in a function | 31 | 600 and more |
| The 3,508 programs in the repository | | the same results |
| Instructions to check std | 40,322 million | 40,331 million |
| 100 goals that fail after 400 masks | 0.39 s | 0.40 s |

## Rules

| Rule | Examples |
|---|---|
| `logic.hole.linear.facts` | `litmus/logic-hole/linear-65-facts-no-help.accept.prvb`, `litmus/logic-hole/linear-65-facts-that-count.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None |
| Contracts, logic and proofs | Holes that failed on a limit may now be filled. A proof found before is found as before |
| Ownership and permissions | None |
| Erasure and runtime behavior | None |
| Modules, compilation and caching | Only a goal past a limit costs more, one pass over its facts |
| C interoperability | None |
| Diagnostics | Past 64 facts of which few can help, the message says that the facts don't imply the goal and no longer names the limit |
| Trust model and Lean model | None. The kernel checks the certificate as before |

## Alternatives

- **Count every fact.** Code with many masks of one variable then needs its
  bounds proved by hand.
- **Raise the limits again.** It moves the same problem, and makes a goal that
  fails slower.

## Prior art

Fourier-Motzkin elimination drops an unknown that is bounded on one side only
together with all of its rows. This is that step, taken before the count.

## Unresolved questions

None.
