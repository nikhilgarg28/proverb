# Handoff: `const fn` (RFC 0243), paused 2027-01-01 (Pacific) at Nikhil's request

Nikhil asked all threads to back up and stay paused until they say to go on.
This branch holds notes only. It is not for a PR or a merge.

## Merged
- PR 1308 (RFC), PR 1307 (evaluator), PR 1320 (source check of `const fn`).

## Open, all draft
| PR | Branch | Head | State |
|---|---|---|---|
| 1351 | `codex/const-made-statics` | 9bef03f44b | core of made statics, reviewed; restacked on main, CI not yet read |
| 1358 | `codex/const-static-initializers` | 0fc7114f6d | source side with `Atomic::new(0)`, reviewed and fixed; on 1351 |
| 1362 | `codex/const-array-core` | 9d3c7f2472 | array blocks, core and source, reviewed; head is a WIP backup mid-restack |

## Next steps
1. In 1362, regenerate the Lean prelude against main and verify the exports.
2. Check CI on 1351; make it green and offer it to Nikhil, then 1358, then 1362.
3. Merge newer main upward again (it has moved since the restack).
4. Then ordinary constants, then what is still unsupported in static data: null and
   empty pointers, projected addresses, generic callbacks, `Vec::new`.

## Open points
- 1362 removes 7 more parser exemptions; the `expectation-change` label is Nikhil's to grant.
- Two RFC 0243 examples write `empty::<T>()`, which is invalid; `empty<T>()` works.
- RFC examples write `Relaxed`; std wants `Relaxed {}`.
- The two Mutex examples need std work that doesn't exist yet.
- An unoptimized diagnostic build overflowed the daemon stack; normal builds passed.
- The compile-time cost of the keyword was never measured beyond the CI gate.
- Seam with the concurrency thread: that thread owns what a shared static is and how it
  is named; this work owns `Atomic::new(0)` to the static's initial data.
