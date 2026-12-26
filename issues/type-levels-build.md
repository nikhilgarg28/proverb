# Build types' levels

- **Kind:** task
- **Status:** open
- **Rules:** `logic.level`, `logic.level.param`, `logic.level.arg`, `core.level`, `core.level.check`, `core.kernel.level`

## Goal

[RFC 0159](../design/rfcs/0159-type-levels.md): generic code works for types that
hold typed memory's records, and the hand-made second copies are gone.

This waits for the owner's decision in [type-levels](type-levels.md), and then for
PRs 836 and 839 to 843. They change `proof_kernel.rs`, `inductive.rs` and the term
store. The plan is for the kernel that they leave: a constant with its list of
levels in its id, and calls stored whole.

## Steps

Each step is one pull request that leaves main green. Steps 1 to 4 accept and refuse
the same programs as before, because no program has a mark before step 5. "Work" is
the number of instructions that the kernel runs to check std on one core, counted with
`valgrind --tool=callgrind`. The count is exact, while times on the machines we have
differ by 3% from run to run. The limits are the trial's numbers and one percent.

| Step | What | It is done when |
|---|---|---|
| 1. Lean model | `Proverb/ProofKernel.lean` passes level parameters to Lean's kernel. `CoreSpec` gets the marks, the level parameters of a declaration and `core.level.check`. `Ledger.lean` holds for stakes of every level. The file format of the core gets levels and marks, and a program says whether it has marks. Without them, everything is as today | Lean refuses a wrong number of levels, `Prop` for a level parameter, a parameter that the declaration doesn't have, a field above its type, and a record for an unmarked parameter. Every recorded core program has the verdict it had |
| 2. Kernel: definitions | Levels with parameters, and definitions and proofs that have them, in the Rust kernel, the store and the stored file, whose version goes up | `diff-proof` compares both kernels on generated terms with levels, right ones and damaged ones, with no difference, and so does `diff-store`. Work is within 5% of main's. The stored file of std has the same size |
| 3. Kernel: types | Inductive types, constructors, projections and recursors with levels, and `funext` with two. The special cases for the second level go. `semanticFunext` stays as a name for `funext` at its levels, since elaboration still writes it. If RFC 0127 is built by then, its groups are included | As step 2, with generated types. The trial's version of std, with levels in it, is accepted: 338 types, 3,940 definitions, 11,143 proofs. Its work is within 8% of what main needs for std without levels |
| 4. Core | For programs that have marks, Core gives contexts, interfaces and witnesses their levels, and checks the level of each type argument | `lean-compare` agrees on all core programs and on new ones with marks, for each part of `core.level.check`. The core program of `ghost-argument` is accepted with its parameter marked and refused without the mark, by both |
| 5. Elaboration | Marks from declarations, for every program. Levels computed where numbers are written today, in about 180 places. The derived `DecidableEq` with all arms at one level. `pack_record` over a stored type. P0336. Core drops programs without marks | The 20 examples of the RFC have the verdicts it gives, but for the two with `member-parameter` if their P0300 is still there. They are litmus examples and are run. Every other recorded program has the verdict it had, or its change is listed and explained. `check` of the LevelDB port runs at most 2% more instructions than on main. After an edit of one function's body in it, the same declarations are checked again as on main |
| 6. Remove the copies | `$semantic.*`, `semanticFunext`, `specialize_large`, `specialize_scoped`, the larger `Option`, the written-out bodies | None of these names is left in `compiler/` or `lean/`. Std has fewer terms than before step 5, and work is within 5% of what main had before step 2 |
| 7. Std and texts | `Heap`'s own `stake_trans` and `stake_sym` give way to `foundation::logical`'s. The rules move to chapters 5 and 13, with the revisions that chapter 159 lists. The issues are closed | CI's check that Lean's kernel accepts std's proofs passes with levels, with none refused and no more out of time than before. `cargo xtask check` passes |

Steps 1 and 2 can be written side by side. 3 needs 2, 4 needs 1 and 3, and the rest
go in order. If step 2 or 3 misses its limit, it is profiled before the next one
starts, and the owner hears of it. Until step 5 lands, stopping leaves a kernel with
a feature that nothing uses, and it can be taken out by reverting whole pull requests.

## Where the risk is

- **Step 5 is the largest.** Elaboration writes a level next to many types, and a
  wrong one shows only as a proof that the kernel refuses (P0907). Working out the
  level from the type in one function, in place of a number at each place, is the
  first commit. It changes nothing until marks are read.
- **Another derive may have the problem that `DecidableEq` has,** a `match` whose arms
  are types of different levels. The trial saw only the derives that std uses. Every
  derive gets a test at a record.
- **More than 256 lists of levels** in a large program: such constants need a
  node of their own in the store. Std has 205. Step 5 reports the number for the
  LevelDB port.

## Out of scope

`Vec`, `Box` and other containers over any Corp (RFC 0157, paused by the owner), and
functions without a `Logical` bound that take records.

## Material

The trial kernel, the script that reads std's term file and the check with Lean's
kernel are not in the repository. Step 3 uses them to put levels into std.

## Log

### 2026-12-26, project thread "Make generic code work with Heap"

Planned with RFC 0159.
