# Build types' levels

- **Kind:** task
- **Status:** open
- **Rules:** `logic.level`, `logic.level.param`, `logic.level.arg`, `core.level`, `core.level.check`, `core.kernel.level`

## Goal

[RFC 0159](../design/rfcs/0159-type-levels.md): generic code works for types that
hold typed memory's records, and the hand-made second copies are gone.

The owner accepted the RFC on 2026-12-26 and gives this build to Codex. PRs 836 and 840 to 843 changed
`proof_kernel.rs`, `inductive.rs` and the term store, and the plan is for the kernel
that they leave: a constant with its list of levels in its id, and calls stored whole.

## Implementation results

The owner requested steps 1–7 together in [PR 864](https://github.com/nikhilgarg28/proverb/pull/864).
The driver matches the 18 required package verdicts. Both member-parameter
examples still give P0300. The Core check applies to every program.
Lean accepts 3,946 definitions, 333 inductives and 9,762 judgements from
std, with 13 unfinished declarations. Both negative controls fail as intended.

The std export retains only the prefix of the local context needed by each
judgement. This lets identical proofs under additional unused locals share a
check on replay. Against 39f0b68d, non-leaf terms fell from 853,167 to 679,295.
Callgrind counted 6,653,514,137 instructions for single-core kernel replay,
down from 8,240,413,557. This measures replay only.

The LevelDB instruction count and edit invalidation comparison remain open.
Main rejects the C import in port 19f6aee3. It also rejects the extern
signatures and Vec arguments in 7d81f53c.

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

## Hand-off notes

Names of functions are those at the head of PR 843 on 2026-12-26 (`b33b80f01`).

### What is decided, and what is open

The owner decided what the RFC and chapter 159 say. In particular a function's body never
decides what its type parameters take, programs write no levels, and `Note` in the RFC
goes without `Option`'s methods. A change of any of these is a question to the owner. The
steps, their order and their limits are a plan, and can change with a reason in the log.

`Vec` and `Box` over any Corp are not part of this. The owner paused them on 2026-12-26.

### Where things are

| What | Where |
|---|---|
| Levels in the Rust kernel | `compiler/crates/core/src/proof_kernel.rs`: `Node::Sort`, `constant_at`, `sort_of`, and the check that says "ordinary definition .. has no universe parameters" |
| Inductive types | `proof_kernel/inductive.rs`: `admit_inductive` takes only `Sort 1` and `Sort 2`, and refuses "recursive large records". `inductive_constant_type` gives constructors, projections and recursors their types |
| `funext`, `semanticFunext` | `proof_kernel/prelude.rs`, and `semanticFunextType` in `lean/Proverb/ProofKernel.lean` |
| Lean's side of the kernel | `lean/Proverb/ProofKernel.lean`: each `levelParams := []`, and `inductDecl []`. `lean/Proverb/ProofLibrary.lean` reads all of std for CI's check and needs the same |
| The stored file | `compiler/crates/store/src/terms/stored.rs`, `lean/Proverb/TermStore.lean`, `lean/Proverb/CoreSpec/TermStore.lean` |
| Type parameters in Core | `TyParam` and `Bound` in `compiler/crates/core/src/chapter13.rs` and in `lean/Proverb/CoreSpec/Syntax.lean`. The marks go there. `lean/Proverb/CoreSpec/Kernel.lean` makes contexts, interfaces and witnesses, with `.sort 1` for every type parameter |
| The proofs behind `trusted.deeds` | `lean/Proverb/Ledger.lean`: `class Charter (R : Type)` and the `variable` line below it |
| The level of a type in elaboration | `Env::level_of`, `Env::large` and `classify_records` in `compiler/crates/elab/src/from_typed/logic.rs`. `level_of` gives 1 or 2 and has four callers. It is the function to grow into the one place that knows levels |
| The second copies | `$semantic.` in `from_typed.rs` and `from_typed/logic.rs`; `semantic_traits`, `lifted_models` and `LARGE_OPTION`; `specialize_large` and `specialize_scoped` |
| Derived `DecidableEq` | `compiler/crates/elab/src/from_typed/derived.rs` |

This finds 137 lines of elaboration with a level in them, tests left out. Most of the
others are in `with_equation` (`declared.rs`), in `fuel.rs`, and where `large` is asked:

```sh
git grep -nE '&\[(0|1|2|level|u|v)(, *(0|1|2|level|u|v))*\]|Sort \{ (u|level): *[a-z0-9]+|levels: vec!\[[0-9a-z]' \
    -- compiler/crates/elab/src | grep -v tests.rs
```

### What is easy to get wrong

- **The numbers differ by one.** `Sort 0` is `Prop`, `Sort 1` is the RFC's level 0, and
  `Sort 2` its level 1. A level parameter `p` stands for `Sort 1` and above, so in Lean it is
  `Sort (p + 1)`. Because no parameter is `Prop`, the level of a function type is the
  larger of its two parts, unless its result is a proposition.
- **Two levels are equal only in one written form.** Keep the largest offset of each
  parameter, sort by parameter, and drop the number if some `p + k` is at least as
  large for every `p`. `levels.rs` in the trial does this.
- **Recursors take one level more,** for the result. Lean has it first, and the trial
  has it last. Choose one order, and turn it round in one place, where terms go to Lean.
- **Each type parameter needs its own level.** One level for a whole definition fails at
  `Pair<Rec, Nat>`, since a type has exactly one level.
- **`match` arms of different levels.** The derived `DecidableEq` computes a type with a
  `match`, with one arm at the level of `T` and one at 0. The smaller arm has to be wrapped.
- **The mark is trusted where no body is checked.** For the trusted functions of
  `foundation::perm` this is why step 1 changes `Ledger.lean` before any mark exists.
- **Bounds count too.** `A: Logical + Copy + Need` is ordinary if `Need`'s `Self` is. The
  first draft of the RFC missed this. Declarations that use each other are decided
  together: start with every parameter that the table allows, and take away until nothing
  changes.
- **Core has a gap today** that step 4 closes: it accepts `ignore<Rec>(a)` for a function
  that was checked for ordinary types only. The RFC has the program. Don't rely on Core to
  report a missing mark before that step.

### What was tried

[spikes/type-levels](../spikes/type-levels/README.md) has a trial kernel as a patch, with
how to run it, its numbers, and what not to copy from it. It answers whether std passes and
what it costs. It is not a start of the build: it puts levels into std's finished
definitions and does not touch elaboration, Core or the Lean model. Step 3 can use it to get
a std with levels before elaboration writes any. PR 841 changes the layout of the term file,
so `nodes.py` there needs a change first.

An adversarial review of the design found no way to prove something false. Not tried by
anybody: elaboration that writes levels, a user's program, and derives that std doesn't use.

### Other work in the same files

- RFC 0127, types that contain each other, is accepted and adds groups of inductive types.
  Whoever comes second includes the other's case, as step 3 says.
- RFC 0166 lets a `Rec` also hold the exact type of its value, with the type's arguments, to
  close a soundness hole. On 2026-12-26 it is proposed in PR 876 and not accepted. It changes
  no rule of RFC 0159 and adds to them. If it is accepted, read `spec/166-proposed-exact-types.md`
  there before step 4, for three things:
  - `mach.type.records` says which types have no exact type: those with a value among their
    arguments whose type isn't ordinary, such as `Holding<HeapStake, Heap, x>`. By `logic.level`
    that type is ordinary, because its level comes from its fields. `HeapStake` itself has an
    exact type.
  - `mach.type.arg` says where such a type is refused, with P0336 too. That covers the type
    parameters of all functions, marked or not. The type of a value argument there is one more
    place that takes only an ordinary type, so it can take a mark away in step 5.
  - `core.type.exact` gives a type parameter up to three more variables, of `Type 1`, next to
    those that `core.level` speaks of.

  Std's proofs make no record of a type without an exact type (checked on the term file of
  2026-12-26). Type arguments of calls in function bodies were not checked here.
- PR 625 changes the kernel too. Several open pull requests add cases to
  `lean/Proverb/CoreSpec/Kernel.lean`.

## Log

### 2026-12-26, project thread "Make generic code work with Heap"

Planned with RFC 0159.

The owner accepted the RFC and gives the build to Codex. The hand-off notes and the trial
were added.
