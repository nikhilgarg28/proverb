# Task: `drop` for tuples in generic code

Repo: nikhilgarg28/proverb. Read AGENTS.md first. Start a branch from current main.

## The gap
`let p: (Vec<u32, Malloc>, u32)` is already dropped part by part. But no
implementation of `Drop` for a tuple stands behind the bound `T: Drop`, so
`Vec<(Vec<u8, Malloc>, u32), Malloc>` is linear and `std::mem::drop` refuses
the pair. See issues/drops-of-parts-not-built.md.

## Rules that decide it (already accepted, don't change them)
spec/49-proposed-drop-contracts.md: `values.drop.discard` (a tuple that isn't
`Discard` but whose components are each `Discard` or `Drop` gets the drop that
`values.drop.derive` would give a struct with those fields; every `Discard` type
meets `Drop<Gives = ()>`), `values.drop.call`, `values.drop.derive`,
`perm.tuple.parts`, `perm.merged`, `mem.containers.drop`.
RFC: design/rfcs/0049-drop-contracts.md, "Structs, enums, tuples and closures".

## A working trial
Commit 0f76257a7d on branch claude/drops-of-parts. Cherry-pick only that commit
(`git cherry-pick 0f76257a7d`, applied without conflict to main on 12-30; the
branch's older commits are already on main in another form).
- compiler/xtask/src/stdgen.rs generates foundation/marker/tuple.prvb: one
  `impl Drop` for each arity 1 to 12 (same limit as the other tuple impls),
  with `Needs` = tuple of the parts' `Needs`, `NeedsMut` = nested `Merged`,
  `Gives` = (), and an empty body. foundation/lib.prvb includes it.
- compiler/crates/types/src/queries/environment.rs `supplies_drop`: for a
  `Discard` tuple the compiler's built-in implementation applies, not the new one.

## Still to do
1. Core: make it choose the same way as the type checker
   (compiler/crates/core/src/generics/instances.rs, `drop_of_discard`).
2. `?Send`: check the generated bounds; a component that isn't `Send` must work.
3. Lean reference type checker (lean/Reference): check whether it needs the same
   choice. Not checked yet. Language changes go into Lean first.
4. Check that each tuple behaves like a `#[derive(Drop)]` struct with generic
   fields of the same types, including one part needing `&Heap` and another
   `&mut Heap`. If they differ, report it instead of choosing.
5. Tests: examples in litmus/ or litmus-packages/drop-contracts/, marked for the
   rules above. Update the issue file (arrays, closures, trait values stay open).

## Accept
accept-tuples.prvb and accept-pairs.prvb (in handover/tuple-drop/). Also every
`Discard` tuple under `T: Drop<Gives = ()>` with nothing to borrow.

## Reject
- A tuple with a linear component where `T: Drop` is asked; the existing
  litmus-packages/drop-contracts/tuple-of-linear.reject.json and
  tuple-of-file.reject.json must stay rejected.
- Dropping a tuple of vectors without `&mut Malloc` in scope, directly or
  through a generic function whose caller doesn't list it.

## Out of scope
Arrays (need a Core built-in with a loop and a short design), closures, trait
values.

## Traps
- After editing foundation or std: `cargo xtask std`, then re-record the types
  crate's recorded outputs with `BLESS=1` and review the diff.
- A mistake inside foundation shows in `proverb check` only as P0907 or P0903
  far from the cause.
- Run with `PROVERB_DAEMON_IDLE=0` in tests that start `proverb`.
- Full tests of types, typed, elab (std_library too), core, erase, then
  `cargo xtask check`, clippy, and `cargo xtask lean-compare types` (takes about
  two hours; `--only <text>` for a part) with `lake build reference` first.
- If a change makes Core's base declarations differ, the stored programs in
  litmus-chapter13 must be exported again and `CORPUS_SIZE` checked.

Delete handover/ before opening the pull request.
