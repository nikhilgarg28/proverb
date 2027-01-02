# Backup: joining the macro build (PR 1281) with main

Paused on 2027-01-02. This branch is a backup, not for merging.

The remote branch `codex/typed-macros-build` has since been rewritten and was
at `c3e4b10653` when this was saved. It does not contain `f8dbb82cd6`. Compare
with it first: this join may no longer be needed.

Parents: the macro branch at `f8dbb82cd6`, and PR 1338 joined with main at
`832293dc6e`. All conflicts are resolved and `cargo check --all-targets` passed
at `c5e235b1c3`. The commit after it changes one test and one Lean file.

## Unfinished
- The standard library does not elaborate, so most driver tests fail. In
  `std/cmp.prvb`, `impl Structural for str`, the last line is reported as "a
  strategy that is no function". With `_` in place of `prove!(_) by search` the
  error is P0312 on that line. The dependency order was checked and is right.
  The kernel gives no type to any term in that context, which suggests, but
  does not prove, that an entry of it is ill-typed. Look at the type of `same`
  and at how main changed the model of `str`.
- `eval/tests/expressions.rs`: 8 failures. Most are cost numbers from before
  main counted nodes and 64 bytes for each. Two tests (the long array and
  admission through addresses) state rules that main replaced.
- `eval/tests/forms.rs`: one failure. The message in `eval/src/lib.rs` should
  be "call outside the admitted code", as in Lean.
- `resolve/tests/macros.rs`: `module_header_function_inputs...` fails, because a
  template with `let x` before `$(f.arguments)` is no longer refused. Cause
  unknown. The name clash on `select` in another test is fixed, not rerun.
- `TreeRun.lean`: two complaints fixed, not rebuilt. Lean's `MacroRunTests`
  still has the old costs.
- Not run: types, elab, the macro examples, incremental, `xtask check`.
- `Coerce` and `Common` are ordinary impls marked by the attributes
  `every.coerce` and `every.common`, since macros retire `derive impl`.

`notes/` has the review's test programs, `scripts/` the conflict scripts and
the review text, `join-logs/` the first test runs.
