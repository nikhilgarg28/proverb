# CI helpers

`validation_scope.py` keeps design proposals separate from implementation
regressions. A design-only range may change spec/design, surface fixtures,
documentation, `spikes/` and CI tooling. Any compiler (including xtask), Lean, std,
core-fixture or unrecognized path selects the full proposed corpus.

For a design-only range, a detached worktree retains the proposed code but
restores surface litmus, package fixtures and diagnostic examples from the
merge base. New semantic expectations are listed explicitly as pending in
the job summary. When such a range also leaves `.github/` alone, its compiler,
model and regression corpus are exactly the base's, which main has already
checked, so CI skips the jobs that only run them (`skip_implementation`):
the tests in `repository`, and `model`, `model-proofs`, `model-types`,
`reproducible-linux-c`, `arm-linux` and `compile-time`. A range that changes CI itself still runs them. On a push to main the pre-push commit is the base; on a PR or restack
run it is the merge base with the target branch. The
original checkout retains every proposed fixture for repository, syntax and
expectation checks. An implementation PR always tests its complete corpus.
This does not establish semantic support for the design or waive failures in
existing regressions. No decided fixture is removed or weakened in Git.

Validation also checks that every Chapter 13 corpus path present at the
merge base is still present. For an intentional program removal, add or
update `litmus-chapter13-removals/<program>.md` with the reason in the same
change. Use the basename shared by the `.json` and `.core` files, including
its `.accept`, `.check` or `.reject` suffix. The shared `prelude.json` must
stay. The model job still checks that the committed corpus matches a fresh
export from Lean.

`python3 .github/scripts/test_validation_scope.py` checks the classification
boundary and actual worktree isolation. CI runs these tests before selecting
a validation root. `restack.sh` moves dependent branches after their base PRs
land; it does not merge them. `test_restack.py` tries it on small repositories
in the `repository` job.

`compile_time_policy.py` lets a restack `workflow_dispatch` honor the current
open PR's `compile-time-change` label, just as a pull-request event does. It
requires the same repository, branch, commit and main base; absent approval
runs the gate and a failed API read fails the job. Tests reject missing labels,
stale commits, other branches/repositories and closed PRs.

The comparisons with the Lean model run in four jobs side by side: `model`
has the model's own tests, `model-proofs` proof terms and execution, and
`model-types` name resolution and type checking, once for each pointer width.
They start from [`actions/model-setup`](../actions/model-setup/action.yml)
and share one Lean and one Rust cache, which only main saves.

Two comparisons take hours, so `ci` does not run them in full, on pull
requests or on pushes. [`lean-full`](../workflows/lean-full.yml) does, on main,
one run at a time: pushes during a run share the one that follows it. It also
looks every 30 minutes, and opens an issue if the comparisons fail.
In a pull request `model` builds the kernel's test without running it, and
`model-types` checks types only for the programs that the range adds or
changes. A change to the kernel, the Lean model or the type checker can break
programs it does not touch: for such a pull request, run
`gh workflow run lean-full --ref <branch>`.

`arm-linux` runs the tests of the backends, testkit, the driver and Jitter on
64-bit ARM, where C calls, atomics and machine code differ from x86-64. The
tests of the checker give the same answers on every host, so only `repository`
runs them.

## Reproduce a Linux C executable

After building `proverb-driver`, run the check on an x86-64 Linux Docker host.

```sh
python3 .github/scripts/reproduce_linux_c.py compiler/target/debug/proverb
```

The check writes a `Proverb.toolchain.toml` pinning the compiler and the
Linux/amd64 GCC image, then selects it with `--toolchain release`. It uses
one `Proverb.lock` to build a small two-package program in two clean source
trees at different paths. The native compiler and linker run with networking
disabled, the package builds use `--frozen`, and an invalid ambient `CC`
would catch a fallback. The check executes both programs and compares their
executable bytes and lockfiles. The result records the toolchain image,
compiler, lockfile and executable digests.
