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

### When validation runs

[`ci`](../workflows/ci.yml) calls the compiler, runtime benchmark correctness
and website checks for ready PRs. Only the compile-time, expectation-change,
and landing-step labels retrigger validation. Draft, close and convert-to-draft events
can cancel an older run for the same PR. They use no validation runner. The
`validate / merge-ready` job requires applicable jobs to pass and accepts
skips only for the approved design scope or compile-time label. A workflow on
the default branch reports that verdict as the `Proverb CI` commit status.
Both regular PR CI and restack dispatch can report it. Use that single status
in main's ruleset after verifying both paths. Backfill existing ready PRs
before enforcing it.

Main validation, runtime recording, the website, and Lean start on pushes
to main. Each workflow keeps one run and the latest waiting revision. A
30-minute scheduled fallback checks for a revision that has not been run.
GitHub may deliver scheduled events late or drop them. An idle event uses
only a small history check. The compiler compares the current revision with
the previous completed batch that ran compiler checks, or with its parent on
the first run. Cache writes still come from main and the PR instruction gate
still compares with the PR base.

Run `gh workflow run ci.yml --ref <branch> -f group=scope` for a lightweight
scope check. Omit `group` to run the compiler suite, or select a job in the
dispatch form. Add `-f revision=<sha>` to check out a specific commit.
`runtime.yml`, `website.yml` and `lean-full.yml` also accept a revision.
Lean offers `kernel` and `types` groups. GitHub loads the workflow from the
dispatch ref, and the selected tests and helpers run from the checked-out
revision. Manual test runs do not produce the required PR check.

`restack.sh` moves dependent branches after their base PRs land. Its workflow
responds to merges on main, with a 30-minute fallback independent of validation. A push
with the restack token does not start ordinary PR CI, so restack dispatches
the full PR validation for each moved ready PR. It leaves drafts to their
ready-for-review event. If dispatch fails, retry with
`gh workflow run ci.yml --ref <branch> -f restacked-pr=<number>`.
`compile_time_policy.py` verifies the matching live ready PR and passes its
labels, title and body to the same guards used for a regular PR run.

### Agent build caches

`job.yml` can restore the compiler dependency cache from the main
`repository` job, with the same Rust toolchain, platform and Cargo settings.
Cargo checks dependency fingerprints and builds the workspace crates from
the submitted snapshot. The cache excludes workspace artifacts. Lean jobs
on x86-64 restore the same toolchain and Lake build used by the model jobs.
The Lean key includes the sources and build configuration. Agent jobs
restore only an exact match because commands such as `lake env lean` can
consume compiled imports without checking Lake's build traces.

Agent dispatches have read-only cache tokens, including dispatches on the
main ref. The automatic compiler and model jobs on main keep the shared
entries warm. The model job saves its Lean cache after a successful build
and test. The agent runner restores Lean artifacts for direct `lake build`,
`lake exe`, and `lake lean` commands that use normal dependency checks.
Shell wrappers and commands such as `lake env lean` use a fresh build
directory. This uses the existing cache keys and storage allowance.
Set `restore-cache=false` in a manual dispatch to measure a cold run.

The comparisons with the Lean model run in four jobs side by side: `model`
has the model's own tests, `model-proofs` proof terms and execution, and
`model-types` name resolution and type checking, once for each pointer width.
They start from [`actions/model-setup`](../actions/model-setup/action.yml)
and share one Lean and one Rust cache, which only main saves.

Two comparisons take hours. [`lean-full`](../workflows/lean-full.yml) checks
them on main every 30 minutes, one run at a time. It opens an issue if the
comparisons fail.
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
