# Workspace recovery

This branch preserves two incomplete investigations after the workspace exhausted its process table.

## RFC 0202 compiler trial

The trial started from `f1c012a36d8826e5a54599d2913f4f4410aa87af` on the pre-merge #1036 branch. Apply `rfc0202-trial.patch` to that revision and copy `rfc0202_trial.rs` to `compiler/crates/testkit/tests/` to recover the experimental work. The patch includes the 23 explicit standard-library wrappers and the audit instrumentation. The build of the migrated library stopped during worker creation. The production implementation belongs on current main and still needs the diagnostics, fixture verification, and compile-time gate requested on #1039.

## Lean certificate case_00395

`case-00395/` has the exact Proverb reproducer, compiler fixture JSON, certificate and last trace. The two tracing tactic files are experimental copies from the prior workspace. The trace reaches the loop-entry proof after the explicit local witnesses finish the arrival proof. The structural recursion fix is already on the base of this recovery branch. Rebuild `ElabTests` before trying the certificate again.

`lake env lean -j1 -M4096 ../recovery/case-00395/Case395.lean`, from `lean/`, is the focused certificate invocation. The generated agreement runner on the model branch also applies the process RSS limit.

## Running Proverb in the fresh Linux workspace

Run test suites, trials, and generators that start `proverb` through the
subreaper. Set the daemon idle limit so the wrapper can collect the
finished daemons before it exits.

```sh
cat /sys/fs/cgroup/pids.current
PROVERB_DAEMON_IDLE=0 python3 /path/to/recovery/reap.py <command> ...
cat /sys/fs/cgroup/pids.current
```

[Workspace instruction](https://github.com/nikhilgarg28/proverb/pull/1035#issuecomment-8215679469)
