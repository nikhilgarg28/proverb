# Notes saved when the work was paused

Not for merging. This branch is PR 1349 with the fix for the hole that its
fourth review found (commits 5eac058baa and the one after it) and main joined.

- State: the core tests passed on the fix before main was joined. On the joined
  version, `chapter13_runs`, `xtask check` and the rule inventory passed. The
  core, testkit, elab, erase and types tests, clippy, `lean-compare erase` and
  the new test `a_model_is_read_only_through_a_type_in_scope` have no result.
- Next: join main (only `CORPUS_SIZE` conflicted so far), export, run all
  suites, get the fix reviewed, push it to `claude/signature-scope`, and use
  `pr-1349-body-once-the-fix-is-pushed.md` as the description.
- `reviewer/`: unfinished probes of the stopped second look at the fix.
- `names.md`: the list of names that the core checker doesn't check yet.
- `scratch-names2.lean`: proves `2 = 1` through a trait's interface. The fix is
  on `claude/interface-scope`.
- `src-iface`, `src-c`, `scratch-sig`: source probes.
