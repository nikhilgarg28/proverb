# An edit can turn an unchanged lemma into an internal error

- **Kind:** task
- **Status:** open
- **Rules:** `mod.check`

## Goal

A check that reuses cached results gives the same answer as one that
starts without them.

## What happens now

A program that checks is edited in place: a closure binder is renamed, some
calls are wrapped over more lines and one hole gets a name. The next check
rejects a lemma that the edit did not touch:

```
error[P0907]: the compiler broke one of its own rules: the proof checker
rejected the definition of `exchange_permutation`: `exchange_permutation` is
not admitted: logical argument has the wrong type
```

The same edited file checks once the cache is removed, or under another
path. The lemma passes an equation, a closure and another lemma's result to
`std::logical::subst`.

The valid program is rejected. No case of an invalid program being accepted
is known, but the cached result and the program have come apart, so that
has to be ruled out too.

## Reproducer

Check `std/slice/sort.prvb`'s lemmas up to `exchange_permutation` as one
file, make the edit above, and check again with the same
`PROVERB_CACHE_DIR`. Dropping any one of the 32 functions left in that file
makes the failure disappear, so it probably depends on how results are
grouped or numbered. The two versions of the file are 760 lines each and
are attached to the pull request that raised this.

## Required behavior

The second check succeeds. A test edits a package in place, step by step,
and compares every cached check with a fresh one.

## Out of scope

The speed of a warm check.

## How it is verified

The reproducer passes, and the new test fails when the fix is reverted.

## Log

### 2026-12-23, the heapsort for unstable slice sorts

Met while writing its proofs. The compiler was built from the slice and
array stack at d4e9dd4f9.
