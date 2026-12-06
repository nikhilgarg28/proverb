# Edit scenarios for development builds

**Question.** On a warm cache, how much of a cold development build does each
common edit recompute, and where does the remaining time go? What does
reverting the edit cost?

**What was tried.** `gen.py` writes a package of 40 modules, each with one
struct and 50 functions; every function calls one function in the previous
module. `run.py` builds it cold, again unchanged, and then after each edit
below. Each edit is measured, then reverted and measured again as
`<scenario>-revert`.

| Scenario | Edit |
|---|---|
| `body` | change a constant in one body of `m5` |
| `helper` | add a private function to `m5` |
| `struct` | add a private struct to `m5` |
| `signature` | name the result of one public function in `m5` (`-> (r: u32)`) |
| `shift` | insert a comment line at the top of `m5` |
| `rename` | rename one public function in `m5` and its caller's reference in `m6` |
| `move` | rename module `m5` to `n5`: its file, its `mod` line and the paths in `m6` |

```sh
python3 gen.py pkg 40 50
python3 run.py <path-to-proverb> pkg results.json
```

Measured at `1bbdbd7` with a release build of `proverb`, the Cranelift
backend, on a shared two-vCPU cloud VM. Totals are medians of three runs and
moved by about a fifth between runs; the reuse counts were identical in every
run. The verifier comparison used a local build of the same commit with
`enable_verifier` set to `false` in `backend_cranelift`; that change is not
part of any branch.

**Answer.** See [RFC 0013](../../design/rfcs/0013-dev-compile-time.md),
Motivation. In short:

- A one-body edit reuses every item as designed but still costs two thirds of
  a cold build.
- Adding a private function or struct costs more than a cold build. Renaming
  a function or a module recomputes every typed and lowered body.
- Reverting an edit recomputes the front end again; only module objects are
  reused.
- The cache is never trimmed.
- Turning the Cranelift verifier off cut the codegen stage by about a quarter.
- The `shift` edit hit the whole-frontend memo and cost the same as a no-op
  build.

The test-loop figures in the RFC came from the same package with
`src/main.prvb` replaced by a `src/lib.prvb` holding 20 `#[test]` functions,
run with `proverb test --timings` three times: cold, unchanged, and unchanged
with one extra environment variable (`FOO=1`).
