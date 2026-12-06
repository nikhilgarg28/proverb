# Edit scenarios for development builds

**Question.** On a warm cache, how much of a cold development build does each
common edit recompute, and where does the remaining time go?

**What was tried.** `gen.py` writes a package of 40 modules, each with one
struct and 50 functions; every function calls one function in the previous
module. `run.py` builds it cold, again unchanged, and then once after each
edit to module `m5`, restoring the warm state between edits:

| Scenario | Edit |
|---|---|
| `body` | change a constant in one body |
| `helper` | add a private function |
| `struct` | add a private struct |
| `signature` | name the result of one public function (`-> (r: u32)`) |
| `shift` | insert a comment line at the top of the module |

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
Motivation. In short: a one-body edit reuses every item as designed but still
costs three quarters of a cold build; adding a private function or struct
costs more than a cold build; turning the Cranelift verifier off cut the
codegen stage by about a quarter. The `shift` edit hit the whole-frontend memo
and cost the same as a no-op build.

The test-loop figures in the RFC came from the same package with
`src/main.prvb` replaced by a `src/lib.prvb` holding 20 `#[test]` functions,
run with `proverb test --timings` three times: cold, unchanged, and unchanged
with one extra environment variable (`FOO=1`).
