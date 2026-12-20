# Examples

[iterators](iterators/src/lib.prvb) implements lazy `Take` and `Map` in Proverb.
The example supplies its own `map` and `wrapping_sum` methods. It uses a named
`Scale` mapper on `u32` and the standard iterator stepping and counting methods.
Run `proverb test --manifest-path examples/iterators/Proverb.toml` from the
repository root. Add `--release` for the optimized build.

[code-organization](code-organization/) is a runnable manifest package. Its
library re-exports a type from a private file module, groups unit tests under
an inline `#[cfg(test)]` module and has a separate integration-test crate.

Run its tests from the repository root with
`proverb test --manifest-path examples/code-organization/Proverb.toml`.
To inspect its module tree, use `proverb resolve --names` with the same
manifest option.

From the example directory, `proverb test --lib` runs just the library's
unit tests. Filter or list them with
`proverb test --lib -- tests::new_is_zero --exact` and
`proverb test --lib -- --list`. An ordinary `assert(condition)` aborts
on failure. For a returned failure, import `std::test::{TestResult, expect}`
and return `expect(condition)` from the test. Use `-- --format json` for
machine-readable test events with separate stdout and stderr captures.

The single-file studies below are illustrative. Where a proof is long,
its shape is given in a comment and the term is left as `..`.

| File | What it shows |
|---|---|
| `binary_search.prvb` | Kept facts that are `forall`s, proved by closures |
| `vec.prvb` | A growable array over any allocator; dependent fields; linear, ended by `deinit` |
| `stack.prvb` | An owned linked list; moves in and out of `self` |
| `chain.prvb` | Freeing a pointer chain through an allocator; a kept permission whose type changes |
| `array_vec.prvb` | Inline storage with a union |
| `nested.prvb` | A vector of vectors, with where each permission is at every step: local place, heap cell, and back |
| `arena.prvb` | Handles that cannot dangle: the authoritative-set charter and its laws, a map model, `insert`, `get`, `remove` with value postconditions, and the proofs written out |
| `graph.prvb` | Branded indices: the proof rides in the element type |
| `increment.prvb` | What a caller proves about `v[0] += 1` from the two facts a mutable accessor gives |
