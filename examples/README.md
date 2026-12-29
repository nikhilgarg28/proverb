# Examples

## Working programs

Start with the [map spec](hashmap/src/spec.prvb) to see how a caller uses
a contract. Read the [implementation](hashmap/src/impl.prvb) for its
proofs, then the [client](hashmap/tests/updates.prvb) to see which facts a
different package can rely on. Run it from the repository root with
`proverb test --manifest-path examples/hashmap/Proverb.toml`.

| For an example of | Program | What the proof leaves to tests |
|---|---|---|
| A generic API with opaque facts and public theorems | [Hash map](hashmap/) | Absence of the removed key after deletion |
| Byte copies and overlapping matches | [LZ4](lz4/) | Acceptance of general compressed blocks |
| A custom grammar and a proof about a selected field | [JSON](json/) | Which other valid inputs must be accepted beyond singleton counters |
| Composing range and prefix proofs | [B+ tree](bplus/) | Preservation of tree order after edits |
| First fit and preserving unrelated state | [Allocators](allocators/) | Behavior across long sequences of mixed-size requests |

Each directory has a `DIARY.md` with counterexamples. The
[program guide](PROGRAMS.md) links to the proofs, measurements and
remaining program ideas. See the [papercut inventory](PAPERCUTS.md)
for open compiler and library issues and [the plan](PLAN.md) for the
paired RFC and build PRs, workarounds and compile-time checks.

In these examples, a `#[cfg(false)]` function with `todo` is a design
sketch. Use the checked function in `impl.prvb` as the working example.
Run `python3 examples/check_scenarios.py` from the repository root to
compare the copies. Add `--mutations` to [repeat the proof and client
experiments](PROGRAMS.md#checking-the-scenarios).

## Coming from Rust

- A parameter such as `pos: &mut usize` already names the place. Write
  `pos += 1`. Dereferencing it again produces P0206. See
  [the LZ4 length reader](lz4/src/lib.prvb#L20).
- To ignore an ordinary discardable result, write `let _ = digits(&input, &mut pos);`.
  The call still advances the cursor. A bare value statement gets P0289.
  See [the JSON number parser](json/src/tokens.prvb#L148).
- A defined `extern fn` cannot declare a `Heap` requirement. The
  [map benchmark](hashmap/src/main.prvb#L8) uses inline arrays and grows
  into a larger array explicitly. The capacity proof is checked at the call.

## Iterators and modules

[Iterator integration tests](iterators/tests/std_chain.prvb) use the bundled
standard library directly. This example returns 42.

```proverb
fn main() -> u32 needs(Abort) {
    let x = 1u32..7u32;
    x.iter().map(|x| x.wrapping_add(x)).sum()
}
```

Integer ranges copy their remaining bounds into an independent iterator.
The mapper runs when a consumer requests an item. The reduction checks
every prefix and needs Abort. Use `checked_sum()` for an `Option` result.
See [combinators](iterators/tests/combinators.prvb) for short-circuiting and
[iterator sources](iterators/tests/sources.prvb) for explicit captures,
type-changing maps, collection, and loans. The
[std guide](../std/iter/README.md) lists the current limits.

The [teaching library](iterators/src/lib.prvb) separately implements lazy
`Take` and `Map` with a named `Scale` mapper and a wrapping reduction.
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

## Single-file design studies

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
