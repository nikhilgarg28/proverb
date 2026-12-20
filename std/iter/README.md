# Iterator combinators

Read [the specification](api.prvb) for signatures, permissions and iterator
contracts, and [the implementation](body.prvb) for pull order and state
updates. The manifest pairs them in [std](../lib.prvb). Trait defaults and
logic definitions live with their declarations. Run `cargo xtask std` from
`compiler/` to regenerate [the loose package version](iter.prvb). The
older loader needs a single file.

```proverb
fn main() -> u32 needs(Abort) {
    let lower = 3u32;
    let x = 1u32..10u32;
    x.iter().filter([lower] |x| x > lower).map(|x| x.wrapping_add(x)).take(3).sum()
}
```

The result is 30. The range retains its original bounds. The filter borrows
each item, the mapper doubles 4, 5 and 6, and the take budget stops further
pulls. `[lower]` copies the outer scalar into the predicate. A callback
with a mutable receiver can keep private state using `[mut n]`. Omitting
the list means an empty environment. For a different output type, write
the result explicitly, as in `map(|n| -> bool n == 1u32)`.

The integer in `take(3)` gets its type from the parameter `n: usize`.
A suffix such as `3usize` is useful to choose the type when the context
leaves it open.

## Generic code

An iterator parameter can be used directly, including when only the
caller's mapper knows the concrete input and output types.

```proverb
use std::iter::Mapper;

fn first_mapped<I: Iterator, F: Mapper<I::Item>>(it: I, f: F) -> Option<F::Output>
    needs(&I::Needs)
{
    let mut mapped = it.map(f);
    mapped.next()
}
```

The default method takes `F: Mapper<Self::Item>`. At a call the compiler
substitutes the receiver in the bound and resolves any known projection.
If the type stays abstract, the caller must supply matching evidence.
The adapter implementation keeps its separate A and B parameters so its
implementation bounds still satisfy the structural termination rule.

A method can require a capability of the item without imposing it on
every iterator. For example, an iterator over unordered values can still
use `next` and `map`.

```proverb
use std::cmp::Ord;

fn greatest<I: Iterator>(it: I) -> Option<I::Item>
where I::Item: Ord
    needs(&I::Needs)
{
    it.max()
}
```

The compiler gives the projected item a type parameter internally and
binds it to the source's associated type. Core checks the same evidence
as for `I: Iterator<Item = A>, A: Ord`. The same mechanism works for
other traits and for multiple requirements on one associated type.
Implementations can override constrained defaults with owned results.
For example, [Countdown](../../examples/iterators/tests/countdown.prvb)
implements `max` by inspecting its remaining count. A generic caller
still needs `I::Item: Ord`. Constrained accessors that return places,
including `by_ref`, still use static calls and cannot be overridden.

## Compatibility with Rust

The method inventory in [stdgen](../../compiler/xtask/src/stdgen.rs)
checks declarations directly on Iterator and Proverb calls for all 61 stable methods on
[Rust 1.100.1 Iterator](https://doc.rust-lang.org/1.100.1/std/iter/trait.Iterator.html).
This measures coverage of names. The [tests](../../examples/iterators/tests/)
exercise particular results and state transitions. Run them from the root
with `proverb test --manifest-path examples/iterators/Proverb.toml`.

| Area | Supported behavior and boundaries |
|---|---|
| Sources | Integer ranges have `iter()`. Use `empty`, `once`, `once_with`, `repeat`, `repeat_n`, `repeat_with`, `from_fn`, `successors` and `zip` from std::iter. Generators can use named implementations of Produce or Generate. Arrays, slices and Vec lack equivalent entry points. |
| Method lookup | All 61 names are on Iterator. Existing Iter methods remain available. Reverse traversal requires Back and rposition also requires ExactSize. Cycle uses Restart. Owning conversion is still Consume, also exported as std::IntoIterator, with explicit identity implementations. |
| Callbacks | Manifest builds convert direct final arguments with one applicable single-method trait bound. Only owned scalar captures lower today. Named implementations can carry richer state. Borrowed captures, escaping closures, and general output inference are pending. Generated signatures must meet visibility checks. |
| Adapters | Map and flat_map can change item type. Filter predicates borrow items. Filter_map, find_map, map_while, scan and folds currently reuse the item type. Try operations short-circuit on Option. Comparators return a boolean and key selectors currently return the item type. Some operations require Copy. |
| Permissions | Pulls carry the source's Needs. Chain and zip require an unrestricted right cursor. Flatten and flat_map require unrestricted inner cursors. Copied and cloned use a live shared loan. Write a `using` block around the chain or loop for shared or exclusive lending. Loop heads require iterators. Call `into_iter()` explicitly to convert a collection. |
| Reductions | The Iterator defaults accept a result S implementing SumItem or ProductItem for the source item type. An expected result type can select S. The inherent methods on Iter still accumulate in the item type. These and count need Abort for overflow. The checked variants return None at the first overflowing prefix. Position checks index overflow. Enumerate wraps its usize index. |
| Cursor behavior | Size hints conservatively return (0, None). Back supports reverse range pulls. ExactSize and rposition apply to usize ranges. Capabilities do not propagate through every adapter. Peekable caches a copy. By_ref permits advancing the original cursor through a mutable alias, with restrictions on consuming the alias. |
| Collection | Collect, partition and unzip build user-defined Gather targets. The tests use a total accumulator. A general collection library and FromIterator conversions remain open. |

Most adapter contracts currently assert only the basic iterator laws.
Tests cover concrete sequences. They do not establish general sequence
equivalence or Rust's specialization and performance guarantees.
