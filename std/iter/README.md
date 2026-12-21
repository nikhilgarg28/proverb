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
the list means an empty environment. The body can determine a different
output type, as in `map(|n| n == 1u32)`. An explicit result annotation
can disambiguate a body such as `|_| -> Option<u32> None`.

The integer in `take(3)` gets its type from the parameter `n: usize`.
A suffix such as `3usize` is useful to choose the type when the context
leaves it open.

## Named callbacks

A later call can supply the parameter type of a locally bound callback.
The capture list takes effect at the binding. This example returns 15.

```proverb
fn main() -> u32 needs(Abort) {
    let count = 0u32;
    let mut add_index = [mut count] |n| {
        count = count.wrapping_add(1u32);
        n.wrapping_add(count)
    };
    let _first = add_index(0u32);
    (1u32..4u32).map(add_index).sum()
}
```

The direct call advances the private counter to 1. The mapper receives
that state and adds 2, 3 and 4 to the next three items. The outer
`count` stays zero. The same pattern works with a
[user-defined source](../../examples/iterators/tests/countdown.prvb).

A local `[&x]` or `[&mut x]` callback holds the place to the end of
its block. It can be called directly or passed to a function taking a
closure-typed parameter. A stored mapper needs an owned environment.
Use a generic parameter to carry an anonymous callback through a
function or store it in a record. See the
[local callback tests](../../examples/iterators/tests/local_closures.prvb)
for explicit signatures, nested calls and receiver captures.

## Borrowing in immediate calls

A closure-typed parameter such as `f: |&Self::Item| -> bool` promises
that the callback stays within the call. Both borrowed and owned captures
work. An ordinary value parameter `f: F` permits storage, even when its
current implementation only calls `f`. Pass an owned environment there.
Here `any` stops at 4. The loan ends when the call returns,
so the caller can read `visited` immediately.
This example returns 5.

```proverb
fn main() -> u32 {
    let mut xs = 0u32..8u32;
    let limit = 3u32;
    let mut visited = 0u32;
    let found = xs.any([&limit, &mut visited] |x| {
        visited = visited.wrapping_add(1u32);
        x > limit
    });
    if found { visited } else { 0u32 }
}
```

The same rule works for [user-defined generic functions](../../examples/iterators/tests/borrowed.prvb)
and [custom iterators](../../examples/iterators/tests/countdown.prvb).
A named closure still holds its captures for the enclosing block.
For example, the default `Iterator.fold` forwards the callback to
`Iter.fold`, which invokes it once per item. A borrowed accumulator or
configuration value stays borrowed throughout both calls.

The compiler checks closure-typed parameters at their definition, including
forwarding, local aliases and overrides. The signature decides whether
loans are permitted. Generating the specialized call still requires the
implementation so the compiler can pass each borrowed place separately.
The [reverse defaults](../../examples/iterators/tests/capabilities.prvb)
exercise this on a custom `Back` implementation.

## References in lazy adapters

`map` stores its mapper, even in `map(...).sum()`. A direct loan such as
`[&offset]` cannot become a field. Use `[offset]` to copy a scalar.
To read through a shared reference on each pull, capture the handle by value
inside its scope.

```proverb
fn main() -> u32 needs(Abort) {
    let offset = 19u32;
    let xs = 1u32..3u32;
    using offset.lend() as r {
        xs.iter().map([r] |x| x.wrapping_add(r.get())).sum()
    }
}
```

The mapper stores `Ref<k, u32>`. The call to `get()` requires `Alive<k>`,
which the compiler infers as the mapper's `Needs`. The enclosing scope
supplies that permission for both pulls, giving 20 + 21 = 41. The adapter
cannot leave the scope. See the [lazy reference tests](../../examples/iterators/tests/lending.prvb).

`Map` combines the source and mapper requirements as `(I::Needs, F::Needs)`.
Handwritten implementations of `Mapper` must define `type Needs` and declare
the shared requirement on `apply`. For a pure mapper use `type Needs = ();`
and `needs(&())`. Handwritten implementations of `Expand` follow the same
rule on `expand`. An explicit closure result type such as `-> Range<u32>`
still lets the compiler infer permissions from the body.

Shared groups compose recursively. A mapper can capture two references
with `[r, s]`, and `.map([r] |x| x.wrapping_add(r.get())).map(|x| x)`
preserves the first mapper's requirement. One live permission can satisfy
several leaves. Each distinct lifetime still needs its own permission.

Both `zip` and `chain` require the permissions of both inputs. `flatten`
combines the outer and inner requirements. `flat_map` also includes the
callback, giving `(I::Needs, F::Needs, J::Needs)` for an expansion from
`I` through `F` to `J`. `copied` and `cloned` require the source permissions
and the live reference scope. These requirements apply when pulling an
item from either supported end. A group of units such as `((), ())` works
without an explicit argument.

An exclusive `&mut` tuple requirement always borrows one whole tuple.
Separate mutable permissions cannot supply it.

## Stored callback signatures

Every user-supplied lazy callback has an associated `Needs` and borrows it
when invoked. A handwritten implementation with no requirements declares
`type Needs = ();` and adds `needs(&())` to its method.

| Operations | Callback trait | Item access |
|---|---|---|
| `filter`, `take_while`, `skip_while` | `Predicate<A>` | Test `&A` |
| `filter_map`, `map_while` | `Choose<A>` | Consume `A`, return an optional output |
| `inspect` | `Visit<A>` | Observe `&A` before returning the item |
| `scan` | `Scanner<A, S>` | Update `&mut S` and consume `A` |
| `successors` | `Select<A>` | Borrow the previous value as `&A` |
| `once_with`, `repeat_with` | `Produce` | Return `Self::Output` |
| `from_fn` | `Generate` | Return `Option<Self::Output>` |

For a named generator, move the former trait argument into an associated
definition, such as `type Output = u32;`. Write `from_fn(counter)` or
`from_fn<Counter>(counter)`. The output type follows from the generator.
See the [source tests](../../examples/iterators/tests/sources.prvb).

Implementations of a public callback trait inherit its visibility. A
module-private type written into the generated method signature can
trigger P0105. This also affects callbacks that return an otherwise
private item type. The [visibility rule](../../spec/16-modules.md)
applies to handwritten implementations too.

## Peeking without copying

`peek_ref()` fills the cache once and lends the cached option. Keep the
alias in a block so its borrow ends before the next mutable operation.

```proverb
let mut it = items.peekable();
{
    let slot = &it.peek_ref();
    match &slot {
        Some(item) => assert(item.n == 42u32),
        None => assert(false),
    }
}
let first = it.next_if(|item| item.n > 0u32);
```

A rejected item stays in the cache. A successful pull moves it out.
`peek()` returns an owned option and requires a copyable item.

## Callback types and permissions

For an anonymous callback passed to a trait bound, let the compiler infer
its type. A generic forwarding function can name its own callback type
and pass explicit arguments such as `run_action<F>(f)`. A function
with a closure-typed parameter can take explicit arguments at the literal
call site, as in `explicit_input<u32>(41u32, [&k] |x| x.wrapping_add(k))`.
The written types constrain the call even when the closure borrows.

A callback can use the permissions declared by its trait method. With a
single associated permission such as `needs(&Self::Power)`, the accepting
bound can fix the type. Otherwise the compiler infers a requirement from
the callback body, including assertions and calls with known requirements.
A pure callback needs `()`. The caller must supply the permission when
the callback runs. See the [permission and storage tests](../../examples/iterators/tests/borrowed.prvb).

An ordinary `fn(u32) -> u32` pointer can hold a captureless closure.
The function has no environment or permission contract. See the
[function pointer tests](../../examples/iterators/tests/callbacks.prvb).

## Cursor capabilities

A custom source can override `size_hint` without implementing `ExactSize`.
The lower bound must never exceed the remaining length, and any upper
bound must cover it. `ExactSize::len` reports a representable remaining
length. A chain of two exact sources can overflow, so its hint uses a
saturating lower bound and drops the upper bound on overflow.

`Back` extends `Iterator`. The two ends share progress, item type and
permission requirements. Write `impl Back for Cursor` and give `next_back`
the same `needs` clause as `next`, including `needs(&())` for a pure cursor.
Use `I: Iterator<Item = A> + Back` to constrain the item type in generic code.

A reverse zip needs both lengths to line up the two tails. A reverse take
skips the suffix outside the budget. `FusedIterator` promises that a cursor
stays exhausted. `map_while` and `scan` can resume after a callback returns
`None`. Use `fuse()` to stop permanently at the first `None`.

`Restart` duplicates the current cursor for `cycle()`. Adapters with a
callback may require a copyable callback. The [custom cursor tests](../../examples/iterators/tests/capabilities.prvb)
exercise alternating pulls, restarts, caching and size bounds.

## Generic code

An iterator parameter can be used directly, including when only the
caller's mapper knows the concrete input and output types.

```proverb
use std::iter::Mapper;

fn first_mapped<I: Iterator, F: Mapper<I::Item>>(it: I, f: F) -> Option<F::Output>
    needs(&I::Needs, &F::Needs)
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
| Sources | Integer ranges have `iter()`. Use `empty`, `once`, `once_with`, `repeat`, `repeat_n`, `repeat_with`, `from_fn`, `successors`, `chain` and `zip` from std::iter. Generators can use named implementations of Produce or Generate. Arrays, slices and Vec lack equivalent entry points. |
| Method lookup | All 61 names are on Iterator. Existing Iter methods remain available. Reverse traversal requires Back and rposition also requires ExactSize. Cycle uses Restart. Owning conversion is still Consume, also exported as std::IntoIterator, with explicit identity implementations. |
| Callbacks | A direct argument can target a single-method trait. Owned records and tuples can move into stored adapters. A closure with known Copy captures can be copied, so a mapped cursor can restart if the source supports Restart. Local free functions can take several closure-typed parameters and mixed shared and exclusive captures for direct calls. Closure-typed consumers such as `any` can call a borrowed closure directly. A borrowed closure cannot be stored in an adapter. See [callback tests](../../examples/iterators/tests/callbacks.prvb). |
| Adapters | Folds infer a separate accumulator. Filter_map, map_while, find_map and scan infer an optional output, and scan has independent state. Try operations use Fallible for Option and Result and leave the cursor after the stopping item. Comparators and key selectors borrow their inputs, so they can compare non-Copy items. Comparators can return Ordering or bool. Keys need PartialOrd. |
| Permissions | Pulls carry the source's Needs. Chain and zip compose both sources. Flatten and flat_map include inner permissions. Copied and cloned use a live shared loan. Write a `using` block around the chain or loop for shared or exclusive lending. Loop heads require iterators. Call `into_iter()` explicitly to convert a collection. |
| Reductions | Both Iterator and Iter can sum or multiply into a different result type implementing SumItem or ProductItem. Use an expected result type or an explicit generic argument. These operations and count need Abort for overflow. The checked variants return None at the first overflowing prefix. On Iter the checked versions use the item type. Position checks index overflow. Enumerate wraps its usize index. |
| Cursor behavior | Range hints use unsigned distance and saturate the lower bound on overflow. Adapters propagate bounds according to their state. Unknown lengths default to (0, None). Back, ExactSize, Restart and FusedIterator are separate capabilities. Peekable owns the cached item and can lend it through `peek_ref()`. By_ref permits advancing the original cursor through a mutable alias, with restrictions on consuming the alias. |
| Collection | Collect, partition and unzip build user-defined Gather targets. The tests use a total accumulator. A general collection library and FromIterator conversions remain open. |

Most adapter contracts currently assert only the basic iterator laws.
Tests cover concrete sequences. They do not establish general sequence
equivalence or Rust's specialization and performance guarantees.


## Checking generated code

Compare release LLVM IR for these two functions with dynamic inputs.
The wrapping operations make the overflow policy identical.

```proverb
pub extern fn pipeline(n: u32, threshold: u32) -> u32 {
    using threshold.lend() as r {
        (0u32..n).filter([r] |x| x < r.get()).map(|x| x.wrapping_add(1u32)).fold(0u32, |a,x| a.wrapping_add(x))
    }
}
pub extern fn manual(n: u32, threshold: u32) -> u32 {
    let mut i = 0u32;
    let mut total = 0u32;
    while i < n {
        if i < threshold {total = total.wrapping_add(i.wrapping_add(1u32));}
        i = i.wrapping_add(1u32);
    }
    total
}
```

Run `proverb build cost.prvb --profile release --emit=llvm-ir -o cost.ll`
with the snippet in `cost.prvb`. Inspect both function bodies for allocation,
calls and vector operations. In the x86-64 audit the adapter and closure
calls inlined and the shared handle required no heap allocation. The
filter search remained a scalar loop inside the fold. LLVM vectorized
the handwritten loop. Inlining alone does not guarantee equal throughput.
