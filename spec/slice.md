# Borrowed slice signatures

This reference collects the contracts of [std::slice](../std/slice/slice.prvb)
under the existing [slice type](02-types.md), [accessor](04-functions.md)
and [proved operation](06-operations.md) rules. The signatures below omit
the bodies. The executable declarations repeat the contracts so the compiler
checks each implementation and clients can rely on the result.

A slice contains initialized elements. Its snapshot uses the existing list
of element models. The index in a guarantee refers to this view, so index
zero in a subslice denotes its own first element. A container exposing its
initialized prefix can use the same contracts regardless of its allocator.
Its spare storage and capacity lie outside the view.

## Bounds

The predicates are exact in both directions. A half-open range may be
empty at the end, where a single element access would be invalid.

```
pub fn is_empty<T: ?Discard>(s: &[T]) -> (empty: bool)
    gives(@(empty <==> s.len() === 0))

pub fn has_index<T: ?Discard>(s: &[T], i: usize) -> (yes: bool)
    gives(@(yes <==> i < s.len()))

pub fn has_range<T: ?Discard>(s: &[T], lo: usize, hi: usize) -> (yes: bool)
    gives(@(yes <==> (lo <= hi && hi <= s.len())))
```

## Reading

The two accessors yield a shared place in the input. Neither copies nor
discards an element. An index from an external source can instead be
checked at runtime with `get_copy`. Its result states both the bound and
the exact element on success, and the complementary bound on failure.

```
pub fn at<T: ?Discard>(s: &[T], i: usize) -> (e: &T)
    needs(@(i < s.len()))
    gives(@(e === s[i]))

pub fn first<T: ?Discard>(s: &[T]) -> (e: &T)
    needs(@(0 < s.len()))
    gives(@(e === s[0]))

pub fn get_copy<T: Copy>(s: &[T], i: usize) -> (r: Option<T>)
    gives(
        @(
            match r {
                Some(x) => i < s.len() && x === s[i],
                None => s.len() <= i,
            }
        ),
    )
```

## Lengths and the last index

The last index is a witness. Its successor equals the length. Pass it to
`last` or `split_last` to avoid repeating subtraction at the call site.

```
pub fn len<T: ?Discard>(s: &[T]) -> (n: usize) gives(@(n === s.len()))

pub fn is_singleton<T: ?Discard>(s: &[T]) -> (one: bool) gives(@(one <==> s.len() === 1))

pub fn last_index<T: ?Discard>(s: &[T]) -> (i: usize)
    needs(@(0 < s.len()))
    gives(@(i < s.len()), @(i + 1 === s.len()))
```

## Lookup

Two shared reads may name the same element. The copied variants require
`Copy`. The fallback is supplied by the caller. Equality uses the element
type’s `PartialEq` operation.

```
pub fn first_copy<T: Copy>(s: &[T]) -> (r: Option<T>)
    gives(
        @(
            match r {
                Some(x) => 0 < s.len() && x === s[0],
                None => s.len() === 0,
            }
        ),
    )

pub fn get_or<T: Copy>(s: &[T], i: usize, fallback: T) -> (v: T)
    gives(
        @(
            if decide!(i < s.len()) {
                v === s[i]
            } else {
                v === fallback
            }
        ),
    )

pub fn get_two<T: ?Discard>(s: &[T], i: usize, j: usize) -> (a: &T, b: &T)
    needs(@(i < s.len()), @(j < s.len()))
    gives(@(a === s[i]), @(b === s[j]))

pub fn get_two_copy<T: Copy>(s: &[T], i: usize, j: usize) -> (a: T, b: T)
    needs(@(i < s.len()), @(j < s.len()))
    gives(@(a === s[i]), @(b === s[j]))

pub fn last_copy_with_index<T: Copy>(s: &[T]) -> (i: usize, x: T)
    needs(@(0 < s.len()))
    gives(@(i < s.len()), @(i + 1 === s.len()), @(x === s[i]))

pub fn eq_at<T: PartialEq>(s: &[T], i: usize, x: &T) -> (same: bool)
    needs(@(i < s.len()))
    gives(@(same <==> s[i] == x))
```

## Shared partitions

Indices are relative to the given view. Each half-open range requires
ordered bounds within that view. The guarantees describe all elements
in order. Either side of a cut may be empty. A middle view can be empty
as well. Use `has_range(&s, 0, mid)` before splitting at an external cut.

```
pub fn split_first<T: ?Discard>(s: &[T]) -> (e: &T, rest: &[T])
    needs(@(0 < s.len()))
    gives(@(e === s[0]), @(rest === s[1..]))

pub fn split_at<T: ?Discard>(s: &[T], mid: usize) -> (left: &[T], right: &[T])
    needs(@(mid <= s.len()))
    gives(@(left === s[..mid]), @(right === s[mid..]))

pub fn split_around<T: ?Discard>(s: &[T], lo: usize, hi: usize) -> (a: &[T], b: &[T], c: &[T])
    needs(@(lo <= hi && hi <= s.len()))
    gives(@(a === s[..lo]), @(b === s[lo..hi]), @(c === s[hi..]))

pub fn split_element<T: ?Discard>(s: &[T], i: usize) -> (a: &[T], x: &T, b: &[T])
    needs(@(i < s.len()))
    gives(@(a === s[..i]), @(x === s[i]), @(b === s[i + 1..]))

pub fn last<T: ?Discard>(s: &[T], i: usize) -> (e: &T)
    needs(@(i < s.len()), @(i + 1 === s.len()))
    gives(@(e === s[i]))

pub fn split_last<T: ?Discard>(s: &[T], i: usize) -> (e: &T, rest: &[T])
    needs(@(i < s.len()), @(i + 1 === s.len()))
    gives(@(e === s[i]), @(rest === s[..i]))
```

## Rust coverage and implementation order

The comparison uses the Rust 1.100.1 [slice methods](https://doc.rust-lang.org/1.100.1/std/primitive.slice.html)
and [module functions](https://doc.rust-lang.org/1.100.1/std/slice/index.html).
These are behavior comparisons. Proverb exposes free functions. A caller
can establish bounds by branching on a predicate, or pass an existing
proof. No public operation needs an allocator, an OS service or an abort
capability.

| Rust operation | Proverb equivalent in this module |
| --- | --- |
| `len`, `is_empty` | Same values. `is_singleton` also tests length one. |
| `get(i)`, indexing | `has_index` followed by `at` for a borrow. `get_copy` for an optional value. `get_or` supplies a fallback. |
| `first`, `last` | Borrow under a nonempty proof. Obtain the last index with `last_index`. `first_copy` accepts empty inputs. |
| `split_first`, `split_last` | Return the element and remainder. Empty inputs require a guard. |
| `split_at`, `split_at_checked` | `split_at` takes a proved cut. `has_range(&s, 0, mid)` supplies the checked branch. |
| `get(lo..hi)` | Guard with `has_range` and take the middle of `split_around`. |

Run `python3 std/slice/check.py` after building the driver. The Rust
reference enumerates all ten subslices of three distinct values and all
cuts through one past each view's end. The Proverb program checks the
returned elements and lengths, including the two neighbors of each cut.
The proof rejection tests run separately.

### Remaining families

| Priority | Family | Next capability or proof |
| --- | --- | --- |
| P0 | Mutable indexing, endpoints, splits, disjoint access | [Restore the parent](../issues/slice-accessor-proofs.md) from the exact final models of the loans. |
| P0 | `iter`, `iter_mut`, windows, forward and reverse chunks, exact chunks, predicate splits | Use the iterator protocol and prove remaining contents and progress. Require a positive chunk size. Mutable variants also require restoration. |
| P0 | Contains, starts/ends with, strip prefix/suffix | Prove the scanned region with a loop invariant and element comparisons. Returning a single view also requires a descriptor that survives return. |
| P1 | `from_ref`, `from_mut`, array views, fixed-size chunks, flattening, split-off operations | Borrow conversion, shape equality, stable returned descriptors and write-back for mutable views. |
| P1 | Swap, reverse, rotate, shift, fill, copy, clone | Prove updates preserve unrelated elements. Overlapping copies read from the entry snapshot. |
| P1 | Sortedness, binary search, partition point | Prove order and comparator laws, then preserve the search interval. |
| P1 | Unstable sort, selection, deduplication | Permutation and partition proofs plus mutable access. |
| P2 | Stable sort, owned conversion, repeat, concatenation and join | Fallible allocation and initialized-prefix guarantees from the owning container. |
| P2 | ASCII, UTF-8, float and SIMD specializations | Element-specific models, encoding and layout guarantees. |

Raw pointer, uninitialized storage and unchecked operations have no
direct safe counterpart here. This comparison excludes trait
implementations and experimental overloads.
