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
