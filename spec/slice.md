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

The [indexing contracts](index.md) preserve every other valid cell.
Runtime element brackets select the std traits. Logical indexing uses
natural positions. The slice accessors below express their bounds as inequalities
and their observations as indexed element models. The explicit `Model`
bound names the model every runtime type already has. In particular,
`at_mut_preserving` watches a position without lending it.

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
    gives(@(e === s[0]), @(rest === s[1..]), @(rest.len() + 1 === s.len()))

pub fn split_at<T: ?Discard>(s: &[T], mid: usize) -> (left: &[T], right: &[T])
    needs(@(mid <= s.len()))
    gives(
        @(left === s[..mid]),
        @(right === s[mid..]),
        @(left.len() === mid),
        @(right.len() + mid === s.len()),
    )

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
    gives(@(e === s[i]), @(rest === s[..i]), @(rest.len() + 1 === s.len()))
```

## Exclusive loans and writes

A caller may read the entry facts immediately. Release all derived loans
before using the parent's final facts. Each update describes the entire
slice, including elements the caller did not touch.

The element loan from `at_mut` carries the value at entry. When the loan
ends, the parent has its original length, the selected cell contains the
last value left in the loan, and every other cell has its entry value.
Use `at_mut_preserving<T, j>` to obtain the fact for a specific second
index directly. The logical argument `j` is erased. It must be in bounds
and distinct from the borrowed index. The caller receives only one loan.

In these contracts, `s.update(i, x)` replaces one element of the entry
model. `s.splice(lo, hi, part)` writes the final elements of a borrowed
range back at their original offsets. Both require proved bounds and
preserve the parent's length. A split restores the prefix and suffix in
order, even if one of them is empty. These operations describe snapshots
in proofs and do not copy or allocate storage at runtime.

The underlying overwrite stops at the end of either the input or the
destination range. A short input leaves the remaining positions unchanged.
`try_set` consumes its argument even on failure and leaves the slice
unchanged in that case. `replace` moves the old element out of an
exclusive loan and restores it with the supplied value before release.
The old element is returned to the caller, including for a linear type.
For distinct indices, `swap` moves both elements through the disjoint
loans returned by `get_two_mut`. The loans expose the entry snapshots and
describe both replacements on release. Equal indices leave the slice
unchanged, as proved by applying `restore_at` twice. Neither case requires
`Copy` or `Discard`.
`set` and `replace` preserve length, establish the new value at the
written index and preserve every other element. Both indices of
`swap` refer to the entry slice and may be equal.

```
pub fn at_mut<T: ?Discard + Model>(s: &mut [T], i: usize) -> (e: &mut T)
    needs(hi: @(i < s.len()))
    gives(
        @(e === s[i]),
        @(final!(s) === s.update(i, final!(e))),
        @(final!(s).len() === s.len()),
        @(final!(s)[i] === final!(e)),
        @(forall |j: Nat| j < s.len() ==> !(j === i) ==> final!(s)[j] === s[j]),
    )

pub fn at_mut_preserving<T: ?Discard + Model, j: Nat>(s: &mut [T], i: usize) -> (e: &mut T)
    needs(hi: @(i < s.len()), hj: @(j < s.len()), diff: @(!(j === i)))
    gives(
        @(e === s[i]),
        @(final!(s) === s.update(i, final!(e))),
        @(final!(s).len() === s.len()),
        @(final!(s)[i] === final!(e)),
        @(final!(s)[j] === s[j]),
        @(forall |k: Nat| k < s.len() ==> !(k === i) ==> final!(s)[k] === s[k]),
    )

pub fn first_mut<T: ?Discard>(s: &mut [T]) -> (e: &mut T)
    needs(@(0 < s.len()))
    gives(@(e === s[0]), @(final!(s) === s.update(0, final!(e))))

pub fn last_mut<T: ?Discard>(s: &mut [T], i: usize) -> (e: &mut T)
    needs(@(i < s.len()), @(i + 1 === s.len()))
    gives(@(e === s[i]), @(final!(s) === s.update(i, final!(e))))

pub fn split_at_mut<T: ?Discard>(s: &mut [T], mid: usize) -> (a: &mut [T], b: &mut [T])
    needs(@(mid <= s.len()))
    gives(
        @(a === s[..mid]),
        @(b === s[mid..]),
        @(final!(s) === s.splice(0, mid, final!(a)).splice(mid, s.len(), final!(b))),
        @(a.len() === mid),
        @(b.len() + mid === s.len()),
    )

pub fn split_first_mut<T: ?Discard>(s: &mut [T]) -> (a: &mut T, b: &mut [T])
    needs(@(0 < s.len()))
    gives(
        @(a === s[0]),
        @(b === s[1..]),
        @(final!(s) === s.update(0, final!(a)).splice(1, s.len(), final!(b))),
        @(b.len() + 1 === s.len()),
    )

pub fn split_last_mut<T: ?Discard>(s: &mut [T], i: usize) -> (a: &mut T, b: &mut [T])
    needs(@(i < s.len()), @(i + 1 === s.len()))
    gives(
        @(a === s[i]),
        @(b === s[..i]),
        @(final!(s) === s.update(i, final!(a)).splice(0, i, final!(b))),
        @(b.len() + 1 === s.len()),
    )

pub fn split_element_mut<T: ?Discard>(s: &mut [T], i: usize) -> (
    a: &mut [T],
    x: &mut T,
    b: &mut [T],
)
    needs(@(i < s.len()))
    gives(
        @(a === s[..i]),
        @(x === s[i]),
        @(b === s[i + 1..]),
        @(
            final!(s)
                === s.splice(0, i, final!(a)).update(i, final!(x)).splice(i + 1, s.len(), final!(b))
        ),
        @(a.len() === i),
        @(b.len() + (i + 1) === s.len()),
    )

pub fn split_around_mut<T: ?Discard>(s: &mut [T], lo: usize, hi: usize) -> (
    a: &mut [T],
    b: &mut [T],
    c: &mut [T],
)
    needs(@(lo <= hi && hi <= s.len()))
    gives(
        @(a === s[..lo]),
        @(b === s[lo..hi]),
        @(c === s[hi..]),
        @(
            final!(s)
                === s.splice(0, lo, final!(a)).splice(lo, hi, final!(b))
                    .splice(hi, s.len(), final!(c))
        ),
        @(a.len() === lo),
        @(b.len() + lo === hi),
        @(c.len() + hi === s.len()),
    )

pub fn get_two_mut<T: ?Discard>(s: &mut [T], i: usize, j: usize) -> (a: &mut T, b: &mut T)
    needs(hi: @(i < s.len()), hj: @(j < s.len()), @(!(i === j)))
    gives(
        @(a === s[i]),
        @(b === s[j]),
        @(final!(s).len() === s.len()),
        @(final!(s) === s.update(i, final!(a)).update(j, final!(b))),
        @(snap!(a) === read_at(snapshots<T>(snap!(s)), i, hi)),
        @(snap!(b) === read_at(snapshots<T>(snap!(s)), j, hj)),
        @(
            snapshots<T>(snap!(final!(s)))
                === modify(
                    modify(snapshots<T>(snap!(s)), i, |_x: Snap<T>| snap!(final!(a))),
                    j,
                    |_x: Snap<T>| snap!(final!(b)),
                )
        ),
    )

pub fn get_three_mut<T: ?Discard>(s: &mut [T], i: usize, j: usize, k: usize) -> (
    a: &mut T,
    b: &mut T,
    c: &mut T,
)
    needs(
        @(i < s.len()),
        @(j < s.len()),
        @(k < s.len()),
        @(!(i === j)),
        @(!(i === k)),
        @(!(j === k)),
    )
    gives(
        @(a === s[i]),
        @(b === s[j]),
        @(c === s[k]),
        @(final!(s) === s.update(i, final!(a)).update(j, final!(b)).update(k, final!(c))),
    )

pub fn get_two_ranges_mut<T: ?Discard>(
    s: &mut [T],
    lo: usize,
    hi: usize,
    start: usize,
    end: usize,
) -> (a: &mut [T], b: &mut [T])
    needs(
        @(lo <= hi && hi <= s.len()),
        @(start <= end && end <= s.len()),
        @(hi <= start || end <= lo),
    )
    gives(
        @(a === s[lo..hi]),
        @(b === s[start..end]),
        @(final!(s) === s.splice(lo, hi, final!(a)).splice(start, end, final!(b))),
        @(a.len() + lo === hi),
        @(b.len() + start === end),
    )

pub fn get_element_range_mut<T: ?Discard>(s: &mut [T], i: usize, lo: usize, hi: usize) -> (
    x: &mut T,
    a: &mut [T],
)
    needs(@(i < s.len()), @(lo <= hi && hi <= s.len()), @(i < lo || hi <= i))
    gives(
        @(x === s[i]),
        @(a === s[lo..hi]),
        @(final!(s) === s.update(i, final!(x)).splice(lo, hi, final!(a))),
        @(a.len() + lo === hi),
    )

pub fn set<T>(s: &mut [T], i: usize, x: T)
    needs(@(i < s.len()))
    gives(
        @(final!(s) === s.update(i, x)),
        @(final!(s).len() === s.len()),
        @(final!(s)[i] === x),
        @(forall |j: Nat| j < s.len() ==> !(j === i) ==> final!(s)[j] === s[j]),
    )

pub fn try_set<T>(s: &mut [T], i: usize, x: T) -> (ok: bool)
    gives(
        @(ok <==> i < s.len()),
        @(
            if decide!(i < s.len()) {
                final!(s) === s.update(i, x)
            } else {
                final!(s) === s
            }
        ),
    )

pub fn replace<T: ?Discard>(s: &mut [T], i: usize, x: T) -> (old: T)
    needs(@(i < s.len()))
    gives(
        @(old === s[i]),
        @(final!(s) === s.update(i, x)),
        @(final!(s).len() === s.len()),
        @(final!(s)[i] === x),
        @(forall |j: Nat| j < s.len() ==> !(j === i) ==> final!(s)[j] === s[j]),
    )

pub fn swap<T: ?Discard + Model>(s: &mut [T], i: usize, j: usize)
    needs(hi: @(i < s.len()), hj: @(j < s.len()))
    gives(
        @(final!(s) === s.update(i, s[j]).update(j, s[i])),
        @(final!(s).len() === s.len()),
        @(final!(s)[j] === s[i]),
        @(!(i === j) ==> final!(s)[i] === s[j]),
        @(forall |k: Nat| k < s.len() ==> !(k === i) ==> !(k === j) ==> final!(s)[k] === s[k]),
        @(
            snapshots<T>(snap!(final!(s)))
                === modify(
                    modify(
                        snapshots<T>(snap!(s)),
                        i,
                        |_x: Snap<T>| read_at(snapshots<T>(snap!(s)), j, hj),
                    ),
                    j,
                    |_y: Snap<T>| read_at(snapshots<T>(snap!(s)), i, hi),
                )
        ),
    )
```

## Returned views and chunk steps

Ranges are half-open. A window has positive width and fits completely.
Mutable views are exclusive for the loan lifetime. The splice in each
guarantee preserves everything outside the borrowed range.

For forward traversal, stop on an empty input. Otherwise `chunk` yields
the next group and the remaining slice, including a short final group
when necessary. For reverse traversal, split at `back_cut` and consume
the right part. For exact groups check that the remaining length is at
least the width before stepping. These functions do not store a cursor.

```
pub fn range<T: ?Discard>(s: &[T], lo: usize, hi: usize) -> (v: &[T])
    needs(@(lo <= hi && hi <= s.len()))
    gives(@(v === s[lo..hi]))

pub fn range_mut<T: ?Discard>(s: &mut [T], lo: usize, hi: usize) -> (v: &mut [T])
    needs(@(lo <= hi && hi <= s.len()))
    gives(@(v === s[lo..hi]), @(final!(s) === s.splice(lo, hi, final!(v))))

pub fn take<T: ?Discard>(s: &[T], n: usize) -> (v: &[T])
    needs(@(n <= s.len()))
    gives(@(v === s[..n]))

pub fn take_mut<T: ?Discard>(s: &mut [T], n: usize) -> (v: &mut [T])
    needs(@(n <= s.len()))
    gives(@(v === s[..n]), @(final!(s) === s.splice(0, n, final!(v))))

pub fn drop_prefix<T: ?Discard>(s: &[T], n: usize) -> (v: &[T])
    needs(@(n <= s.len()))
    gives(@(v === s[n..]))

pub fn drop_prefix_mut<T: ?Discard>(s: &mut [T], n: usize) -> (v: &mut [T])
    needs(@(n <= s.len()))
    gives(@(v === s[n..]), @(final!(s) === s.splice(n, s.len(), final!(v))))

pub fn window<T: ?Discard>(s: &[T], start: usize, width: usize) -> (v: &[T])
    needs(@(0 < width && start + width <= s.len()))
    gives(@(v === s[start..start + width]))

pub fn window_mut<T: ?Discard>(s: &mut [T], start: usize, width: usize) -> (v: &mut [T])
    needs(@(0 < width && start + width <= s.len()))
    gives(
        @(v === s[start..start + width]),
        @(final!(s) === s.splice(start, start + width, final!(v))),
    )

pub fn chunk<T: ?Discard>(s: &[T], width: usize) -> (head: &[T], rest: &[T])
    needs(@(0 < width))
    gives(
        @(
            if decide!(width <= s.len()) {
                head === s[..width] && rest === s[width..]
            } else {
                head === s[..s.len()] && rest === s[s.len()..]
            }
        ),
    )

pub fn chunk_mut<T: ?Discard>(s: &mut [T], width: usize) -> (head: &mut [T], rest: &mut [T])
    needs(@(0 < width))
    gives(
        @(
            if decide!(width <= s.len()) {
                head === s[..width] && rest === s[width..]
            } else {
                head === s[..s.len()] && rest === s[s.len()..]
            }
        ),
        @(
            if decide!(width <= s.len()) {
                final!(s) === s.splice(0, width, final!(head)).splice(width, s.len(), final!(rest))
            } else {
                final!(s)
                    === s.splice(0, s.len(), final!(head)).splice(s.len(), s.len(), final!(rest))
            }
        ),
    )

pub fn back_cut<T: ?Discard>(s: &[T], width: usize) -> (cut: usize)
    needs(@(0 < width))
    gives(
        @(cut <= s.len()),
        @(
            if decide!(width <= s.len()) {
                cut + width === s.len()
            } else {
                cut === 0
            }
        ),
    )
```

## Search and patterns

`position` returns the first matching index or the length on a miss.
`contains` returns the same witness beside its Boolean. A true branch
proves the index is safe to read. Both results exclude every earlier
match. The proofs use the element type's own partial equality.

`match_len_at` counts consecutive matching elements from a proved start.
It stops at the first mismatch or the end of either input. The result of
`starts_with` includes that count at offset zero. The explicit zero in
its indexed facts keeps the same form as the offset scan. `ends_with`
also returns the starting offset. A pattern longer than the input is
compared from zero and cannot match in full. Empty patterns match.

Pass the offsets and counts from those calls to the corresponding
strip and trim functions. A strip requires a complete match. Removing
both ends also requires that the matched regions do not overlap.
A trim accepts a partial match and leaves the entire slice intact in
that case. This example checks both matches and their separation.

    let (left, n) = starts_with(&s, &prefix);
    let (right, start, m) = ends_with(&s, &suffix);
    if left {
        if right {
            if n <= start {
                let middle = &strip_circumfix(&s, &prefix, &suffix, n, start, m);
                return middle.len();
            }
        }
    }

```
pub fn position<T: PartialEq>(s: &[T], key: &T) -> (i: usize)
    gives(
        @(i <= s.len()),
        @(i < s.len() ==> s[i] == key),
        @(forall |j: Nat| j < i ==> j < s.len() ==> !(s[j] == key)),
    )

pub fn contains<T: PartialEq>(s: &[T], key: &T) -> (found: bool, i: usize)
    gives(
        @(found <==> i < s.len()),
        @(i <= s.len()),
        @(i < s.len() ==> s[i] == key),
        @(forall |j: Nat| j < i ==> j < s.len() ==> !(s[j] == key)),
    )

pub fn match_len_at<T: PartialEq>(s: &[T], p: &[T], start: usize) -> (i: usize)
    needs(@(start <= s.len()))
    gives(
        @(i <= p.len()),
        @(start + i <= s.len()),
        @(forall |j: Nat| j < i ==> start + j < s.len() ==> j < p.len() ==> s[start + j] == p[j]),
        @(i < p.len() ==> start + i < s.len() ==> !(s[start + i] == p[i])),
    )

pub fn starts_with<T: PartialEq>(s: &[T], p: &[T]) -> (ok: bool, i: usize)
    gives(
        @(ok <==> i === p.len()),
        @(i <= p.len()),
        @(i <= s.len()),
        @(forall |j: Nat| j < i ==> 0 + j < s.len() ==> j < p.len() ==> s[0 + j] == p[j]),
        @(i < p.len() ==> 0 + i < s.len() ==> !(s[0 + i] == p[i])),
    )

pub fn ends_with<T: PartialEq>(s: &[T], p: &[T]) -> (ok: bool, start: usize, i: usize)
    gives(
        @(ok <==> i === p.len()),
        @(start <= s.len()),
        @(
            if decide!(p.len() <= s.len()) {
                start + p.len() === s.len()
            } else {
                start === 0
            }
        ),
        @(i <= p.len()),
        @(start + i <= s.len()),
        @(forall |j: Nat| j < i ==> start + j < s.len() ==> j < p.len() ==> s[start + j] == p[j]),
        @(i < p.len() ==> start + i < s.len() ==> !(s[start + i] == p[i])),
    )

pub fn strip_prefix<T: PartialEq>(s: &[T], p: &[T], i: usize) -> (rest: &[T])
    needs(
        @(i === p.len()),
        @(i <= s.len()),
        @(forall |j: Nat| j < i ==> 0 + j < s.len() ==> j < p.len() ==> s[0 + j] == p[j]),
    )
    gives(@(rest === s[p.len()..]))

pub fn strip_suffix<T: PartialEq>(s: &[T], p: &[T], start: usize, i: usize) -> (rest: &[T])
    needs(
        @(i === p.len()),
        @(start + p.len() === s.len()),
        @(forall |j: Nat| j < i ==> start + j < s.len() ==> j < p.len() ==> s[start + j] == p[j]),
    )
    gives(@(rest === s[..start]))

pub fn trim_prefix<T: PartialEq>(s: &[T], p: &[T], i: usize) -> (rest: &[T])
    needs(
        @(i <= p.len()),
        @(i <= s.len()),
        @(forall |j: Nat| j < i ==> 0 + j < s.len() ==> j < p.len() ==> s[0 + j] == p[j]),
        @(i < p.len() ==> 0 + i < s.len() ==> !(s[0 + i] == p[i])),
    )
    gives(
        @(
            if decide!(i === p.len()) {
                rest === s[p.len()..]
            } else {
                rest === s[..]
            }
        ),
    )

pub fn trim_suffix<T: PartialEq>(s: &[T], p: &[T], start: usize, i: usize) -> (rest: &[T])
    needs(
        @(start <= s.len()),
        @(
            if decide!(p.len() <= s.len()) {
                start + p.len() === s.len()
            } else {
                start === 0
            }
        ),
        @(i <= p.len()),
        @(start + i <= s.len()),
        @(forall |j: Nat| j < i ==> start + j < s.len() ==> j < p.len() ==> s[start + j] == p[j]),
        @(i < p.len() ==> start + i < s.len() ==> !(s[start + i] == p[i])),
    )
    gives(
        @(
            if decide!(i === p.len()) {
                rest === s[..start]
            } else {
                rest === s[..]
            }
        ),
    )

pub fn strip_circumfix<T: PartialEq>(
    s: &[T],
    p: &[T],
    q: &[T],
    front: usize,
    start: usize,
    back: usize,
) -> (rest: &[T])
    needs(
        @(front === p.len()),
        @(front <= start),
        @(back === q.len()),
        @(start + q.len() === s.len()),
        @(forall |j: Nat| j < front ==> 0 + j < s.len() ==> j < p.len() ==> s[0 + j] == p[j]),
        @(
            forall |j: Nat|
                j < back ==> start + j < s.len() ==> j < q.len() ==> s[start + j] == q[j]
        ),
    )
    gives(@(rest === s[front..start]))
```

### Bulk writes

All four operations preserve length and accept empty slices. The copy,
clone and constant fill proofs cover every element before the cursor.
A write extends that prefix by one and leaves earlier positions unchanged. `fill` copies
one value into each cell. `copy_from_slice` requires equal lengths and
copies each source element to the same index in the destination.

`fill_clone` takes a discardable value with a `Clone` implementation.
It calls `clone` once per destination element, including the last, and
discards the original. An empty destination makes no calls. Each cell
receives the same model as the original. Rust's `fill` may reuse the
original value in the last cell. The parity comparison covers the resulting
element values.

`clone_from_slice` calls `Clone::clone` on each source element in order.
The destination receives the same logical models. Snapshots can differ.
`fill_with` calls `Produce::produce` once per destination element in order,
borrowing the producer and its required permission. An empty slice causes
no calls. `Produce` specifies no relation on returned models, so the
postcondition guarantees length only. The replaced values in both
operations must be discardable.

```
pub fn fill<T: Copy + Model>(s: &mut [T], value: T)
    gives(
        @(final!(s).len() === s.len()),
        @(forall |j: Nat| j < final!(s).len() ==> final!(s)[j] === value),
    )

pub fn fill_clone<T: Clone>(s: &mut [T], value: T)
    gives(
        @(final!(s).len() === s.len()),
        @(forall |j: Nat| j < final!(s).len() ==> final!(s)[j] === value),
    )

pub fn copy_from_slice<T: Copy + Model>(s: &mut [T], src: &[T])
    needs(@(s.len() === src.len()))
    gives(
        @(final!(s).len() === s.len()),
        @(forall |j: Nat| j < src.len() ==> final!(s)[j] === src[j]),
    )

pub fn clone_from_slice<T: Clone>(s: &mut [T], src: &[T])
    needs(@(s.len() === src.len()))
    gives(
        @(final!(s).len() === s.len()),
        @(forall |j: Nat| j < src.len() ==> final!(s)[j] === src[j]),
    )

pub fn fill_with<T, F: Produce<Output = T>>(s: &mut [T], f: &mut F)
    needs(&F::Needs)
    gives(@(final!(s).len() === s.len()))
```

## Using the element indexing traits

`index_bound` turns the ordinary length bound into the observation used
by [Index and IndexMut](index.md). Call it before a qualified accessor
call using the default assurance. The implementation proves this fact
from `project_length` without exposing the observation's definition.

```
pub fn index_bound<T: Model>(s: &[T], i: usize)
    needs(@(i < s.len()))
    gives(@(<[T] as Index<usize>>::in_bounds(s, i)))
```

## Reversal, traversal and exact lengths

Reversal preserves length and maps every entry to its mirror, including
the middle of odd lengths. The implementation moves pairs through
exclusive loans and tracks the untouched middle separately from the
two finished ends.

For positions use the half-open range `0usize..s.len()`. The range
owns no loan. Pass a slice to a reference step and prove its bounds
for that slice. Backward steps take the predecessor explicitly. A mutable
step describes exactly how the returned loan updates the supplied slice.

Chunk operations take a cut measured from the front, including for a
suffix. The suffix length plus the cut equals the input length. The
result is a slice with a checked length. Rust's fixed-size array reference
would additionally require an array projection and compatible layout.

Releasing `first_chunk_mut` preserves the parent length. When the returned
chunk still has length `cut`, reading that prefix back gives exactly its
final snapshots, including for an empty or full prefix. This follows from
the splice equation. The condition matters because the release proof must
handle arbitrary replacement snapshots.

```
pub fn reverse<T: ?Discard + Model>(s: &mut [T])
    gives(
        @(final!(s).len() === s.len()),
        @(
            forall |i: Nat|
                i < s.len()
                    ==> forall |j: Nat|
                        j < s.len() ==> i + j + 1 === s.len() ==> final!(s)[i] === s[j]
        ),
    )

pub fn next_ref<T: ?Discard>(it: &mut Range<usize>, s: &[T]) -> (x: &T)
    needs(@(it.start < it.end), @(it.end <= s.len()))
    gives(@(x === s[it.start]), @(final!(it).start === it.start + 1), @(final!(it).end === it.end))

pub fn next_ref_mut<T: ?Discard>(it: &mut Range<usize>, s: &mut [T]) -> (x: &mut T)
    needs(@(it.start < it.end), @(it.end <= s.len()))
    gives(
        @(x === s[it.start]),
        @(final!(it).start === it.start + 1),
        @(final!(it).end === it.end),
        @(final!(s) === s.update(it.start, final!(x))),
    )

pub fn next_back_ref<T: ?Discard>(it: &mut Range<usize>, i: usize, s: &[T]) -> (x: &T)
    needs(@(it.start < it.end), @(i + 1 === it.end), @(i < s.len()))
    gives(@(final!(it).start === it.start), @(final!(it).end === i), @(x === s[i]))

pub fn next_back_ref_mut<T: ?Discard>(it: &mut Range<usize>, i: usize, s: &mut [T]) -> (x: &mut T)
    needs(@(it.start < it.end), @(i + 1 === it.end), @(i < s.len()))
    gives(
        @(final!(it).start === it.start),
        @(final!(it).end === i),
        @(x === s[i]),
        @(final!(s) === s.update(i, final!(x))),
    )

pub fn first_chunk<T: ?Discard>(s: &[T], cut: usize) -> (chunk: &[T])
    needs(@(cut <= s.len()))
    gives(@(chunk === s[..cut]), @(chunk.len() === cut))

pub fn first_chunk_mut<T: ?Discard>(s: &mut [T], cut: usize) -> (chunk: &mut [T])
    needs(@(cut <= s.len()))
    gives(
        @(chunk === s[..cut]),
        @(final!(s) === s.splice(0, cut, final!(chunk))),
        @(chunk.len() === cut),
        @(final!(s).len() === s.len()),
        @(
            final!(chunk).len() === cut
                ==> take_list(cut, snapshots<T>(snap!(final!(s))))
                    === snapshots<T>(snap!(final!(chunk)))
        ),
    )

pub fn split_first_chunk<T: ?Discard>(s: &[T], cut: usize) -> (chunk: &[T], rest: &[T])
    needs(@(cut <= s.len()))
    gives(
        @(chunk === s[..cut]),
        @(rest === s[cut..]),
        @(chunk.len() === cut),
        @(rest.len() + cut === s.len()),
    )

pub fn split_first_chunk_mut<T: ?Discard>(s: &mut [T], cut: usize) -> (
    chunk: &mut [T],
    rest: &mut [T],
)
    needs(@(cut <= s.len()))
    gives(
        @(chunk === s[..cut]),
        @(rest === s[cut..]),
        @(final!(s) === s.splice(0, cut, final!(chunk)).splice(cut, s.len(), final!(rest))),
        @(chunk.len() === cut),
        @(rest.len() + cut === s.len()),
    )

pub fn last_chunk<T: ?Discard>(s: &[T], cut: usize) -> (chunk: &[T])
    needs(@(cut <= s.len()))
    gives(@(chunk === s[cut..]), @(chunk.len() + cut === s.len()))

pub fn last_chunk_mut<T: ?Discard>(s: &mut [T], cut: usize) -> (chunk: &mut [T])
    needs(@(cut <= s.len()))
    gives(
        @(chunk === s[cut..]),
        @(final!(s) === s.splice(cut, s.len(), final!(chunk))),
        @(chunk.len() + cut === s.len()),
    )

pub fn split_last_chunk<T: ?Discard>(s: &[T], cut: usize) -> (rest: &[T], chunk: &[T])
    needs(@(cut <= s.len()))
    gives(
        @(chunk === s[cut..]),
        @(rest === s[..cut]),
        @(chunk.len() + cut === s.len()),
        @(rest.len() === cut),
    )

pub fn split_last_chunk_mut<T: ?Discard>(s: &mut [T], cut: usize) -> (
    rest: &mut [T],
    chunk: &mut [T],
)
    needs(@(cut <= s.len()))
    gives(
        @(chunk === s[cut..]),
        @(rest === s[..cut]),
        @(final!(s) === s.splice(0, cut, final!(rest)).splice(cut, s.len(), final!(chunk))),
        @(chunk.len() + cut === s.len()),
        @(rest.len() === cut),
    )
```

## Bulk mutation

Swap requires equal lengths. Rotation accepts a distance through the
length inclusive. The two equations for each direction describe the
positions on either side of the wrap without evaluating a remainder at
length zero. The implementation reverses each part and then the whole.

For `copy_within`, `src` and `count` specify the half-open source range.
Both ranges must fit. The source in the contract is the entry snapshot,
including when the destination overlaps it. Higher destinations copy
backward, lower or equal destinations copy forward. All four operations
use constant auxiliary storage. The exchange moves each pair through
two exclusive loans. Rotations move elements through the same loans as reversal.
Only `copy_within` requires copyable elements among these four operations.

```
pub fn swap_with_slice<T: ?Discard + Model>(a: &mut [T], b: &mut [T])
    needs(@(a.len() === b.len()))
    gives(
        @(final!(a).len() === a.len()),
        @(final!(b).len() === b.len()),
        @(forall |k: Nat| k < b.len() ==> final!(a)[k] === b[k]),
        @(forall |k: Nat| k < a.len() ==> final!(b)[k] === a[k]),
    )

pub fn rotate_left<T: ?Discard + Model>(s: &mut [T], left: usize)
    needs(@(left <= s.len()))
    gives(
        @(final!(s).len() === s.len()),
        @(
            forall |i: Nat|
                i < s.len()
                    ==> forall |j: Nat|
                        j < s.len()
                            ==> (i + left === j || i + left === j + s.len())
                                ==> final!(s)[i] === s[j]
        ),
    )

pub fn rotate_right<T: ?Discard + Model>(s: &mut [T], right: usize)
    needs(@(right <= s.len()))
    gives(
        @(final!(s).len() === s.len()),
        @(
            forall |i: Nat|
                i < s.len()
                    ==> forall |j: Nat|
                        j < s.len()
                            ==> (j + right === i || j + right === i + s.len())
                                ==> final!(s)[i] === s[j]
        ),
    )

pub fn copy_within<T: Copy + Model>(s: &mut [T], src: usize, count: usize, dst: usize)
    needs(@(src + count <= s.len()), @(dst + count <= s.len()))
    gives(
        @(final!(s).len() === s.len()),
        @(forall |k: Nat| k < s.len() ==> (k < dst || dst + count <= k) ==> final!(s)[k] === s[k]),
        @(
            forall |k: Nat|
                k < s.len()
                    ==> forall |j: Nat|
                        j < s.len()
                            ==> dst <= k
                                ==> k < dst + count
                                    ==> k + src === j + dst ==> final!(s)[k] === s[j]
        ),
    )
```

## Fixed-width views

The logical argument `n` specifies the exact number of elements. The
caller proves the width and bounds before borrowing. For example,
`fixed_view_mut<u32, 2>(&mut s, 1, 3)` borrows positions 1 and 2.
The resulting length proof justifies access at either relative index.
The release contract restores the parent by splicing the final view into
the original range. Empty views are allowed at any in-bounds cut.

These views retain type `[T]`. They cannot be passed directly to code
requiring an array place of type `[T; N]`.

```
pub fn as_fixed<T: ?Discard, n: Nat>(s: &[T]) -> (v: &[T])
    needs(@(s.len() === n))
    gives(@(v === s), @(v.len() === n))

pub fn as_fixed_mut<T: ?Discard, n: Nat>(s: &mut [T]) -> (v: &mut [T])
    needs(@(s.len() === n))
    gives(@(v === s), @(final!(s) === final!(v)), @(v.len() === n))

pub fn fixed_view<T: ?Discard, n: Nat>(s: &[T], start: usize, end: usize) -> (v: &[T])
    needs(@(start + n === end), @(end <= s.len()))
    gives(@(v === s[start..end]), @(v.len() === n))

pub fn fixed_view_mut<T: ?Discard, n: Nat>(s: &mut [T], start: usize, end: usize) -> (v: &mut [T])
    needs(@(start + n === end), @(end <= s.len()))
    gives(
        @(v === s[start..end]),
        @(final!(s) === s.splice(start, end, final!(v))),
        @(v.len() === n),
    )
```

## Scoped reference iteration

The [array reference iterators](array.md#reference-iterators) also operate
on borrowed slices. Their items are `Ref<k, T>` and `RefMut<k, T>`.
For example, enter `using s.lend_mut() as r`, then call `r.iter_mut()`.
Each successful `next()` gives a distinct exclusive reference. Its
`deref_mut()` accessor opens a place under the same lifetime capability.
The reference value can pass through Option. The place cannot.

## Ordering and search

Natural search requires proof that every earlier element is at most
every later element in the model order. `check_sorted` decides precisely
this proposition with a single pass over adjacent pairs. Its successful
branch supplies the proof. A caller can also supply an existing proof and
reuse it for many searches on an unchanged slice. The proof is erased.

`binary_search` returns `(found, i)` in logarithmic time. It finds the
first element greater than the key and tests the predecessor, if present.
On a hit it proves equality at **the last matching position**. Every
later element is strictly greater. Rust permits any matching position.
On a miss, `i` is the insertion position, possibly the length. Every
element before it is strictly smaller and every element from it onward
is strictly greater. The contract rules out a tie by excluding one
direction of the order on each side of the cut. An empty slice yields
`(false, 0)`.

The callback searches use the iterator library's `Mapper` with unit
permission. A search comparator compares the visited element to the
sought value. `partition_point` finds the first false position in a true
prefix followed by a false suffix. These calls guarantee safe positions
even on unpartitioned input. Interpreting a position as a boundary
requires a consistent partition or comparison.

The `is_sorted` family tests adjacent elements. The boolean comparator
accepts pairs in order, including ties. The key variant computes one key
per visited element. A slice shorter than two elements always passes.
`PartialOrd` and callbacks do not yet expose a logical relation. Use
`check_sorted` for a certificate under `Ord`.

```
pub fn partition_point<T, F: Predicate<T, Needs = ()>>(s: &[T], predicate: &mut F) -> (i: usize)
    gives(@(i <= s.len()))

pub fn is_sorted<T: PartialOrd>(s: &[T]) -> (ok: bool) gives(@(!ok ==> 1 < s.len()))

pub fn is_sorted_by<T: Copy, F: Compare<T, Output = bool>>(s: &[T], compare: &mut F) -> (ok: bool)
    gives(@(!ok ==> 1 < s.len()))

pub fn is_sorted_by_key<T: Copy, K: PartialOrd, F: Mapper<T, Output = K, Needs = ()>>(
    s: &[T],
    key: &mut F,
) -> (ok: bool)
    gives(@(!ok ==> 1 < s.len()))

pub fn check_sorted<T: ?Discard + Model + Ord>(s: &[T]) -> (ok: bool)
    gives(
        @(
            ok
                <==> (
                    forall |j: Nat|
                        j < s.len()
                            ==> forall |k: Nat|
                                k < j ==> k < s.len() ==> <ModelOf<T> as TotalOrder>::le(s[k], s[j])
                )
        ),
    )

pub fn binary_search<T: ?Discard + Model + Ord>(s: &[T], key: &T) -> (found: bool, i: usize)
    needs(
        sorted: @(
            forall |j: Nat|
                j < s.len()
                    ==> forall |k: Nat|
                        k < j ==> k < s.len() ==> <ModelOf<T> as TotalOrder>::le(s[k], s[j])
        ),
    )
    gives(
        @(i <= s.len()),
        @(found ==> i < s.len()),
        @(found ==> i < s.len() ==> s[i] == key),
        @(forall |k: Nat| k < i ==> k < s.len() ==> <ModelOf<T> as TotalOrder>::le(s[k], key)),
        @(forall |k: Nat| i < k ==> k < s.len() ==> !<ModelOf<T> as TotalOrder>::le(s[k], key)),
        @(
            !found
                ==> forall |k: Nat|
                    k < i ==> k < s.len() ==> !<ModelOf<T> as TotalOrder>::le(key, s[k])
        ),
        @(
            !found
                ==> forall |k: Nat|
                    i <= k ==> k < s.len() ==> !<ModelOf<T> as TotalOrder>::le(s[k], key)
        ),
    )

pub fn binary_search_by<T: Copy, F: Mapper<T, Output = Ordering, Needs = ()>>(
    s: &[T],
    compare: &mut F,
) -> (found: bool, i: usize)
    gives(@(i <= s.len()), @(found ==> i < s.len()))

pub fn binary_search_by_key<T: Copy, K: Ord + PartialEq, F: Mapper<T, Output = K, Needs = ()>>(
    s: &[T],
    key: &K,
    extract: &mut F,
) -> (found: bool, i: usize)
    gives(@(i <= s.len()), @(found ==> i < s.len()))
```

## In-place sorting

The stable operations insert each element by exchanging adjacent inverted
pairs. Equal keys stay in their original order, and the worst case is
quadratic. The unstable variants use heapsort, with O(n log n) work in the
worst case, and make no stability promise. All use constant auxiliary
storage and linear comparisons on sorted input. No allocator is required.

The natural and comparator sorts move elements without copying them.
The comparator takes two borrowed elements. A key extractor implements
`Mapper` and receives a copy. The implementation can extract a key more
than once. The sort contracts guarantee length and permutation even when
the comparator is inconsistent. The ordering and stability behavior for
consistent comparisons is tested against Rust.

A permutation preserves every proposition on snapshot lists that holds
initially and survives any exchange of two valid cells. This accounts
for repeated values. The elimination lemma makes the proof usable by a
client without opening the definition.

The same principle gives a stronger certificate for natural stable
sort. `stable_reordering` permits only adjacent exchanges of strictly
inverted pairs. For any predicate on snapshot lists, a caller proves
the initial case and this one exchange case to derive the final case
via `preserve_stable_reordering`. Distinct snapshots that compare equal
cannot cross. The certificate alone permits zero exchanges. Both natural sorts
also establish the all-pairs order required by `binary_search`. A caller
can therefore search the released slice directly. The unstable variant
guarantees sortedness, length and permutation. Clients that need stability
use `sort`.

```proverb
pub trait SliceOrder<T: ?Discard> {
    fn compare(&mut self, a: &T, b: &T) -> Ordering;
}

pub logic fn permutation<X: Logical + Copy>(orig: List<X>, xs: List<X>) -> Prop;

pub logic fn preserve_permutation<X: Logical + Copy>(
    orig: List<X>,
    xs: List<X>,
    prior: @(permutation(orig, xs)),
) -> @(
    forall |p: List<X> -> Prop|
        p(orig)
            ==> (
                forall |zs: List<X>, u: Nat, v: Nat|
                    forall |hu: @(u < length(zs)), hv: @(v < length(zs))|
                        p(zs)
                            ==> p(
                                modify(
                                    modify(zs, u, |_x: X| read_at(zs, v, hv)),
                                    v,
                                    |_y: X| read_at(zs, u, hu),
                                ),
                            )
            )
                ==> p(xs)
);

pub logic fn stable_reordering<X: Logical + Copy>(
    le: (X, X) -> Prop,
    orig: List<X>,
    xs: List<X>,
) -> Prop;

pub logic fn preserve_stable_reordering<X: Logical + Copy>(
    le: (X, X) -> Prop,
    orig: List<X>,
    xs: List<X>,
    prior: @(stable_reordering(le, orig, xs)),
) -> @(
    forall |p: List<X> -> Prop|
        p(orig)
            ==> (
                forall |zs: List<X>, u: Nat, v: Nat|
                    forall |hu: @(u < length(zs)), hv: @(v < length(zs))|
                        v + 1 === u
                            ==> !le((read_at(zs, v, hv), read_at(zs, u, hu)))
                                ==> p(zs)
                                    ==> p(
                                        modify(
                                            modify(zs, u, |_x: X| read_at(zs, v, hv)),
                                            v,
                                            |_y: X| read_at(zs, u, hu),
                                        ),
                                    )
            )
                ==> p(xs)
);
```

```
pub fn sort<T: ?Discard + Model + Ord>(s: &mut [T])
    gives(
        @(
            forall |j: Nat|
                j < final!(s).len()
                    ==> forall |k: Nat|
                        k < j
                            ==> k < final!(s).len()
                                ==> <ModelOf<T> as TotalOrder>::le(final!(s)[k], final!(s)[j])
        ),
        @(final!(s).len() === s.len()),
        @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
        @(
            stable_reordering(
                |pair: (Snap<T>, Snap<T>)| <ModelOf<T> as TotalOrder>::le(
                    T::model(pair.0),
                    T::model(pair.1),
                ),
                snapshots<T>(snap!(s)),
                snapshots<T>(snap!(final!(s))),
            )
        ),
    )

pub fn sort_by<T: ?Discard + Model, F: SliceOrder<T>>(s: &mut [T], compare: &mut F)
    gives(
        @(final!(s).len() === s.len()),
        @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
    )

pub fn sort_by_key<T: Copy + Model, K: Ord, F: Mapper<T, Output = K, Needs = ()>>(
    s: &mut [T],
    key: F,
)
    gives(
        @(final!(s).len() === s.len()),
        @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
    )

pub fn sort_unstable<T: ?Discard + Model + Ord>(s: &mut [T])
    gives(
        @(
            forall |j: Nat|
                j < final!(s).len()
                    ==> forall |k: Nat|
                        k < j
                            ==> k < final!(s).len()
                                ==> <ModelOf<T> as TotalOrder>::le(final!(s)[k], final!(s)[j])
        ),
        @(final!(s).len() === s.len()),
        @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
    )

pub fn sort_unstable_by<T: ?Discard + Model, F: SliceOrder<T>>(s: &mut [T], compare: &mut F)
    gives(
        @(final!(s).len() === s.len()),
        @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
    )

pub fn sort_unstable_by_key<T: Copy + Model, K: Ord, F: Mapper<T, Output = K, Needs = ()>>(
    s: &mut [T],
    key: F,
)
    gives(
        @(final!(s).len() === s.len()),
        @(permutation(snapshots<T>(snap!(s)), snapshots<T>(snap!(final!(s))))),
    )
```

## Selection

The caller proves the zero-based rank is in bounds. All three accessors
return exclusive loans of the prefix, pivot and suffix. Their snapshots
in that order form a permutation of the input. Natural selection proves
that each element on the left is at most the pivot and each element on
the right is at least the pivot. Equal elements may occur on either side.
The contract leaves the order within each side unspecified.

A comparator is consumed by value so the result borrows only the slice.
The key variant uses the same unit-permission mapper as sorting and
requires copyable elements. Neither callback interface certifies an
ordering relation. These two variants guarantee the partition sizes,
permutation and restoration even for inconsistent callbacks.

On release, `selection_write` starts with the permuted snapshots. It
overwrites the first `i` positions from `a`, writes `x` at `i` and
overwrites the next `count` positions from `b`. As with splice, each
overwrite takes at most the requested number of supplied elements and
preserves the parent length.

```proverb
pub logic fn selection_write<X: Logical + Copy>(
    xs: List<X>,
    i: Nat,
    count: Nat,
    a: List<X>,
    x: X,
    b: List<X>,
) -> List<X>;
```

The implementation currently sorts in place before splitting. It uses
constant auxiliary storage and takes O(n log n) time in the worst case.
Rust's linear selection bound remains a performance gap. The Rust oracle
checks all 90 valid ranks across prefixes of six arrays for each of the
three variants. It compares keys for tied payloads, normalizes the order
within partitions and exercises writes through all three loans.

```
pub fn select_nth_unstable<T: ?Discard + Model + Ord>(s: &mut [T], i: usize) -> (
    a: &mut [T],
    x: &mut T,
    b: &mut [T],
)
    needs(@(i < s.len()))
    gives(
        @(a.len() === i),
        @(b.len() + (i + 1) === s.len()),
        @(
            permutation(
                snapshots<T>(snap!(s)),
                join_at(snapshots<T>(snap!(a)), snap!(x), snapshots<T>(snap!(b))),
            )
        ),
        @(forall |k: Nat| k < a.len() ==> <ModelOf<T> as TotalOrder>::le(a[k], x)),
        @(forall |k: Nat| k < b.len() ==> <ModelOf<T> as TotalOrder>::le(x, b[k])),
        @(final!(s).len() === s.len()),
        @(
            snapshots<T>(snap!(final!(s)))
                === selection_write(
                    join_at(snapshots<T>(snap!(a)), snap!(x), snapshots<T>(snap!(b))),
                    i,
                    to_nat(s.len() - (i + 1)),
                    snapshots<T>(snap!(final!(a))),
                    snap!(final!(x)),
                    snapshots<T>(snap!(final!(b))),
                )
        ),
    )

pub fn select_nth_unstable_by<T: ?Discard + Model, F: SliceOrder<T>>(
    s: &mut [T],
    i: usize,
    cmp: F,
) -> (a: &mut [T], x: &mut T, b: &mut [T])
    needs(@(i < s.len()))
    gives(
        @(a.len() === i),
        @(b.len() + (i + 1) === s.len()),
        @(
            permutation(
                snapshots<T>(snap!(s)),
                join_at(snapshots<T>(snap!(a)), snap!(x), snapshots<T>(snap!(b))),
            )
        ),
        @(final!(s).len() === s.len()),
        @(
            snapshots<T>(snap!(final!(s)))
                === selection_write(
                    join_at(snapshots<T>(snap!(a)), snap!(x), snapshots<T>(snap!(b))),
                    i,
                    to_nat(s.len() - (i + 1)),
                    snapshots<T>(snap!(final!(a))),
                    snap!(final!(x)),
                    snapshots<T>(snap!(final!(b))),
                )
        ),
    )

pub fn select_nth_unstable_by_key<T: Copy + Model, K: Ord, F: Mapper<T, Output = K, Needs = ()>>(
    s: &mut [T],
    i: usize,
    key: F,
) -> (a: &mut [T], x: &mut T, b: &mut [T])
    needs(@(i < s.len()))
    gives(
        @(a.len() === i),
        @(b.len() + (i + 1) === s.len()),
        @(
            permutation(
                snapshots<T>(snap!(s)),
                join_at(snapshots<T>(snap!(a)), snap!(x), snapshots<T>(snap!(b))),
            )
        ),
        @(final!(s).len() === s.len()),
        @(
            snapshots<T>(snap!(final!(s)))
                === selection_write(
                    join_at(snapshots<T>(snap!(a)), snap!(x), snapshots<T>(snap!(b))),
                    i,
                    to_nat(s.len() - (i + 1)),
                    snapshots<T>(snap!(final!(a))),
                    snap!(final!(x)),
                    snapshots<T>(snap!(final!(b))),
                )
        ),
    )
```

## Rust coverage and implementation order

The split accessors `split_element_mut` and `split_around_mut` yield
three loans in slice order. The former isolates one element. The latter
isolates a half-open range, which may be empty. All three parts may be
edited before the parent is restored.

The fixed-arity disjoint accessors preserve argument order. An index
must be strictly below the lower bound or at least the upper bound of
each range it accompanies. For two ranges the end of either must be
at or before the start of the other. This permits touching endpoints
and empty ranges at those endpoints. On release the parent is the
sequence of updates and splices shown in each contract. No element
requires copying.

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
| `get_mut`, `first_mut`, `last_mut` | Use a bounds guard and borrow with `at_mut`, `first_mut` or `last_mut`. |
| `split_first_mut`, `split_last_mut` | Borrow the endpoint and remainder together. Supply the last index for the latter. |
| `get_disjoint_mut` (fixed arities) | `get_two_mut` and `get_three_mut` take pairwise distinct indices. `get_two_ranges_mut` takes separated ranges in either order. `get_element_range_mut` pairs one index with a range excluding it. |
| `swap`, `replace` | Both require bounds proofs and can move non-Copy elements. |
| `split_at_mut_checked` | Guard the cut and use `split_at_mut`. Both parts share the parent hold. |
| `fill`, `copy_from_slice` | Copyable elements. Supply an equal-length proof for the copy. |
| `get(lo..hi)` | Guard with `has_range` and call `range` or `range_mut`. |

Run `python3 std/slice/check.py` after building the driver. The Rust
reference enumerates all ten subslices of three distinct values and all
cuts through one past each view's end. The Proverb program checks the
returned elements and lengths, including the two neighbors of each cut.
A second Rust reference runs the same 30 cuts on mutable subslices. It
writes to the last element on the left and the first on the right when
present. The Proverb test compares the entire backing array after release,
including guard values on both ends. It also checks all nine ordered swaps,
five indexed edits and an endpoint split sequence. Six more cases borrow
each position with each distinct second position, write twice, and check
the returned old value and the full backing array. The view reference
exercises 40 combinations of subslices and widths.

The search reference compares search results and complete returned views
for 76 inputs including duplicates, empty matches, missing keys, patterns
longer than the input, adjacent matches and overlap. The bulk write
reference compares all five backing cells after both
operations on all 21 subslices, including the six empty ones. A further 21 cases
reverse every subslice. For each of six cuts the Rust oracle exercises
four mutable chunk operations and compares all five cells after release.
The proof tests check length and restoration at a generic call site and
reject a claim that an exclusive prefix cannot change its parent.

The non-Copy reference clones and generates values in each of the 21
subranges of five elements. It checks the source, every destination cell
after both operations and the producer call count.

The permutation reference checks 21 exchanges between slices and 112
rotations of copyable elements. For non-Copy records it checks six
exchanges between slices, nine pairs of indices, eight rotations, a
reversal and two comparator sorts. The overlap reference covers all
91 valid source, count and destination
triples for length five. The fixed-width reference compares 21 views
with Rust array borrows, including empty views. Generic proof clients
derive selected output values directly from the public contracts.

### Parity inventory

Of 96 stable safe general-purpose methods defined in Rust's core slice
sources, 76 have equivalents under the conventions above. Swaps, reversal
and rotations accept non-Copy elements. Use `fill` with `Copy` and `fill_clone` with `Clone`.
Eight return slices with exact lengths. Two more support whole-slice fixed
widths through logical arguments.
The other 10 are outstanding.
Count each method once, regardless of overloads or Proverb helpers.

| Coverage or missing family | Count | Rust methods |
| --- | ---: | --- |
| Guarded access and splits | 17 | `len`, `is_empty`, `first`, `first_mut`, `split_first`, `split_first_mut`, `split_last`, `split_last_mut`, `last`, `last_mut`, `get`, `get_mut`, `swap`, `split_at`, `split_at_mut`, `split_at_checked`, `split_at_mut_checked` |
| Shared group iterators | 3 | `windows`, `chunks`, `rchunks` |
| Exact and mutable chunk iterators | 6 | `chunks_mut`, `chunks_exact`, `chunks_exact_mut`, `rchunks_mut`, `rchunks_exact`, `rchunks_exact_mut` |
| Scoped reference iterators | 2 | `iter`, `iter_mut` |
| Exact-length slices | 8 | `first_chunk`, `first_chunk_mut`, `split_first_chunk`, `split_first_chunk_mut`, `split_last_chunk`, `split_last_chunk_mut`, `last_chunk`, `last_chunk_mut` |
| Fixed-width slice loans | 2 | `as_array`, `as_mut_array` |
| Remaining array views | 5 | `as_chunks`, `as_rchunks`, `as_chunks_mut`, `as_rchunks_mut`, `array_windows` |
| Predicate and adjacent iterators | 12 | `chunk_by`, `chunk_by_mut`, `split`, `split_mut`, `split_inclusive`, `split_inclusive_mut`, `rsplit`, `rsplit_mut`, `splitn`, `splitn_mut`, `rsplitn`, `rsplitn_mut` |
| Equality scans with witnesses | 8 | `contains`, `starts_with`, `ends_with`, `strip_prefix`, `strip_suffix`, `strip_circumfix`, `trim_prefix`, `trim_suffix` |
| Ordering and search | 7 | `binary_search`, `binary_search_by`, `binary_search_by_key`, `is_sorted`, `is_sorted_by`, `is_sorted_by_key`, `partition_point` |
| Verified bulk writes | 7 | `swap_with_slice`, `rotate_left`, `rotate_right`, `copy_within`, `reverse`, `fill`, `copy_from_slice` |
| Generated and cloned writes | 2 | `fill_with`, `clone_from_slice` |
| Unstable sorting | 3 | `sort_unstable`, `sort_unstable_by`, `sort_unstable_by_key` |
| Selection | 3 | `select_nth_unstable`, `select_nth_unstable_by`, `select_nth_unstable_by_key` |
| Rebinding a handle slot | 6 | `split_off`, `split_off_mut`, `split_off_first`, `split_off_first_mut`, `split_off_last`, `split_off_last_mut` |
| Provenance and separation | 3 | `get_disjoint_mut`, `element_offset`, `subslice_range` |
| Shape conversion | 2 | `as_flattened`, `as_flattened_mut` |

For shared [windows and chunks](array.md#shared-windows-and-chunks),
lend the view and call `r.windows(width)`, `r.chunks(width)` or
`r.rchunks(width)`. The Rust oracle covers every subrange of a four-element
array at widths one through five. It checks group boundaries and element
order for all three iterators.

For [exact chunks](array.md#exact-remainders), use `chunks_exact` or
`rchunks_exact`. The mutable versions consume the handle. The same
lifetime governs all yielded groups and their remainder. Direct steps
such as `chunk_mut` and `split_at_mut` retain their explicit restoration
contracts. The general iterator interface does not promise a sequence
of element models or a progress proof.

[Predicate splits](array.md#predicate-splits) accept a predicate with
unit permission. [Adjacent groups](array.md#adjacent-groups) compare
borrowed elements. [Split-off operations](array.md#taking-from-either-end)
take a mutable handle slot, with a cut position and side for range cuts.
These are behavioral equivalents under Proverb's borrowing conventions.

The group oracle compares all 21 subranges of five elements, including
adjacent separators. It checks 588 shared sequences and 588 mutable
write patterns, including untouched elements outside each view.
The rebinding oracle checks 60 cases including failed cuts and empty
views. The tests keep returned handles live through later splits.

The denominator excludes module functions such as `from_ref` and
`from_mut`, raw pointer interfaces, element-specific methods and
allocation-library methods. The latter include `sort`, `sort_by`,
`sort_by_key`, `sort_by_cached_key`, `to_vec`, `into_vec`, `repeat`,
`concat` and `join`. The first three are implemented here and counted separately.

### Remaining families

| Priority | Family | Next capability or proof |
| --- | --- | --- |
| P0 | Arbitrary disjoint mutable selections | Generalize the checked pairs and triples to a collection of arbitrary length with pairwise separation and restoration. |
| P0 | Stronger iterator contracts | Relate yielded groups and the remaining view to the original contents. Express progress and restoration through the iterator interface. |
| P1 | `from_ref`, `from_mut`, array views, fixed-size chunks and flattening | Borrow conversion, shape equality, stable returned descriptors and write-back for mutable views. |
| P1 | Ordering proofs | Relate user callbacks to logical ordering laws for comparison and key variants. |
| P1 | Selection performance | Replace the full sort with linear-time partitioning while preserving the contracts. |
| P2 | Cached-key sort, owned conversion, repeat, concatenation and join | Fallible allocation and initialized-prefix guarantees from the owning container. |
| P2 | ASCII, UTF-8, float and SIMD specializations | Element-specific models, encoding and layout guarantees. |

Raw pointer, uninitialized storage and unchecked operations have no
direct safe counterpart here. This comparison excludes trait
implementations and experimental overloads.
