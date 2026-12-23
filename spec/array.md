# Array traversal

Lend the full view `a[..]` or a subrange to iterate by reference.
For positions use `0usize..a.len()`. The ordinary `Range<usize>`
iterator supports reverse traversal and reports the exact remaining length.
In a range loop over a slice or array length, the
step and loop contracts prove that the current index is in bounds.
Use `for (i, x) in r.iter().enumerate()` for both position and element.

The named views borrow the same elements as `a[..]`, including when
`N` is zero. Both views prove their length equals the array length.
The shared view permits reads. After a mutable loan ends,
the array contains the elements written through that view. The
[slice splice model](slice.md) describes the write back to the original
array. Neither operation copies the elements or requires allocation.

```
impl<T: ?Discard, const N: usize> [T; N] {
    pub fn as_slice(&self) -> (s: &[T])
        gives(@(s === self[..]), @(s.len() === self.len()))

    pub fn as_mut_slice(&mut self) -> (s: &mut [T])
        gives(
            @(s === self[..]),
            @(final!(self) === self.splice(0, self.len(), final!(s))),
            @(s.len() === self.len()),
        )
}
```

Direct borrowed steps take the remaining slice as their input.
`next` and `next_back` split one element from that
slice and return the rest. Pass the rest to the next step. The caller
proves that a front step has an element and that a back step names the
last position. The mutable forms restore the element and the rest when
their loans end. Each step proves that exactly one element was removed.
Both `advance` and `advance_mut` prove that exactly `n` elements were
skipped. Skipping the entire input gives an empty rest. A mutable
skip restores the resulting suffix while preserving the skipped prefix.

```
pub fn next<T: ?Discard>(a: &[T]) -> (x: &T, rest: &[T])
    needs(@(0 < a.len()))
    gives(@(x === a[0]), @(rest === a[1..]), @(rest.len() + 1 === a.len()))

pub fn next_back<T: ?Discard>(a: &[T], i: usize) -> (x: &T, rest: &[T])
    needs(@(i < a.len()), @(i + 1 === a.len()))
    gives(@(x === a[i]), @(rest === a[..i]), @(rest.len() + 1 === a.len()))

pub fn next_mut<T: ?Discard>(a: &mut [T]) -> (x: &mut T, rest: &mut [T])
    needs(@(0 < a.len()))
    gives(
        @(x === a[0]),
        @(rest === a[1..]),
        @(final!(a) === a.update(0, final!(x)).splice(1, a.len(), final!(rest))),
        @(rest.len() + 1 === a.len()),
    )

pub fn next_back_mut<T: ?Discard>(a: &mut [T], i: usize) -> (x: &mut T, rest: &mut [T])
    needs(@(i < a.len()), @(i + 1 === a.len()))
    gives(
        @(x === a[i]),
        @(rest === a[..i]),
        @(final!(a) === a.update(i, final!(x)).splice(0, i, final!(rest))),
        @(rest.len() + 1 === a.len()),
    )

pub fn remaining<T: ?Discard>(it: &[T]) -> (n: usize) gives(@(n === it.len()))

pub fn advance<T: ?Discard>(it: &[T], n: usize) -> (rest: &[T])
    needs(@(n <= it.len()))
    gives(@(rest === it[n..]), @(rest.len() + n === it.len()))

pub fn advance_mut<T: ?Discard>(it: &mut [T], n: usize) -> (rest: &mut [T])
    needs(@(n <= it.len()))
    gives(
        @(rest === it[n..]),
        @(final!(it) === it.splice(n, it.len(), final!(rest))),
        @(rest.len() + n === it.len()),
    )
```

The [implementation](../std/array/array.prvb) uses the disjoint return
contracts of [slice](slice.md). The [test](../std/array/check.py) compares
both ends, remaining length and the sum of elements with Rust.

## Const lengths in implementation heads

For `impl<T, const N: usize> Trait for [T; N]`, the receiver determines
both `T` and `N`. The same implementation can run at different lengths,
including zero. Its head overlaps an otherwise matching implementation
at any fixed length. Fixed lengths remain distinct. Two different
parameter declarations retain distinct identities even when the element
types are equal.

A method on this receiver has a length binder carrying the snapshot of
a target `usize`. The array snapshot pairs its element snapshots with a
proof that their count equals the model of that binder. A concrete
invocation instantiates the binder with the checked length, and the
runtime instance includes the concrete array type in its identity.
The length may be read from a whole readable place. The full range
of an array uses that same length for its upper endpoint.

In [Core](13-core.md), an array's length comes from its type
(`core.check.len`). A literal must fit the target word. A receiver
length carries its range proof with the word. Erasure uses the same
concrete length for the layout and the result of the length operation.

## Reference iterators

Lend a full array view or subrange once. Within the scope, `r.iter()`
yields shared reference values, and `r.iter_mut()` consumes its input and
yields move-only exclusive reference values. Both use the iterator
protocol with `Alive<k>` as the permission. Multiple yielded values may
coexist until the enclosing scope ends. Neither a cursor nor its yielded
reference may escape the scope.

```
impl<k: Lifetime, T: ?Discard> Ref<k, [T]> {
    pub fn iter(self) -> (it: Iter<Refs<k, Ref<k, [T]>>, Ref<k, T>>)
        gives(@(it.source.source === self), @(it.source.pos === 0))
}
```

Both cursors use [checked slice projections](lifetime-projections.md).
The shared cursor implements `Iterator` and `FusedIterator` directly.
Its public state is

    pub struct Refs<k: Lifetime, R> {
        pub source: R,
        pub pos: usize,
    }

For `Refs<k, Ref<k, [T]>>`, the item is `Ref<k, T>` and the permission
is `Alive<k>`. The iterator starts at zero on the given capture.
The loop relation preserves the capture and never decreases the position.
Each step preserves the capture. Below its length, the step returns
`Some` with the element model at the previous position and advances
exactly once. At or past its length the step returns `None` and leaves
the position unchanged. This covers even a manually initialized cursor
past the end. Editing the public state starts a new traversal.
The cursor also implements `Generate` with the same operation.
A client can use `explain_step` to recover the underlying facts from
the iterator contract without opening the implementation.

```
impl<k: Lifetime, T: ?Discard> Refs<k, Ref<k, [T]>> {
    pub logic fn explain_step(
        b: ModelOf<Self>,
        item: ModelOf<Option<Ref<k, T>>>,
        a: ModelOf<Self>,
        step: @(<Self as Iterator>::step(b, item, a)),
    ) -> @(
        b.source === a.source && b.pos <= a.pos && match item {
            None => length(b.source) <= b.pos && a.pos === b.pos,
            Some(x) => b.pos < length(b.source) && a.pos === b.pos + 1 &&
                (forall |h: @(b.pos < length(b.source))| x === read_at(b.source, b.pos, h)),
        }
    )
}

impl<k: Lifetime, T: ?Discard> RefMut<k, [T]> {
    pub fn iter_mut(self) -> (
        it: Iter<Scoped<k, RefMut<k, T>, RefsMut<k, RefMut<k, [T]>>>, RefMut<k, T>>,
    )
        gives(
            @(model!(it).source.done === false),
            @(
                Iter<
                    Scoped<k, RefMut<k, T>, RefsMut<k, RefMut<k, [T]>>>,
                    RefMut<k, T>,
                >::remaining_handle(snap!(it))
                    === snap!(self)
            ),
        )
}
```

Consuming a mutable iterator with `into_slice` transfers exactly its
remaining exclusive handle. Before any step this is the original handle.
After exhaustion it is a handle to an empty slice. A previously yielded
element may remain live while the caller uses the suffix. The snapshot
equality identifies the handle, without granting access or describing
the current contents of mutable storage.

```
impl<k: Lifetime, T: ?Discard> Iter<
    Scoped<k, RefMut<k, T>, RefsMut<k, RefMut<k, [T]>>>,
    RefMut<k, T>,
> {
    pub logic fn remaining_handle(s: Snap<Self>) -> Snap<RefMut<k, [T]>>

    pub fn into_slice(self) -> (out: RefMut<k, [T]>)
        needs(&Alive<k>)
        gives(@(snap!(out) === Self::remaining_handle(snap!(self))))
}
```

The exclusive generator removes the remaining handle before splitting it.
A successful step leaves only the suffix in the cursor. An empty suffix
ends the iteration, and subsequent calls continue to return None.
Its state is private. The `Scoped<k, A, F>` adapter implements
`Iterator<Item = A, Needs = Alive<k>>` for a generator with the same
output and permission. It also implements `FusedIterator`. Its logical
model is `ScopedState<Snap<F>>`. The model keeps the full generator
snapshot private and exposes a public `done: ModelOf<bool>` field.
Only the iterator can change the runtime flag.

The flag starts false. It records whether a call has already returned
`None`, so consuming the last item does not set it. Returning `Some`
requires the flag to be false before and after the call. Returning
`None` sets it to true. Once true, the flag stays true across a step or
any number of loop iterations. A subsequent step returns `None` without
calling the generator and preserves the entire source model, including
the private generator snapshot. The same equality holds from loop entry
if the source was already exhausted then. Use `explain_step` for one
call and `explain_within` for the loop invariant. These guarantees apply
to mutable element iteration and the scoped view and group iterators.
They give no identity or restoration proof for the referent of an
exclusive handle.

```
impl<k: Lifetime, A, F: Generate<Output = A, Needs = Alive<k>>> Scoped<k, A, F> {
    pub logic fn explain_step(
        b: ModelOf<Self>,
        item: ModelOf<Option<A>>,
        a: ModelOf<Self>,
        step: @(<Self as Iterator>::step(b, item, a)),
    ) -> @(
        ((b.done === true) ==> (a.done === true))
            && ((b.done === true) ==> (a === b))
            && match item {
                None => (a.done === true),
                Some(_) => (b.done === false) && (a.done === false),
            }
    )

    pub logic fn explain_within(
        o: ModelOf<Self>,
        n: ModelOf<Self>,
        w: @(<Self as Iterator>::within(o, n)),
    ) -> @(((o.done === true) ==> (n.done === true)) && ((o.done === true) ==> (n === o)))
}
```

A loop consumes the iterator in `for x in r.iter()` or
`for mut x in r.iter_mut()`. Use `for mut x in &mut it` to resume an
iterator in place. The handle itself has no cursor position.
Use accessor steps for direct place loans without storing a reference value.

The shared iterator's `as_slice` returns a reference to the remaining slice
under the original key. Taking the view does not advance the cursor.
It may be retained while the cursor advances. At or beyond the end,
the view is the empty suffix.

```
impl<k: Lifetime, T: ?Discard> Iter<Refs<k, Ref<k, [T]>>, Ref<k, T>> {
    pub fn as_slice(&self) -> (out: Ref<k, [T]>)
        needs(&Alive<k>)
        gives(
            @(
                self.source.pos <= length(self.source.source)
                    ==> drop_list<ModelOf<T>>(self.source.pos, self.source.source) === out
            ),
            @(
                length(self.source.source) < self.source.pos
                    ==> drop_list<ModelOf<T>>(length(self.source.source), self.source.source)
                        === out
            ),
        )
}
```

## Shared windows and chunks

Each method requires a positive width. Windows overlap, advancing one
element at a time. Chunks partition from the front or, for `rchunks`,
from the back. Each group keeps the original element order. Exact
iterators leave a short group for the remainder. Other chunk iterators
include a final short group. Empty input yields no groups.

Exclusive iteration moves the remaining handle out of the cursor and
partitions it using a checked mutable split. Only the unyielded side
can be put back into the cursor. Earlier groups remain usable, including
after exhaustion. Overlapping windows are shared only.

```
impl<k: Lifetime, T: ?Discard> Ref<k, [T]> {
    pub fn windows(self, width: usize) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Views<k, Ref<k, [T]>>>, Ref<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn chunks(self, width: usize) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Views<k, Ref<k, [T]>>>, Ref<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn rchunks(self, width: usize) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Views<k, Ref<k, [T]>>>, Ref<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn chunks_exact(self, width: usize) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Views<k, Ref<k, [T]>>>, Ref<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn rchunks_exact(self, width: usize) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Views<k, Ref<k, [T]>>>, Ref<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))
}

impl<k: Lifetime, T: ?Discard> RefMut<k, [T]> {
    pub fn chunks_mut(self, width: usize) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, ViewsMut<k, RefMut<k, [T]>>>, RefMut<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn rchunks_mut(self, width: usize) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, ViewsMut<k, RefMut<k, [T]>>>, RefMut<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn chunks_exact_mut(self, width: usize) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, ViewsMut<k, RefMut<k, [T]>>>, RefMut<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))

    pub fn rchunks_exact_mut(self, width: usize) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, ViewsMut<k, RefMut<k, [T]>>>, RefMut<k, [T]>>,
    )
        needs(@(0 < width))
        gives(@(model!(it).source.done === false))
}
```

## Predicate splits

The predicate receives a borrowed element and needs only the unit
permission. The existing `Predicate<T>` trait requires discardable
elements. A true result separates two groups. Ordinary splits omit
separators and preserve empty groups, including those at both ends.
Reverse splits search from the back. Inclusive splits keep a separator
at the end of the preceding group and omit the final empty group.
On empty input an ordinary split yields one empty group and an inclusive
split yields none.

A count of zero yields no groups. A count of one yields the remaining
slice without testing it. Larger counts limit the number of groups,
including the unsplit remainder. Mutable groups are disjoint. Writing
a group never writes an excluded separator.

```
impl<k: Lifetime, T> Ref<k, [T]> {
    pub fn split<F: Predicate<T, Needs = ()>>(self, predicate: F) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Groups<k, Ref<k, [T]>, F>>, Ref<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn rsplit<F: Predicate<T, Needs = ()>>(self, predicate: F) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Groups<k, Ref<k, [T]>, F>>, Ref<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn split_inclusive<F: Predicate<T, Needs = ()>>(self, predicate: F) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Groups<k, Ref<k, [T]>, F>>, Ref<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn splitn<F: Predicate<T, Needs = ()>>(self, count: usize, predicate: F) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Groups<k, Ref<k, [T]>, F>>, Ref<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn rsplitn<F: Predicate<T, Needs = ()>>(self, count: usize, predicate: F) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Groups<k, Ref<k, [T]>, F>>, Ref<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))
}

impl<k: Lifetime, T> RefMut<k, [T]> {
    pub fn split_mut<F: Predicate<T, Needs = ()>>(self, predicate: F) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, Groups<k, RefMut<k, [T]>, F>>, RefMut<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn rsplit_mut<F: Predicate<T, Needs = ()>>(self, predicate: F) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, Groups<k, RefMut<k, [T]>, F>>, RefMut<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn split_inclusive_mut<F: Predicate<T, Needs = ()>>(self, predicate: F) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, Groups<k, RefMut<k, [T]>, F>>, RefMut<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn splitn_mut<F: Predicate<T, Needs = ()>>(self, count: usize, predicate: F) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, Groups<k, RefMut<k, [T]>, F>>, RefMut<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))

    pub fn rsplitn_mut<F: Predicate<T, Needs = ()>>(self, count: usize, predicate: F) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, Groups<k, RefMut<k, [T]>, F>>, RefMut<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))
}
```

## Taking from either end

Keep the remaining view in a mutable `Option` initialized to `Some(r)`.
The slot makes it possible to move out an exclusive handle before
partitioning it. A successful operation returns the requested handle
and replaces the slot with the other side, even when that side is empty.
For `prefix = true` take `[..mid]`. For `false` take `[mid..]`.
A missing handle, an out-of-range cut or a request for an element of an
empty view returns `None` and leaves the slot unchanged.

```
pub fn split_off<k: Lifetime, T: ?Discard>(
    slot: &mut Option<Ref<k, [T]>>,
    mid: usize,
    prefix: bool,
) -> Option<Ref<k, [T]>>
    needs(&Alive<k>)

pub fn split_off_mut<k: Lifetime, T: ?Discard>(
    slot: &mut Option<RefMut<k, [T]>>,
    mid: usize,
    prefix: bool,
) -> Option<RefMut<k, [T]>>
    needs(&Alive<k>)

pub fn split_off_first<k: Lifetime, T: ?Discard>(slot: &mut Option<Ref<k, [T]>>) -> Option<
    Ref<k, T>,
>
    needs(&Alive<k>)

pub fn split_off_first_mut<k: Lifetime, T: ?Discard>(slot: &mut Option<RefMut<k, [T]>>) -> Option<
    RefMut<k, T>,
>
    needs(&Alive<k>)

pub fn split_off_last<k: Lifetime, T: ?Discard>(slot: &mut Option<Ref<k, [T]>>) -> Option<Ref<k, T>>
    needs(&Alive<k>)

pub fn split_off_last_mut<k: Lifetime, T: ?Discard>(slot: &mut Option<RefMut<k, [T]>>) -> Option<
    RefMut<k, T>,
>
    needs(&Alive<k>)
```

## Adjacent groups

An adjacent predicate takes two borrowed elements. A false result
starts the next group at the second element. Groups are nonempty.
The exclusive version compares before separating the next group.
Neither version requires element copies.

```
pub trait Adjacent<T: ?Discard> {
    fn test_pair(&mut self, left: &T, right: &T) -> bool;
}

impl<k: Lifetime, T: ?Discard> Ref<k, [T]> {
    pub fn chunk_by<F: Adjacent<T>>(self, predicate: F) -> (
        it: Iter<Scoped<k, Ref<k, [T]>, Runs<k, Ref<k, [T]>, F>>, Ref<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))
}

impl<k: Lifetime, T: ?Discard> RefMut<k, [T]> {
    pub fn chunk_by_mut<F: Adjacent<T>>(self, predicate: F) -> (
        it: Iter<Scoped<k, RefMut<k, [T]>, Runs<k, RefMut<k, [T]>, F>>, RefMut<k, [T]>>,
    )
        gives(@(model!(it).source.done === false))
}
```

## Exact remainders

For exact chunk iterators the remainder is the short suffix or, for
reverse chunks, the short prefix. This includes an empty slice when
the width divides the length. It is independent of how many full groups
have been yielded. Shared access can be repeated. Exclusive access
consumes the cursor. These methods return `None` on other cursor modes.

```
impl<k: Lifetime, T: ?Discard> Iter<Scoped<k, Ref<k, [T]>, Views<k, Ref<k, [T]>>>, Ref<k, [T]>> {
    pub fn remainder(&self) -> Option<Ref<k, [T]>> needs(&Alive<k>)
}

impl<k: Lifetime, T: ?Discard> Iter<
    Scoped<k, RefMut<k, [T]>, ViewsMut<k, RefMut<k, [T]>>>,
    RefMut<k, [T]>,
> {
    pub fn into_remainder(self) -> Option<RefMut<k, [T]>> needs(&Alive<k>)
}
```

## Proposed fixed-size loans (RFC 0103)

r[types.slice.array-loan]
The following accessors in `std::slice` borrow the whole input place as
an array. The width is a const argument. The caller proves the length
before either loan begins.

```proverb
pub fn as_array<T: ?Discard, const N: usize>(s: &[T]) -> (a: &[T; N])
    needs(@(s.len() === N))
    gives(@(a[..] === s))

pub fn as_mut_array<T: ?Discard, const N: usize>(s: &mut [T]) -> (a: &mut [T; N])
    needs(@(s.len() === N))
    gives(@(a[..] === s), @(final!(s) === final!(a)[..]))
```

The accessors preserve element snapshots, including any representation
detail hidden by the element model. The result has the input's origin,
extent and access mode. A range still produces a slice when an array is
expected. No implicit conversion participates in inference or trait lookup.

r[core.check.array-loan]
A fixed-size projection of a readable slice place carries the array width
and evidence that its current snapshot list has that length. Core checks
the width at the target word size and checks the evidence at this list.
The array snapshot pairs this list with the checked equality. The projection
never grants more access than the parent. For overlap checks it occupies
the parent place. Element projections use the same indices and any
enclosing range's offset. On release, the slice receives the final array
snapshot list, including after whole-array assignment. Restore any
enclosing range with the usual splice. Erasure drops the evidence and
preserves the location. A zero width requires no element access.

## Proposed array views (RFC 0106)

r[core.check.array-slice]
The arguments `&p as [T]` and `&mut p as [T]` lend an array as a slice, to
a parameter of type `&[T]` or `&mut [T]`. `p` is a whole place of type
`[T; n]`, where `n` is a literal that fits `usize` or a `usize` const
parameter. The argument's term is the slice snapshot of the element list of
`p`'s content, with the proof that `n` fits `usize`; the program gives no
proof. In every other respect the argument is `&p` or `&mut p`: it uses the
place `p`, for overlap and against holds. After a call, or the release of
an accessor call, that took `&mut p as [T]`, `p`'s content is a fresh
variable `v : Snap [T; n]`, and the argument's final content is the slice
snapshot of the element list of `v`. This is an argument and not a place:
it cannot be held, yielded by an accessor, moved, copied, assigned,
measured with `len` or projected from.

Elaboration writes it for `a[..]` on an array where that is an argument. A
name bound by `let v = &mut a[..]` or `let v = &a[..]` is a hold of `a`,
and is converted where it is an argument. The length of either is `n`, and
an element or range of either is that of `a`. A slice an accessor yields
stays a range. A range with a written bound stays a range, also where it
covers the array. In logic, `a[..]` is the slice snapshot of the element
list of `a`.
