# Slice projections under an existing key

The following operations of [std::lifetime](../std/lifetime/api.prvb) use the
rules *Project* and *Split* ([`life.rules`](10-lifetimes.md#trusted-rules))
on slices.
The shared operations return None outside the slice. Otherwise the
reference carries the selected element or range's captured model.
A range requires ordered endpoints and may be empty. The exclusive
operations consume their input.
The first-element operation returns None for an empty slice. The cut
operation returns None if the cut exceeds the length. On success each
returns two disjoint references. The retaining variant
`split_first_or_empty_ref_mut` returns `Ok((head, tail))` on success and
`Err(empty)` on empty input. The empty branch ends its borrow before
moving the input back to the caller. All operations borrow the same
live capability as the input.

For a shared index the captured model is a list of element models.
A successful projection proves that the index is in bounds and the
returned reference captures the corresponding element model. The
equality holds for every proof of that bound. An absent result proves
that the index is at or beyond the captured length. Neither case
requires a copy of an element. Access to the referent still requires
the live capability for the original key.

For an ordered range, failure proves that the end exceeds the captured
length. Success proves that the end is in bounds and identifies the
entire result with the parent model from `start` up to but excluding
`end`. Thus an empty range at the end succeeds. The proof uses
[`project_view`](index.md) and requires no additional element bound.

```
pub fn project_index<k: Lifetime, T: ?Discard + Model>(parent: Ref<k, [T]>, i: usize) -> (
    out: Option<Ref<k, T>>,
)
    needs(&Alive<k>)
    gives(
        @(
            match out {
                Some(value) => i < length(parent)
                    && (forall |h: @(i < length(parent))| value === read_at(parent, i, h)),
                None => length(parent) <= i,
            }
        ),
    )

pub fn project_range<k: Lifetime, T: ?Discard>(parent: Ref<k, [T]>, start: usize, end: usize) -> (
    out: Option<Ref<k, [T]>>,
)
    needs(&Alive<k>, @(start <= end))
    gives(
        @(
            match out {
                None => length(parent) < end,
                Some(value) => end <= length(parent)
                    && drop_list<ModelOf<T>>(start, take_list<ModelOf<T>>(end, parent)) === value,
            }
        ),
    )

pub fn split_first_or_empty_ref_mut<k: Lifetime, T: ?Discard>(mut parent: RefMut<k, [T]>) -> Result<
    (RefMut<k, T>, RefMut<k, [T]>),
    RefMut<k, [T]>,
>
    needs(&Alive<k>)

pub fn split_first_ref_mut<k: Lifetime, T: ?Discard>(mut parent: RefMut<k, [T]>) -> Option<
    (RefMut<k, T>, RefMut<k, [T]>),
>
    needs(&Alive<k>)

pub fn split_at_ref_mut<k: Lifetime, T: ?Discard>(mut parent: RefMut<k, [T]>, mid: usize) -> Option<
    (RefMut<k, [T]>, RefMut<k, [T]>),
>
    needs(&Alive<k>)
```

Each operation is an ordinary function over
[`project_ref` and `split_mut`](10-lifetimes.md#selecting-a-part), with one
of four selectors: `At` for an element, `Span` for a range, `Uncons` for
the first element and the rest, and `Cut` for the two sides of an index.
Neither address equality nor model equality makes a reference.

A mutable handle's pointer snapshot identifies the referenced storage.
It supplies neither a proof of the current contents nor a live capability.
For slice references the runtime stores the data and length together so
the reference never depends on the temporary descriptor of a subrange.
