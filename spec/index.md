# Indexing contracts in std::ops

These are the library signatures for [indexing](06-operations.md).
They use the existing assurance and [contract scope](04-functions.md)
rules. An element access through a type parameter bounded by
`Index<I>` selects `index`. An assignment or an exclusive borrow
through `IndexMut<I>` selects `index_mut`. The caller supplies the
same permissions and bound as for the named member.

For `T: ?Discard`, std implements both traits at `usize` for
`[T]` and [`[T; N]`](array.md). Both use `Output = T` and the unit
permission. The implementing methods borrow through the std-only place
expression `self.project_element(i)`. Core checks the projection against
the physical length. The implementation proves that this length equals
the length of the projected model. For an array it first takes the list
and its length proof from the array snapshot. The release proof then
uses the same list modification laws as a slice.

Runtime element brackets on arrays and slices select the same trait
members as generic brackets. Specialization requires the matching
`Index` implementation to use unit permission. To keep the loan
precise, elaboration checks the selected implementation's body. On the in-bounds path it
must borrow exactly the requested element of the receiver and return
that loan. Only erased proof work and a guard against an out-of-bounds
index may surround this projection. Core requires the physical bound
at the use site, including when supplied explicitly with `by`. The
borrow fixes the index at entry. Its release updates that cell of the
snapshot. Two returned element loans can use an in-scope proof that
their indices differ to discharge the usual separation obligation.

A range such as `&mut a[..]` yields a slice view. Logical indexing
observes the model using a natural number.

The associated `Needs` permission covers reading through the
receiver. The assurance defaults to `Proved`.

The observation `index_value(v, i, valid)` requires a proof that this
index is in bounds for this model. Even an empty container can implement
the observation without inventing an element. A returning accessor gives
the actual bound. Its later guarantee uses that proof to identify the
referent. At release, `index_mut` gives a fresh bound on the restored
receiver and identifies the value left in the cell.

For element indexing, every other valid index remains valid and
observes the same value after release. The implementation proves this
for every distinct index. The caller may choose which index to observe
after the loan ends. Overlapping ranges do not satisfy this law.

```
pub trait Index<I> {
    type Output: ?Discard;

    type Needs: ?Discard + Fungible;

    open logic fn in_bounds(v: ModelOf<Self>, i: ModelOf<I>) -> Prop;

    logic fn index_value(
        v: ModelOf<Self>,
        i: ModelOf<I>,
        valid: @(Self::in_bounds(v, i)),
    ) -> ModelOf<Self::Output>;

    fn index<A: Assurance = Proved>(&self, i: I) -> (r: &Self::Output)
        needs(&Self::Needs, &A::Token, bound: @(A::bound(Self::in_bounds(self, i))))
        gives(valid: @(Self::in_bounds(self, i)), @(r === Self::index_value(self, i, valid)));
}

pub trait IndexMut<I>: Index<I> {
    fn index_mut<A: Assurance = Proved>(&mut self, i: I) -> (r: &mut <Self as Index<I>>::Output)
        needs(&<Self as Index<I>>::Needs, &A::Token, bound: @(A::bound(Self::in_bounds(self, i))))
        gives(
            valid: @(Self::in_bounds(self, i)),
            @(r === Self::index_value(self, i, valid)),
            end: @(Self::in_bounds(final!(self), i)),
            @(final!(r) === Self::index_value(final!(self), i, end)),
            @(
                forall |j: ModelOf<I>|
                    Self::in_bounds(self, j) ==> !(j === i) ==> Self::in_bounds(final!(self), j)
            ),
            @(
                forall |j: ModelOf<I>|
                    !(j === i)
                        ==> forall |before: @(Self::in_bounds(self, j))|
                            forall |after: @(Self::in_bounds(final!(self), j))|
                                Self::index_value(final!(self), j, after)
                                    === Self::index_value(self, j, before)
            ),
        );
}
```

## Snapshot observations and updates

The following [logical functions](../std/logical.prvb) work on snapshots.
A model may discard information. For instance, two different stored values
can represent the same logical value. Keeping a cell unchanged is a statement
about its snapshot, and implies the corresponding statement about its model.

`snapshots<T>(snap!(s))` projects the list in a slice snapshot. The
projection, `length`, `read_at` and `modify` have their definitions checked
against Core. A valid `read_at` needs its own bound. `modify` applies `f`
at the selected position and leaves the list unchanged for an invalid
position. A replacement uses the constant function `|_old: T| x`.

`project(xs, f)` maps `f` over the list using Core list recursion.
For a slice, the element model applied to each snapshot gives the list
of models used by the indexing traits. `project_length` transports the
bound between those lists. `project_read` relates the two observations
at that position, even when distinct snapshots share a model.

`modified_length`, `restore_at`, `written` and `kept` are recursive Proverb proofs.
For an in-bounds index, `restore_at` proves that writing back the entry
snapshot preserves the entire list.
The caller supplies a bound for each observation. For `kept`, the caller
also proves that the observed index differs from the edited one.
The proofs apply to any logical element type, including `Snap<T>`.

```
pub logic fn length<T: Logical + Copy>(xs: List<T>) -> Nat;

pub logic fn read_at<T: Logical + Copy>(xs: List<T>, i: Nat, h: @(i < length(xs))) -> T;

pub logic fn modify<T: Logical + Copy>(xs: List<T>, i: Nat, f: T -> T) -> List<T>;

pub logic fn snapshots<T: ?Discard>(s: Snap<[T]>) -> List<Snap<T>>;

pub logic fn modified_length<T: Logical + Copy>(xs: List<T>, i: Nat, f: T -> T) -> @(
    length(modify(xs, i, f)) === length(xs)
);

pub logic fn restore_at<X: Logical + Copy>(xs: List<X>, i: Nat) -> @(
    forall |h: @(i < length(xs))| xs === modify(xs, i, |_q: X| read_at(xs, i, h))
);

pub logic fn written<T: Logical + Copy>(xs: List<T>, i: Nat, f: T -> T) -> @(
    forall |b: @(i < length(xs))|
        forall |a: @(i < length(modify(xs, i, f)))|
            read_at(modify(xs, i, f), i, a) === f(read_at(xs, i, b))
);

pub logic fn kept<T: Logical + Copy>(xs: List<T>, i: Nat, f: T -> T, j: Nat) -> @(
    !(j === i)
        ==> forall |b: @(j < length(xs))|
            forall |a: @(j < length(modify(xs, i, f)))|
                read_at(modify(xs, i, f), j, a) === read_at(xs, j, b)
);

pub logic fn modified_at<T: Logical + Copy>(
    xs: List<T>,
    i: Nat,
    x: T,
    j: Nat,
    a: @(j < length(modify(xs, i, |_old: T| x))),
    b: @(j < length(xs)),
) -> @(
    read_at(modify(xs, i, |_old: T| x), j, a)
        === if decide!(j === i) {
            x
        } else {
            read_at(xs, j, b)
        }
);

pub logic fn project<T: Logical + Copy, M: Logical + Copy>(xs: List<T>, f: T -> M) -> List<M>;

pub logic fn project_length<T: Logical + Copy, M: Logical + Copy>(xs: List<T>, f: T -> M) -> @(
    length(project(xs, f)) === length(xs)
);

pub logic fn project_read<T: Logical + Copy, M: Logical + Copy>(
    xs: List<T>,
    f: T -> M,
    i: Nat,
) -> @(
    forall |b: @(i < length(xs))|
        forall |a: @(i < length(project(xs, f)))|
            read_at(project(xs, f), i, a) === f(read_at(xs, i, b))
);
```

## Deciding a model bound

`std::slice::CheckIndex` exposes a checked decision for callers that
need an `Index` proof. For an array, its implementation compares the
index with the receiver length. The implementation proves both
outcomes using the array snapshot and the length of the projected list.
A successful test permits a call with the default `Proved` assurance.
After a mutable loan ends, the next test observes the restored array.
Only callers of the decision method need this additional trait.

```
pub trait CheckIndex: Index<usize> {
    fn check_index(&self, i: usize) -> (ok: bool)
        gives(@(ok <==> <Self as Index<usize>>::in_bounds(self, i)));
}
```

## Length of a projected range

The prelude defines take and drop recursively. These two wrappers use
the same definitions as range projection. The three length laws follow
by induction and composition under the stated bounds.
`project_view` shows that mapping elements to their models before
taking a bounded range gives the same list as mapping afterward.
Its proof distributes the map over take and then drop. The bound on
the drop follows from the length of the prefix.

```
pub logic fn take_list<T: Logical + Copy>(n: Nat, xs: List<T>) -> List<T>;

pub logic fn drop_list<T: Logical + Copy>(n: Nat, xs: List<T>) -> List<T>;

pub logic fn splice_list<T: Logical + Copy>(xs: List<T>, lo: Nat, hi: Nat, ys: List<T>) -> List<T>;

pub logic fn take_length<T: Logical + Copy>(xs: List<T>, n: Nat) -> @(
    n <= length(xs) ==> length(take_list(n, xs)) === n
);

pub logic fn drop_length<T: Logical + Copy>(xs: List<T>, n: Nat) -> @(
    n <= length(xs) ==> length(drop_list(n, xs)) + n === length(xs)
);

pub logic fn project_view<T: Logical + Copy, M: Logical + Copy>(
    xs: List<T>,
    f: T -> M,
    lo: Nat,
    hi: Nat,
    ordered: @(lo <= hi),
    bound: @(hi <= length(xs)),
) -> @(
    project(drop_list(lo, take_list(hi, xs)), f) === drop_list(lo, take_list(hi, project(xs, f)))
);

pub logic fn view_length<T: Logical + Copy>(
    xs: List<T>,
    lo: Nat,
    hi: Nat,
    ordered: @(lo <= hi),
    bound: @(hi <= length(xs)),
) -> @(length(drop_list(lo, take_list(hi, xs))) + lo === hi);
```

## Reading and rejoining a split

Taking a prefix keeps the original indices. Dropping a prefix shifts an
index by the cut. Both laws take the read proofs explicitly. Taking a
list's full length is the identity.

`join_at(a, x, b)` concatenates the left snapshots, one pivot and the
right snapshots, in that order. The split law recovers the input at
any valid pivot. Its explicit upper bound can be a saved length.

```
pub logic fn take_index<X: Logical + Copy>(xs: List<X>, i: Nat) -> @(
    forall |k: Nat|
        forall |h: @(k < length(take_list(i, xs)))|
            forall |b: @(k < length(xs))| read_at(take_list(i, xs), k, h) === read_at(xs, k, b)
);

pub logic fn drop_index<X: Logical + Copy>(xs: List<X>, i: Nat) -> @(
    forall |k: Nat|
        forall |h: @(k < length(drop_list(i, xs)))|
            forall |b: @(k + i < length(xs))|
                read_at(drop_list(i, xs), k, h) === read_at(xs, k + i, b)
);

pub logic fn join_at<X: Logical + Copy>(a: List<X>, x: X, b: List<X>) -> List<X>;

pub logic fn take_whole<X: Logical + Copy>(xs: List<X>) -> @(take_list(length(xs), xs) === xs);

pub logic fn join_at_split<X: Logical + Copy>(
    xs: List<X>,
    i: Nat,
    n: Nat,
    h: @(i < length(xs)),
    size: @(length(xs) === n),
) -> @(join_at(take_list(i, xs), read_at(xs, i, h), drop_list(i + 1, take_list(n, xs))) === xs);
```
