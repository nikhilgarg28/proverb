# 9. Memory

## Model

r[mem.model]
Memory is a set of allocation blocks. An address (`Addr`, opaque) is a block
and an offset within it. A pointer never leaves its block by arithmetic.
There are no casts between pointers and integers.

r[mem.no-local-ptr]
There is no address-of operator on a local. A local is lent as a pointer
and a permission only through `with_cell`
([mem.lend](#lending-places-as-pointers)).

## Tokens

r[mem.tokens]
The memory module defines these permissions over one heap resource. The
stored value is state ([perm.state](08-permissions.md)).

| Permission | Meaning | State |
|---|---|---|
| `PointsTo<T>(a, frac)` | One initialized cell at `a` | `.value: Snap<T>` |
| `Uninit<T>(a)` | One uninitialized cell | none |
| `Range<T>(a, lo, hi, frac)` | Cells `lo..hi` from base `a`, initialized | `.values: Seq<Snap<T>>`, of length `hi - lo` |
| `UninitRange<T>(a, lo, hi)` | Cells `lo..hi`, uninitialized | none |
| `Block(a, n)` | The allocation at `a`, of `n` cells | none |

r[mem.frac]
A fraction of 1 allows writing. Any fraction allows reading. A token splits
into fractions that sum to it, and fractions at one address rejoin. Two
fractions at one address agree on the value.

r[mem.block]
`Block` is linear. Freeing needs the block token and the whole block
uninitialized, so memory cannot be freed through a pointer into its middle,
and an allocation cannot be forgotten without an explicit `leak`.

r[mem.class]
`PointsTo<T>` and `Range<T>` are linear unless `T` is `Copy`. An empty range
is discharged by `Range::discard_empty`.

r[mem.empty]
A range of zero cells may be created from nothing at any address, and an
empty range may be discarded. Such a range describes no memory.

r[mem.block.authority]
A `Block` token is the authority to deallocate. `Block(a, n)` with `n > 0`
comes only from an allocation and is given up only to `free`. `Block(a, 0)`
may be created from nothing and discarded with `Block::discard_empty`; it
stands for "no allocation" and `free` does not accept it.

## Derived operations

r[mem.derived]
These are logic fns derived from Split and Join. They cost nothing at run
time.

```
split_at, join            // a range at an index, and back
split_first, split_last   // one cell off either end
append, prepend           // one cell onto either end
rebase, unbase            // between a block-relative and a pointer-relative range
```

r[mem.free-array]
`free_array(p, count)` is a library wrapper over `free` that takes the cell
count at run time. When the count is zero it discards the empty block and
the empty range and calls nothing; otherwise it calls `free`. A container
that has never allocated can call it unconditionally.

## Trusted primitives

r[mem.trusted]
The trusted memory primitives are the following. Each is a runtime
operation with a contract that is assumed.

```
fn alloc<T>() -> Option<RawCell<T>>                  // ptr, Block(.., 1), Uninit
fn alloc_array<T>(n: usize) -> Option<RawArray<T>>   // ptr, Block(.., n), UninitRange(0, n)
fn free<T, n: Nat>(p: Ptr<T>)
    needs(Block(p.addr, n), UninitRange<T>(p.addr, 0, n), @(n > 0))

fn init<T>(p: Ptr<T>, x: T)
    needs(Uninit<T>(p.addr))
    gives(filled: PointsTo<T>(p.addr, 1), @(filled.value === snap(x)))
fn take<T>(p: Ptr<T>) -> (x: T)
    needs(cell: PointsTo<T>(p.addr, 1))
    gives(Uninit<T>(p.addr), @(snap(x) === cell.value))

fn cell_ref<T>(p: Ptr<T>) -> (e: &T)     needs(&PointsTo<T>(p.addr, f))
fn cell_mut<T>(p: Ptr<T>) -> (e: &mut T)     needs(&mut PointsTo<T>(p.addr, 1))

fn range_at<T>(p: Ptr<T>, i: usize) -> (e: &T)
    needs(r: &Range<T>(p.addr, lo, hi, f), @(lo <= i && i < hi))
    gives(@(snap(e) === r.values[i - lo]))
fn range_at_mut<T>(p: Ptr<T>, i: usize) -> (e: &mut T)
    needs(r: &mut Range<T>(p.addr, lo, hi, 1), @(lo <= i && i < hi))
    gives(@(final(r).values === r.values.update(i - lo, snap(final(e)))))
fn range_slice, range_slice_mut             // the same, yielding &[T] and &mut [T]

fn move_range<T>(src: Ptr<T>, dst: Ptr<T>, n: usize)
    needs(from: Range<T>(src.addr, 0, n, 1), to: UninitRange<T>(dst.addr, 0, n))
    gives(old: UninitRange<T>(src.addr, 0, n), moved: Range<T>(dst.addr, 0, n, 1),
          @(moved.values === from.values))

fn offset<T>(p: Ptr<T>, i: usize) -> Ptr<T>          // within the block
```

`lo`, `hi`, `f` and `n` are inferred generic parameters. `move_range` is
`memcpy`: Proverb has no move constructors, so a bitwise move is valid for
every type.

r[mem.oom]
`alloc` and `alloc_array` return `None` on failure. Library types abort on
it in their plain methods and offer `try_` variants that return a `Result`.

## Lending places as pointers

r[mem.lend]
`with_cell` lends a place as a pointer and its permission for the duration
of a closure.

```
fn with_cell<T, R>(x: &mut T, f: |p: Ptr<T>, c: Cell<T>(p.addr)| -> (R, Cell<T>(p.addr))) -> R
```

r[mem.lend.slice]
A corresponding `with_raw` lends a slice as a pointer and a range token.

## Inline storage

r[mem.inline]
Memory tokens are keyed by address and cannot describe storage that moves
with its struct. Storage that is sometimes uninitialized and lives inside a
struct is a union ([types.union](02-types.md)): `union Slot<T> { Empty,
Full(T) }`. Its fill state is the logical tag, which moves with the value.
See `examples/array_vec.prvb`.

r[mem.inline.forget]
`forget_empty` ends the life of an array of unions all proved to be in a
payload-free variant. It compiles to nothing.

## What a library builds from this

*(informative)* `Box<T>` is a pointer with a full `PointsTo` and a `Block`.
`Vec<T>` is a pointer, two counts and three tokens; see `examples/vec.prvb`.
Neither needs anything beyond this chapter.
