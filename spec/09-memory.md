# 9. Memory

## Model

r[mem.model]
Memory is a set of allocation blocks. An address (`Addr`, opaque) is a block
and a byte offset within it. A pointer never leaves its block by
arithmetic. There are no casts between pointers and integers. `Addr::NULL`
is an address that no pointer has. Allocation assets and cell identities
are distinct from their placement at observable target addresses. Distinct
zero-sized cells, and old and new allocations after address reuse, may
have equal runtime addresses without equal logical identities. Pointer
comparison observes that placement; the model and backend must agree on
its address equivalence and order without exposing an integer cast or
using logical allocation order as physical address order.

r[mem.cell.identity]
A pointer's logical description also carries a cell identity: an opaque
origin and a slot or path within that origin. A pointer copy preserves it.
Distinct cells, including adjacent zero-sized cells, have distinct
identities even when their byte addresses are equal. Cell identity,
ownership and physical address are separate: neither address equality nor
a newly chosen identity grants authority to access a cell. Origins and
paths erase; they add no pointer word, payload byte or runtime counter.

r[mem.cell.origin]
A new logical storage region gets an opaque origin and its initial
ownership together, from a library permission step built over Create. One
origin identifies the region; slots and paths identify its cells. Each
creation is fresh over the entire execution, including repeated entries
and regions whose permissions have all been consumed. The step may create
new zero-sized slots but cannot authorize an existing cell or duplicate
authority over overlapping nonempty storage.

r[mem.layout]
`size_of<T>()` and `align_of<T>()` are constants fixed by the target
representation of `T`. They follow C's layout rules for admitted extern
types and otherwise follow the implementation's layout.
Cell `i` of type `T` from base `a` occupies the `size_of<T>()` bytes
starting at offset `i * size_of<T>()` from `a`.
Unit and empty runtime structs have size zero and alignment one
([types.zero-size](02-types.md)); an array of such values has no element
payload bytes. Its logical cells still have distinct slot identities.

r[mem.no-local-ptr]
There is no address-of operator on a local. A local is lent as a pointer
and a permission only through `with_cell`
([mem.lend](#lending-places-as-pointers)).

## Shares for memory

r[mem.deeds]
The memory module defines these permissions over one heap charter. The
stored value is state ([perm.state](08-permissions.md)).

Each cell and range permission also carries the logical origin and slot
or path of its cells. The address notation below suppresses these erased
indices; they are part of the full permission type, inferred from the
pointer or region view, and are checked even when addresses coincide.
Retyping returns a new view with its own explicit logical identity; its
permissions do not apply to a pointer retaining a different view.

| Permission | Meaning | State |
|---|---|---|
| `PointsTo<T>(a, frac)` | One initialized cell at `a` | `.value: Snap<T>` |
| `Uninit<T>(a)` | One uninitialized cell | none |
| `Range<T>(a, lo, hi, frac)` | Cells `lo..hi` from base `a`, initialized | `.values: Seq<Snap<T>>`, of length `hi - lo` |
| `UninitRange<T>(a, lo, hi)` | Cells `lo..hi`, uninitialized | none |
| `UninitCells<T>(a, s)` | The cells from base `a` whose indices are in the set `s`, uninitialized | none |

r[mem.frac]
A fraction of 1 allows writing. Any fraction allows reading. A share splits
into fractions that sum to it, and fractions for the same logical cell
rejoin. Two fractions for that cell agree on its value. Equal physical
addresses alone never permit rejoining or exchanging fractions. `halves` splits a share in two
and `whole` rejoins two halves; both are library steps over Split and
Join.

r[mem.class]
The five memory permissions are declared `!Discard`, for every `T`. An
empty range is discharged by `Range::discard_empty` or
`UninitRange::discard_empty`.

r[mem.class.param]
The element type of each memory permission and of `Ptr<T>`, and the type
parameters of the primitives in this chapter, are marked `?Discard`: memory
may hold values of any type.

r[mem.cell.owns]
An initialized cell holds what its stored value holds. A `PointsTo` or
`Range` is the right to reach cells; it does not contain the permissions of
the values in them. `init` moves a value's holdings into the cell with the
value, `take` moves them out with it, and `abandon` returns them as a
`Held`. Splitting a `PointsTo` into fractions leaves them in the cell,
reachable by `&` through any fraction.

```
init(p, v) # (slot);            // v owns a buffer; its Block is now in the cell at p
let (r1, r2) = halves(cell);    // two read fractions; the Block has not moved
let n = cell_ref(p).len() # (&r1);
let v = take(p) # (whole(r1, r2));   // the vector and its Block come back together
```

r[mem.vacate]
Cells that hold `Copy` values may be treated as empty without reading them.

```
logic fn vacate<T: Copy>(p: Ptr<T>, lo: Nat, hi: Nat)
    needs(Range<T>(p.addr, lo, hi, 1))
    gives(UninitRange<T>(p.addr, lo, hi))
```

`vacate` is not trusted. It is `abandon` applied to each cell: what a `Copy`
value held is nothing, and may be discarded.

r[mem.empty]
A range of zero cells may be created from nothing at any address, and an
empty range may be discarded. Such a range describes no memory and no
logical slots. A nonempty range of zero-sized cells is not an empty range:
it retains its origin, distinct slots and ownership obligations.

r[mem.retype]
Memory that holds nothing may change the type it is viewed at. `as_cells`
consumes an uninitialized byte range of `n * size_of<T>()` bytes and an
alignment proof and returns a typed region view plus authority for its
`n` uninitialized logical cells. The returned view fixes the identity of
the typed pointers used with those permissions. `as_bytes` consumes every
cell's authority in that view and returns the corresponding byte view and
byte range. These permission steps have no runtime effect; initialized
memory cannot be retyped.

For zero-sized `T`, `as_cells` creates a fresh logical region and its
ownership through `mem.cell.origin`; empty byte ownership alone cannot
select or authorize existing slots. `as_bytes` consumes that region's
slot authority even though it returns zero bytes. Repeated conversions
therefore never duplicate a live slot. For positive-sized `T`, the
consumed byte authority is required for the entire storage extent.

r[mem.cell.operations]
Offsetting a pointer advances its logical slot as well as its byte offset;
zero stride still advances the slot. A cast preserves provenance and
grants no new cell authority. Splitting and rejoining ranges preserve
origin, slot coverage and fractions. Retyping transfers authority between
views as `mem.retype` requires. Lending a place preserves its identity and
returns its authority before the loan ends. None of these operations may
turn equality of byte addresses into equality of distinct cell identities.

r[mem.abandon]
`abandon` gives up the value in a cell without reading it. It is a trusted
permission step with no run-time effect: the cell becomes uninitialized, and
what the stored value held is returned.

```
logic fn abandon<T: ?Discard>(p: Ptr<T>) -> (h: Held<T>)
    needs(cell: PointsTo<T>(p.addr, 1))
    gives(Uninit<T>(p.addr), @(describes(cell.value, h)))
```

It has the effect of `take` followed by `held`, without the read. No
destructor runs for the abandoned value.

## Allocation

r[mem.alloc.id]
`AllocId` is an opaque logical type. Each allocator has one value of it,
its identity. `SYS` is the identity of the system allocator.

r[mem.alloc.block]
`Block(by, a, n)` is the authority to return the `n` bytes at `a` to the
allocator `by`. It is linear. For `n > 0` it is one entry of that
allocator's record of what it has handed out; it comes only from that
allocator's allocation and is given up only to that allocator's `free`.
`Block(by, a, 0)` stands for "no allocation": it may be created from
nothing and discarded, and no `free` accepts it.

r[mem.alloc.ledger]
`Block` is a library permission, not a trusted one. An allocator's record
is an authoritative map from addresses to sizes. The allocator holds the
authoritative part; `Block(by, a, n)` is the fragment for the entry
`a -> n`. Fragments for the same address do not combine, so an entry has
one holder. An allocator adds and removes entries with the Update rule.

r[mem.alloc.guarantees]
It follows that memory cannot be returned to an allocator it did not come
from, cannot be returned twice, cannot be returned through a pointer into
its middle, and cannot be forgotten without an explicit `leak`.

r[mem.alloc.sys]
The entries of `SYS` are created and consumed by the trusted declarations
of the C allocation functions.

```
use "stdlib.h" {
    trusted "C17 aligned_alloc: size bytes aligned to align, or null"
    fn aligned_alloc(align: usize, size: usize) -> (r: Option<Ptr<u8>>)
        needs(@(size > 0 && is_pow2(align)))
        gives(Block(SYS, base(r), got(r, size)),
              UninitRange<u8>(base(r), 0, got(r, size)),
              @(r.is_some() ==> aligned(base(r), align)));

    trusted "C free: releases a block obtained from aligned_alloc"
    fn free(p: Ptr<u8>)
        needs(Block(SYS, p.addr, n), UninitRange<u8>(p.addr, 0, n), @(n > 0));
}

logic fn base(r: Option<Ptr<u8>>) -> Addr { match r { Some(p) => p.addr, None => Addr::NULL } }
logic fn got(r: Option<Ptr<u8>>, n: Nat) -> Nat { match r { Some(_) => n, None => 0 } }

#[derive(!Discard)]
struct Raw<by: AllocId> {                        // a successful allocation
    ptr: Ptr<u8>,
    size: usize,
    align: usize,
    block: Block(by, ptr.addr, size),
    bytes: UninitRange<u8>(ptr.addr, 0, size),
    aligned: @(aligned(ptr.addr, align)),
}
```

The declaration of `aligned_alloc` is the C17 one, under which a size or
alignment the implementation does not accept makes the call return null.
C11 as first published made such a call undefined, so a Proverb toolchain
requires a C library that conforms to C17 or later.

The imported functions have C's own signatures: what crosses the boundary
is a nullable pointer, and the permissions a successful call gives are
indexed by the result ([trust.conditional](11-trust-and-c.md)). `Raw` is
built on the Proverb side.

r[mem.alloc.trait]
An allocator is a value of a type that implements `Allocator`. The
trait is ordinary library code.

```
trait Allocator<by: AllocId> {
    fn alloc(&mut self, size: usize, align: usize) -> (r: Option<Raw<by>>)
        needs(@(size > 0 && is_pow2(align)))
        gives(@(match r { Some(m) => m.size === size && m.align === align, None => true }));

    fn free(&mut self, p: Ptr<u8>, size: usize)
        needs(Block(by, p.addr, size), UninitRange<u8>(p.addr, 0, size), @(size > 0));
}

struct System;                                     // zero-sized
impl Allocator<SYS> for System {
    fn alloc(&mut self, size: usize, align: usize) -> Option<Raw<SYS>> {
        let r # (block, bytes, aligned) = aligned_alloc(align, size);
        match r {
            Some(ptr) => Some(Raw { ptr, size, align, block, bytes, aligned: aligned(_) }),
            None => {
                Block::discard_none(block);                // Block(SYS, _, 0): no allocation
                UninitRange::discard_empty(bytes);
                None
            }
        }
    }
    fn free(&mut self, p: Ptr<u8>, size: usize) { free(p) }
}
```

r[mem.alloc.failure]
`alloc` returns `None` on failure. A function that takes an allocator
returns a `Result` when allocation fails. A type bound to the system
allocator may abort instead.

## Derived operations

r[mem.derived]
These are permission steps derived from Split and Join. They cost nothing at
run time.

```
split_at, join            // a range at an index, and back
split_first, split_last   // one cell off either end
append, prepend           // one cell onto either end
rebase, unbase            // between a block-relative and a pointer-relative range
absorb, cells_to_range    // a range into a set of cells; a set that is an interval into a range
```

## Trusted primitives

r[mem.trusted]
The trusted memory primitives are the two retyping steps of `mem.retype`,
`abandon`, the C allocation functions of `mem.alloc.sys`, and the following. Each has a
contract that is assumed.

```
fn init<T: ?Discard>(p: Ptr<T>, x: T)
    needs(Uninit<T>(p.addr))
    gives(filled: PointsTo<T>(p.addr, 1), @(filled.value === snap!(x)))
fn take<T: ?Discard>(p: Ptr<T>) -> (x: T)
    needs(cell: PointsTo<T>(p.addr, 1))
    gives(Uninit<T>(p.addr), @(snap!(x) === cell.value))

fn cell_ref<T: ?Discard>(p: Ptr<T>) -> (e: &T)
    needs(c: &PointsTo<T>(p.addr, f))
    gives(@(snap!(e) === c.value))
fn cell_mut<T: ?Discard>(p: Ptr<T>) -> (e: &mut T)
    needs(c: &mut PointsTo<T>(p.addr, 1))
    gives(@(snap!(e) === c.value), @(final!(c).value === snap!(final!(e))))

fn range_at<T: ?Discard>(p: Ptr<T>, i: usize) -> (e: &T)
    needs(r: &Range<T>(p.addr, lo, hi, f), @(lo <= i && i < hi))
    gives(@(snap!(e) === r.values[i - lo]))
fn range_at_mut<T: ?Discard>(p: Ptr<T>, i: usize) -> (e: &mut T)
    needs(r: &mut Range<T>(p.addr, lo, hi, 1), @(lo <= i && i < hi))
    gives(@(snap!(e) === r.values[i - lo]),
          @(final!(r).values === r.values.update(i - lo, snap!(final!(e)))))
fn range_slice, range_slice_mut             // the same, yielding &[T] and &mut [T]

fn move_range<T: ?Discard>(src: Ptr<T>, dst: Ptr<T>, n: usize)
    needs(from: Range<T>(src.addr, 0, n, 1), to: UninitRange<T>(dst.addr, 0, n))
    gives(old: UninitRange<T>(src.addr, 0, n), moved: Range<T>(dst.addr, 0, n, 1),
          @(moved.values === from.values))

fn offset<T: ?Discard>(p: Ptr<T>, i: usize) -> Ptr<T>          // i cells on, within the block
fn cast<T: ?Discard, U: ?Discard>(p: Ptr<T>) -> Ptr<U>                  // the same address
```

`lo`, `hi`, `f` and `n` are inferred generic parameters. `move_range` is
`memcpy`: Proverb has no move constructors, so a bitwise move is valid for
every type.

## Lending places as pointers

r[mem.lend]
`with_cell` lends a place as a pointer and its permission for the duration
of a closure.

```
fn with_cell<T: ?Discard, R: ?Discard>(x: &mut T, f: |p: Ptr<T>, c: Cell<T>(p.addr)| -> (R, Cell<T>(p.addr))) -> R
```

r[mem.lend.slice]
A corresponding `with_raw` lends a slice as a pointer and a range share.

## Inline storage

r[mem.inline]
Memory shares retain a cell's identity and address and cannot describe storage that moves
with its struct. Storage that is sometimes uninitialized and lives inside a
struct is a union ([types.union](02-types.md)): `union Slot<T> { Empty,
Full(T) }`. Its fill state is the logical tag, which moves with the value.
See `examples/array_vec.prvb`.

r[mem.inline.forget]
`forget_empty` ends the life of an array of unions all proved to be in a
payload-free variant. It compiles to nothing.

## Containers and allocators

r[mem.containers]
A container that allocates takes its allocator as an argument of each call
that may allocate or free. It does not store the allocator. Its type has
the allocator's identity as a logical parameter, so every call must be
given an allocator of that identity. It holds a `Block`, so it is declared
`!Discard`: it is ended by a method that takes the allocator. That method
requires the container to be empty; emptying it by letting elements go is
offered only where the element type is `Discard`.

```
#[derive(!Discard)]
struct VecIn<a: AllocId, T: ?Discard> {
    buf: Ptr<T>,
    len: usize,
    cap: usize,
    block: Block(a, buf.addr, cap * size_of<T>()),
    init:  Range<T>(buf.addr, 0, len, 1),
    spare: UninitRange<T>(buf.addr, len, cap),
}

impl<a: AllocId, T: ?Discard> VecIn<a, T> {
    fn push<A: Allocator<a>>(&mut self, alloc: &mut A, x: T) -> Result<(), T>
    fn deinit<A: Allocator<a>>(self, alloc: &mut A) needs(@(self.len == 0))
}
impl<a: AllocId, T> VecIn<a, T> {
    fn clear(&mut self) gives(@(final!(self).len == 0))
}
```

r[mem.containers.sys]
The everyday form of a container is a separate type that wraps the
allocator-taking form at the system allocator. Its methods take no
allocator and abort on allocation failure, and it implements `Drop`.

```
struct Vec<T> { inner: VecIn<SYS, T> }
impl<T: Model> Model for Vec<T> { type M = Seq<ModelOf<T>>; logic fn model(s: Snap<Vec<T>>) -> M { model_of(s.inner) } }

impl<T> Vec<T> {
    fn push(&mut self, x: T) { self.inner.push(&mut System, x).or_abort() }
}

impl<T> Drop for Vec<T> {
    fn drop(&mut self) { self.inner.clear(); self.inner.deinit(&mut System); }
}
```

r[mem.containers.release]
A value is returned to its allocator in one of two ways. Its `deinit` runs
at run time and drops what the value contains. Where the allocator's `free`
is itself a permission step, as a bump arena's is, the value may instead be
*released*: its `Held` is taken apart by a permission step that returns each
allocation, and no code runs. A type offers this by implementing
`Dissolve`. An allocator accepts any value for `deinit`; only release needs
`Dissolve`.

```
trait Dissolve<a: AllocId> {
    logic fn blocks(h: Snap<Self>) -> Nat;                 // how many allocations the value owns
    logic fn dissolve(h: Held<Self>, book: &mut Book<a>)
        gives(@(final!(book).outstanding() + blocks(h) === book.outstanding()));
}
```

Release runs no destructor for anything the value contains. A value that
contains something declared `!Discard` cannot be released.

See `examples/vec.prvb` and, for an allocator written in Proverb,
`design/allocators.md`.
