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
types and for types with `#[repr(C)]` and otherwise follow the implementation's layout.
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
memory cannot be retyped except by `mem.recast` and `coerce.inner`,
though it may be viewed at another type (`transmute.view`).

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

## Values and bytes

r[bytes.class]
Three classes say how a type's values relate to its bytes in memory. They are
declared in `foundation::mem` and have the names of Rust's `zerocopy`:

| Class | Promise |
|---|---|
| `IntoBytes` | every byte of every value is data |
| `TryFromBytes` | it is known which runs of bytes are a value |
| `FromBytes` | every run of bytes as long as the type is a value; it includes `TryFromBytes` |

The integers, `f32`, `f64` and `()` have all three. `bool` and `char` have `IntoBytes`
and `TryFromBytes`. `[T; N]` and `[T]` have those that `T` has, and `str` has
`IntoBytes` and `TryFromBytes`. No other type has one unless its declaration derives it.
A type of vectors that a later rule adds, such as four `f32` in one register, has all
three.

`Self` of the three classes may be `[T]`, `str` or an unsized struct (`layout.repr.transparent`). So may a
type argument, in a function, method or law that RFC 0111 declares, for a parameter that has one of the three as a bound, for the parameter of
`fits`, `value_size`, `layout_align` and `layout_fits`, and for both types of the four functions of
`coerce.match`, of `coerce_ref` and of `coerce_mut`, whose trait `Coerce` unsized types have too. This is one more exception to `types.static`, beside `Merged` (`perm.merged`). A
function that takes or gives such a parameter by value is called with sized types only (P0263).
Any other declaration's type parameter stands for a sized type, also with one of the three as a bound. So
in its body `fits` and `value_size` are those of a sized type:

```
fn raw<T: IntoBytes>(x: &T) -> (b: &[u8]) gives(@(b.len() === layout_size<T>())) { x.view() }     // accept
let b = &raw<str>(name);                                                      // reject: P0263
```

r[bytes.class.derive]
The three are derived by the compiler, as `Copy` is (`types.class.derive.compiler`),
and not through a shape, so `gen.derive.shape.no-mut` does not concern them:
an implementation that a program writes is an error (P0223), and the derive is an
error (P0297) unless

- the type is a struct or an enum with a fixed layout, or a struct with `align(N)`
  alone and at most one field with bytes, which is then at offset 0;
- every field has the class, also one with no bytes. For a field whose type
  mentions a type parameter, this follows from the parameter's bounds, as it
  must for `Copy`;
- the fields of every variant's payload count as an enum's fields here;
- there is no logical field but proofs of a struct, so no permission, and no `Phantom`
  one but `()`; the type is not `!Discard`, and it does not implement `Drop`;
- for `TryFromBytes`, each proof field has a run-time test, `#[check(c)]`;
- for `FromBytes`, it is a struct with no proof;
- for `IntoBytes`, it is not an enum with a payload, and there is no byte
  between or after the fields that belongs to none of them. Where the type of a
  field, or an `align`, mentions a type parameter or a const parameter, this must
  hold for every argument: the struct has no `align`, and all its fields with
  bytes have one and the same type.

`FromBytes` gives `TryFromBytes` too, and a declaration may name both.

In `#[check(c)]` before a proof field `h: @(P)`, `c` is an expression of type `bool` over
the fields with bytes, in which each is a shared place. It needs no permission. The
derive proves `c <==> P` for all values of the fields, as a hole does with what `c`
gives, and is an error (P0297) where it can't. The proof fields are taken in their order: `c`, `P` and
the proof of `c <==> P` may use the ones before as facts, and a test runs only where all tests
before it hold. In `valid` too, each proposition is asked for where those before it hold. `#[check(..)]` anywhere else is an error
(P0297). A proof does not count as a field that must have the class. So a type that keeps
a fact about its fields can come out of bytes, and the fact is proved or tested each time:

```
#[repr(C)]
#[derive(Copy, TryFromBytes, IntoBytes)]
struct Span { lo: u32, hi: u32, #[check(lo <= hi)] h: @(lo <= hi) }     // accept

#[repr(C)]
#[derive(TryFromBytes)]
struct Wrong { lo: u32, hi: u32, #[check(lo < hi)] h: @(lo <= hi) }     // reject: 3 and 3
```

A union has none of the classes, since its tag is logical. Nor has a pointer or a
function pointer, or a type that holds one: an integer never becomes a pointer
(`types.ptr`), and a pointer's address is no part of its bytes in a proof.

A derive is part of the type's interface. It lets code that cannot see the
type's fields make a value of it. That is why a field with no bytes counts: if
`pub struct Token { seal: () }` is made only by the functions of its module, a
type that holds one is not made from bytes. A proof field needs no such care, since what it
says is true of every value that is made. A logical parameter that no field
mentions is not checked: whoever derives `FromBytes` for
`struct Tag<k: Lifetime> { id: u32 }` lets every module make a `Tag<k>` for any
`k`.

```
#[repr(C)]
#[derive(Copy, FromBytes, IntoBytes)]
struct Header { kind: [u8; 2], len: [u8; 2], id: u32 }   // accept

#[repr(C)]
#[derive(IntoBytes)]
struct Gap { a: u8, b: u32 }                             // reject: 3 bytes after `a`

#[derive(FromBytes)]
struct Free { a: u8 }                                    // reject: no `repr`

#[repr(C, align(64))]
#[derive(IntoBytes)]
struct Line<T: IntoBytes> { a: T }                       // reject: `Line<u8>` would have 63 bytes after `a`
```

r[bytes.value]
Each class has logical members, which are fixed by the type:

```
trait IntoBytes {
    logic fn bytes(x: Snap<Self>) -> List<Snap<u8>>;                // the first byte first
}
trait TryFromBytes {
    logic fn valid(b: List<Snap<u8>>) -> Prop;                      // `b` is a value
    logic fn reads(b: List<Snap<u8>>, x: Snap<Self>) -> Prop;       // `b` is the value `x`
    fn check(b: &[u8]) -> (ok: bool)                                // tests `valid` at run time
        gives(@(layout_fits<Self>() ==> (ok <==> Self::valid(<[u8] as IntoBytes>::bytes(snap!(b))))));
}
trait FromBytes: TryFromBytes {
    logic fn any(b: List<Snap<u8>>, n: @(fits<Self>(len(b)))) -> @(Self::valid(b));
}
logic fn fits<T>(n: Nat) -> Prop;                 // `n` bytes say which value of `T` they are, if any
logic fn value_size<T>(x: Snap<T>) -> Nat;        // the number of bytes of `x`
```

| Type `T` | `fits<T>(n)` | `value_size<T>(x)` |
|---|---|---|
| a sized type | `n === layout_size<T>()` | `layout_size<T>()` |
| `[U]` | `0 < layout_size<U>() && n % layout_size<U>() === 0 && n / layout_size<U>() <= usize::MAX` | `len(x) * layout_size<U>()` |
| `str` | `n <= usize::MAX` | the length of `x` |
| an unsized struct (`layout.repr.transparent`) | as for its unsized field | as for that field |

The two are functions of `foundation::mem`. They are evaluated to what the table says
as soon as it is known which row holds, as `layout_size` is evaluated for a known type
(`mach.value.size`). `layout_align<[U]>()` is that of `U`, and `layout_align<str>()` is 1.

For a slice whose elements have no bytes, no bytes say how many there are, so none are a value of
it: `fits` is false. A list in a proof may be longer than any slice, hence the bound on the length.
`fits<[U]>(value_size<[U]>(x))` is evaluated to `0 < layout_size<U>()`, since the length of an `x` is a
`usize`, and `fits<str>(value_size<str>(x))` to true. For an unsized struct both are as for its field.

`valid(b)` and `reads(b, x)` hold only if `fits<T>(len(b))` does, and then:

| Type | `valid(b)` | `reads(b, x)` |
|---|---|---|
| an integer | always | `b` is `bytes(x)`: the bytes from which `from_ne_bytes` gives `x` (`ops.int.bytes`) |
| `f32`, `f64` | always | `b` is `bytes(x)`: the bytes of the integer `x.to_bits()` |
| `bool` | `b` is the byte 0 or 1 | that byte is 1 where `x` is `true` and 0 where it is `false` |
| `char` | `b` is the bytes of a `u32` that is a Unicode scalar value | that number is `x`'s |
| `()` | always | always |
| `[T; N]`, `[T]` | the bytes of each element are valid | each element of `x` is read from its bytes, and there are no others |
| `str` | `utf8` holds of `b` (`text.str.valid`) | `b` is `bytes(x)`: the bytes of the text |
| a struct | the bytes of each field that is no proof, at its offset, are valid, and the proposition of each proof field holds of the values that they are read as | each field of `x` that is no proof is read from its bytes |
| an enum | its first bytes are a variant's tag, and the bytes of that variant's payload are valid | `x` is that variant, and its payload is read from its bytes |

Bytes that belong to no field may be anything. A variant's payload is read as a
struct of its fields.

A field without bytes counts too, and its bytes are the empty list. They need not be a value of its
type, since that type may have a proof that never holds:

```
#[repr(C)]
#[derive(TryFromBytes)]
struct Guard { #[check(false)] h: @(1 === 2) }          // no bytes, and no value

#[repr(C)]
#[derive(TryFromBytes)]
struct Outer { b: u8, guard: Guard }                    // no bytes are an `Outer`
```

For every type with the class, `valid(b)` holds exactly if some `x` has `reads(b, x)`, given
`layout_fits<T>()` (below). A derive proves this from the same fact about each field, as part of
what it generates, and no program names it. With `reads_one` there is then exactly one such `x`.

`bytes(x)` is, for an integer, the list of the bytes that `to_ne_bytes` gives;
for a float, that of its bits; for a `bool`, the byte 0 or 1; for a `char`, that
of its number as a `u32`; for an enum, that of its tag as the integer type of
its `repr`; for text, its bytes; and for an array, a slice or a struct, those of its
elements or fields, one after another. With `TryFromBytes`, and where `fits` holds of its length, it is the one list from which `x` is read.

A type whose own size is over the limit of `mach.value.size` has a layout with
no bytes in a proof. For it `bytes(x)` is the empty list, and `valid(b)` and
`reads(b, x)` say only that `b` is empty. The same holds for a variant's payload
whose size as a struct is over it. No program has a place of such a type.

`part(b, i, n)` of `foundation::mem` is the `n` entries of `b` from entry `i`.
The table above is written with it: the bytes of a field at offset `o` are
`part(b, o, layout_size<T>())`, those of element `i` of an array are
`part(b, i * layout_size<T>(), layout_size<T>())`. The unsized last field of a struct has all of
`b`, since no other field of that struct has bytes.

`unfold!` opens `bytes`, `valid` and `reads` to what the table says, in terms of
the members of the parts, wherever the fields of the type are visible, and so
everywhere for a type that has none. A hole and `compute` do not open them. The
laws are functions of `foundation::mem`:

```
logic fn bytes_len<T: IntoBytes>(x: Snap<T>) -> @(len(T::bytes(x)) === value_size<T>(x));
logic fn reads_bytes<T: IntoBytes + TryFromBytes>(x: Snap<T>, f: @(fits<T>(value_size<T>(x)))) -> @(T::reads(T::bytes(x), x));
logic fn bytes_read<T: IntoBytes + TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x)))
    -> @(T::bytes(x) === b);
logic fn reads_valid<T: TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, r: @(T::reads(b, x))) -> @(T::valid(b));
logic fn reads_one<T: TryFromBytes>(b: List<Snap<u8>>, x: Snap<T>, y: Snap<T>,
    p: @(T::reads(b, x)), q: @(T::reads(b, y)), f: @(layout_fits<T>())) -> @(x === y);
logic fn array_part<T: IntoBytes, const N: usize>(x: Snap<[T; N]>, i: Nat, h: @(i < N), f: @(layout_fits<[T; N]>()))
    -> @(part(<[T; N] as IntoBytes>::bytes(x), i * layout_size<T>(), layout_size<T>()) === T::bytes(x[i]));
logic fn slice_part<T: IntoBytes>(x: Snap<[T]>, i: Nat, h: @(i < len(x)))
    -> @(part(<[T] as IntoBytes>::bytes(x), i * layout_size<T>(), layout_size<T>()) === T::bytes(x[i]));
logic fn there_and_back<A: IntoBytes + TryFromBytes, B: IntoBytes + TryFromBytes>(x: Snap<A>, y: Snap<B>, z: Snap<A>,
    r: @(B::reads(A::bytes(x), y)), q: @(A::reads(B::bytes(y), z)), f: @(layout_fits<A>())) -> @(z === x);
```

A struct `S` that derives `TryFromBytes` also has the law that its parts make it, an
associated logic fn visible where all its fields are. It has a parameter for the bytes of
each field that is no proof, also of one that has none, in their order, and for each proof field:

```
// for `struct Msg { kind: Kind, urgent: bool, len: u16, id: u32 }`
logic fn Msg::valid_parts(b: List<Snap<u8>>, n: @(fits<Msg>(len(b))),           // `len(b) === 8`
    kind: @(Kind::valid(part(b, 0, 1))), urgent: @(bool::valid(part(b, 1, 1))),
    len: @(u16::valid(part(b, 2, 2))), id: @(u32::valid(part(b, 4, 4)))) -> @(Msg::valid(b));
```

A proof field `h: @(P)` has a parameter that is a function from the values of the fields, the
proofs that each is read from its bytes and the proof fields before `h` to a proof of `P`. An
unsized struct has the law too:

```
// for `#[repr(transparent)] struct Path { text: str }`
logic fn Path::valid_parts(b: List<Snap<u8>>, n: @(fits<Path>(len(b))), text: @(str::valid(b))) -> @(Path::valid(b));
```

`layout_fits<T>()` is the proposition that the size of `T`, of every type that
is a part of it, and of every variant's payload in it, taken as a struct, is
within the limit of `mach.value.size`. It is computed as the size is, so it is
known for a type without parameters, and generic code that needs it asks for it.
Without it two values of a type over the limit, which both have no bytes, would
be equal.

Each integer type also has a law that says which number its bytes are, with the
sum of `ops.int.bytes` for the target's byte order. For `u32` and a little-endian
target:

```
logic fn u32::sum_of_bytes(b: Snap<[u8; 4]>, x: Snap<u32>, r: @(u32::reads(<[u8; 4] as IntoBytes>::bytes(b), x)))
    -> @(u32::model(x) === u8::model(b[0]) + 256 * u8::model(b[1])
                           + 65536 * u8::model(b[2]) + 16777216 * u8::model(b[3]));
```

These are facts about snapshots, which keep every bit of a float, and not
about models, in which two NaNs are the same.

r[bytes.order]
A proof knows the target's byte order, as it knows the pointer width
(`types.target.proofs`). That the bytes `[1, 0, 0, 0]` are the `u32` 1 is
provable in a build for a little-endian target, and not in one for a big-endian
target. A proof or cached artifact that used it is reused only for targets with
the same order. A hole opens no definition, so the proof names the law:

```
let b = [1u8, 0u8, 0u8, 0u8];
let n: u32 = b.transmute();
let sum = u32::sum_of_bytes(snap!(b), snap!(n), _);     // n is b[0] + 256 * b[1] + ..
prove!(n === 1);                                        // accept on x86-64, reject on s390x
```

## Pointers and owned memory

r[ptr.tag]
A pointer to aligned memory has low bits that are 0, and on many targets high ones too.
`Tagged<T, MASK>` of `foundation::mem` keeps a number in the bits that `MASK` has. It has the size
and the alignment of a pointer, is `Copy`, and grants nothing, as `Ptr<T>` does:

```
impl<T: ?Discard, const MASK: usize> Tagged<T, MASK> {
    fn new(p: Option<Ptr<T>>, tag: usize) -> (t: Self)
        needs(@(clear<MASK>(p.addr())), @(inside<MASK>(tag)))
        gives(@(t.ptr() === p), @(t.tag() === tag));
    fn get(self) -> (p: Option<Ptr<T>>, tag: usize)
        gives(@(p === self.ptr()), @(tag === self.tag()), @(inside<MASK>(tag)));
    logic fn ptr(self) -> Option<Ptr<T>>;
    logic fn tag(self) -> usize;
}
```

`clear<MASK>(n)` says that the number `n` has no bit of `MASK`, and `inside<MASK>(n)` that it has no
other. For the two usual kinds of mask they are evaluated to arithmetic, with `W` the number of bits
of a `usize`:

| `MASK` | `clear<MASK>(n)` | `inside<MASK>(n)` |
|---|---|---|
| the low `k` bits, `pow2(k) - 1` | `n % pow2(k) === 0` | `n < pow2(k)` |
| the bits from `k` up, `pow2(W) - pow2(k)` | `n % pow2(W) < pow2(k)` | `n % pow2(k) === 0 && n < pow2(W)` |

`addr` is that of `mem.addr`, which is 0 for `None`. A `Grants<T, a, n, f>` with `0 < n` gives
`p.addr() % layout_align<T>() === 0` for its pointer (`Grants::aligned`). No rule says how many bits
an address has, so a program tests high ones with `Ptr::address`, and has another way for a target
where the test fails.
`get` gives back the pointer that went in, with its provenance, so what the pointer may be used for
does not change. It is `Send` where `Ptr<T>` is. An atomic step (`mach.atomic`) may be on a
`Tagged`, as on a `Ptr<T>`.

`Ptr::address(self) -> (n: usize)` gives `n === self.addr()` at run time, for a hash or a
comparison. No function makes a pointer from a number (`types.ptr`).

r[mem.recast]
Memory that a program owns changes its type together with what is in it, in place. `recast`
is a function of `std::heap`. It takes all the cells that a run of bytes was cut into
(`Bytes::into_grants`), with the `Spent` that remembers how, so that the run can be given
back afterwards. The first `k` cells are full, as in a `Vec`:

```
fn recast<A: IntoBytes, B: TryFromBytes, a: Loc, z: Nat, n: Nat>(
    p: Ptr<A>, g: Grants<A, a, n, FULL>, rest: Spent<a, z>, k: Nat, m: Nat, j: Nat,
) -> (q: Ptr<B>, h: Grants<B, a, m, FULL>, next: Spent<a, z>)
    needs(@(p.loc() === a), @(rest.size() === layout_size<A>() && rest.count() === n),
          @(0 < layout_size<A>() && 0 < layout_size<B>()),
          @(n * layout_size<A>() === m * layout_size<B>()), @(k * layout_size<A>() === j * layout_size<B>()),
          @(layout_align<B>() <= rest.align()),
          @(filled(g.slots(), k)), @(<[B]>::valid(<[A]>::bytes(values(g.slots(), k)))))
    gives(@(q.loc() === a), @(filled(h.slots(), j)),
          @(<[B]>::reads(<[A]>::bytes(values(g.slots(), k)), values(h.slots(), j))),
          @(next.size() === layout_size<B>() && next.count() === m),
          @(next.align() === rest.align() && next.block_align() === rest.block_align()));
```

`filled(s, k)` says that `k` is at most the number of cells and at most `usize::MAX`, and that exactly
the first `k` are full. `values(s, k)` is what they hold, as a `Snap` of a slice, and takes the proof of
`filled` as an argument that is left out above. The whole permission is asked for, since a
cell has one type for all who may read it: what is shared is viewed (`transmute.view`), not
recast. It is a step of the machine that no instruction stands for: it has the effect of a
`take` of every full cell, `transmute` of the values and an `init` of the new cells. The methods
of std's owners are built on it, as those of any other container can be:

| Function | Asks for |
|---|---|
| `Box<A, L>::recast<B>(self) -> Box<B, L>` | one size above 0, one alignment, valid bytes |
| `Vec<A, L>::recast<B>(self) -> Result<Vec<B, L>, Self>` | elements with bytes on both sides, one alignment, a number of bytes `n` in the elements that the size of `B` divides, and `fits<[B]>(n) ==> <[B]>::valid(..)` of these bytes. `Err` gives the argument back, where the size of `B` does not divide that of the whole buffer |

The bound on the length in `fits` is no condition for the caller: std proves it from the size of the
buffer, which is one block of memory.

The alignments are equal there, and not only enough, because the allocator is told on release
what it was told before.
