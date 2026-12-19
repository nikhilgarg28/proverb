# RFC 0082: A sequential machine model, Corps, and the Heap

- **Status:** proposed
- **Issue:** issues/machine-model.md
- **Supersedes:** none

## Summary

Memory stops being a list of trusted std functions. A small crate,
`foundation`, holds a model of the processor's memory (blocks of bytes, each
owned by one Corp), the operations that touch it, and one rule: a Corp may
hand out access to its own memory only with a proof, against that model,
that the access does what it claims. std's `Heap` becomes an ordinary
Corp with checked code. Its one cell permission is `Grant<T, a, f>`, and a
pointer is used only through `p.via(&g)` or `p.via_mut(&mut g)`.

This RFC covers the first slice only: sequential memory, up to and
including `Heap`, so that `Box` and `Vec` can be written on top. Byte views
and transmute are the second slice, and threads and atomics the third
(Implementation plan, below). It depends on RFC 0080 and on that RFC's
build renaming `Deed` to `Share`.

It replaces RFC 0061 (memory deeds), which is a draft and was never built.
It would retire chapter 9's trusted cell primitives `init`, `take`,
`cell_ref` and `cell_mut`, and its permissions `PointsTo` and `Uninit`
(listed under Interactions); the range primitives follow with the range
permission. Accepting it authorizes the
build in the order given below. Nothing has been built or run. The rules
are in a proposed chapter with paper litmus examples.

The decisions in this RFC were made by the owner between 2026-12-16 and
2026-12-18. `spikes/storage-protocols/` (draft PR #260) holds the Lean
spike they rest on, and its `MIGRATION.md` records them as L1 to L9.

## Motivation

Chapter 9 describes memory with permissions that std's trusted functions
create and consume:

```
fn init<T>(p: Ptr<T>, x: T) needs(Uninit<T>(p.addr)) gives(..PointsTo..)   // trusted
fn cell_ref<T>(p: Ptr<T>) -> (e: &T) needs(c: &PointsTo<T>(p.addr, f))       // trusted
```

Each of these is an assumption. They cannot be reused by an arena, a pool,
a memory-mapped device or a lock that hands out access to the memory it
guards: each such owner would need trusted functions of its own, or would
have to sit on top of the heap. And nothing connects these contracts to
what the generated code does to memory.

The spike shows a smaller trusted base that covers all of them. Write down
what the processor does to memory, once, in Lean. Let any library type
(a *Corp*) own blocks of that memory and describe them with its own
books. Accept a Corp's access only when it proves, against the model, that
its books allow it. Then `Heap` is one Corp among others, every access is
checked, and the trusted part is the model, a handful of operations and
one theorem.

## Design

### Three layers

| Layer | Knows |
|---|---|
| Core (compiler) | values, locals and statics, places and borrows of places, calls, logic; `Ptr` as an opaque word; a closed list of intrinsics |
| `foundation` crate | the machine model, in two layers (raw bytes, then typed memory); the memory operations; `Charter` and `Share` (moved here from std); `Corp`; `Place`/`PlaceMut`; `Ptr::via` |
| std | `Heap` and its `Grant`; the system allocator binding; `Box` and `Vec` later |

`foundation` depends only on Core, and std on `foundation`, the way Rust's
`core` sits under `std`. RFC 0080 puts `Charter` and `Deed` in `std::perm`;
this RFC moves them, with `Deed` renamed `Share`, into `foundation`, and
std re-exports them. Core names `foundation`'s items only by language item
(RFC 0018). Core gains no rule about heap memory.

### The machine model (`mach.model`)

The machine model has two layers. Layer 0 is the processor's memory and
knows only bytes. Layer 1, typed memory, adds what the language needs to
read those bytes as values. Everything above, Corps and the Heap included,
is stated over layer 1, and every step of layer 1 is a step of layer 0
(the Lean theorem `Step.lowers`).

**Layer 0: raw memory.** Memory is a set of blocks. A block has a size, an
alignment, whether it is live, and one abstract byte per offset. An
abstract byte is uninitialized, a data byte, or the `i`-th byte of a
pointer; the last is provenance, which LLVM's bytes carry too, not a type.
The operations are:

- `read(a, n, al)`: the `n` bytes at `a`;
- `write(a, bytes, al)`;
- `copy(src, dst, n)` (memcpy) and `move(src, dst, n)` (memmove);
- `write_bytes(dst, n, byte)` (memset);
- the environment's `birth(size, align)` and `retire(block)` (`env.birth`).

An operation faults when its block is dead or unborn, the range is out of
bounds, the address is not aligned to `al` (a number), or, for `copy`, the
ranges overlap. Layer 0 knows no types, no logical data and no Corps.

An address (`Addr`) is a block and a byte offset, as `mem.model` says
today, and pointer comparison observes physical placement only, as there.
Pointer arithmetic (`offset`) stays inside a block and is not a memory
operation. Blocks are born and retired only by the environment
(`env.birth`) and by the stack. The model is sequential: one thread, no
atomics.

**Layer 1: typed memory.** Typed memory belongs to `foundation`. It is
proved once in Lean, and it is not a Corp. It adds three things:

- **Each type's `encode` and `decode`** (`mach.value`, below).
- **Each block's tag:** the Corp the block was born into.
- **One ghost record per block:** for each location where a value was
  stored, that value's logical part, which also answers for the fields of
  that value at their offsets. The ghost record exists only in the model
  and erases: it has no bytes and no runtime cost.

The ghost records are global, shared by every Corp, so a permission stored
in memory is counted once whichever Corp's cell holds it.

A pointer's logical description also carries a cell identity
(`mem.cell.identity`), separate from its address. This RFC names the pair a
*location*: `Loc`, the logical type of `(Addr, CellId)`, read from a
pointer as `p.loc` (so `p.loc.addr === p.addr`). Two locations are equal
when both parts are equal. Distinct cells, such as two zero-sized cells
side by side, have equal addresses and distinct locations. Ghost records,
Grants and `Place` are keyed by location, so each zero-sized cell has its
own record although it has no bytes. Locations erase like the rest of a
pointer's logical part.

The typed operations each perform one layer-0 operation and update the
ghost record:

- `load<T>(a)` reads `T`'s bytes at `a` (layer-0 `read`), decodes them with
  the ghost record at `a`, and returns the value, leaving both in place.
  It is a copy, so it faults unless `T`'s ghost part holds nothing linear
  and no Share (a `Copy` type, or a borrow through a place, which copies
  nothing).
- `take<T>(a)` reads the same way, returns the value, and clears the ghost
  record at `a`. It is a move: the holdings in the record, Shares
  included, leave memory and are owned by the returned value, so the
  global invariant's count of live Shares does not change. A later `load`
  or `take` at `a` faults until a `store`.
- `store<T>(a, v)` writes `encode(v)` (layer-0 `write`) and sets the ghost
  record at `a` to `ghost(v)`. The holdings of `v` move into the record.
- `copy<T>(src, dst, n)`, `move<T>(src, dst, n)` and
  `write_bytes<T>(dst, b, n)` count values of `T`, and lower to the layer-0
  operation on `n * size_of<T>()` bytes. Element `i` of a run at `a` is at
  `a + i * size_of<T>()` with a cell of its own, so zero-sized elements
  stay distinct. `copy` carries each source element's ghost record to the
  matching destination element, so the copy reads back as the source did;
  it faults unless those records are copyable (nothing linear, no Share),
  so a copy never duplicates a Share or a linear resource. `move` carries the
  records and clears them at the source. `write_bytes` gives each element
  the type's ghost part when the type has no logical part (an integer, a
  struct of them), and none otherwise; bytes that do not decode as a `T`
  (`2` as a `bool`) then fault when read. The runs of a bulk operation
  must be aligned for `T`. On zero values every bulk operation changes
  nothing, which is not the same as ten zero-sized values: those have no
  bytes, but they do have locations, so a copy of them carries records.

**Writes replace copyable values only.** A write (`store`, `copy`,
`write_bytes`) replaces the ghost records it hits, those over its bytes and
those at its locations, and faults unless every one is copyable. So a
stored `u32` may be written over, and losing it loses nothing; a value
holding a Grant or anything linear is never overwritten. Writing such a
value is a `replace` (below).

Beyond layer 0's faults, a typed operation faults when the bytes and ghost
record do not decode as a `T`. For types with an empty ghost part, `take`
and `load` lower to the same instruction.

A checked program never reaches a fault. That is the adequacy theorem the
Lean model proves, for any program built from the rules below and any
trusted declarations whose contracts are true (the assumption chapter 11
already makes).

### Values in memory (`mach.value`)

A load or a store moves a whole `T`. Layout is opaque: `size_of<T>()` and
`align_of<T>()` are constants (Core intrinsics returning `usize`). In
proofs they are `Layout.size` and `Layout.align` of `T`'s snapshot type,
prelude definitions over an opaque `Layout.of A`, a pair `(k, m)`, that
unfold to `m * 2^k` and `2^k`: the alignment is a power of two and divides
the size by construction, and nothing else is known (D167). The query is
keyed by the snapshot type, so runtime types with the same snapshot type
must have the same layout (`usize` and `u64` on a 64-bit target do); the
Lean model and the differential runs check the query against the
machine's layout. The compiler generates `encode` and
`decode` for every type. Bytes hold only a value's runtime part. Its
logical part, `ghost(v)`, has no bytes: the tags of its unions
(`types.union`), its logical and proof fields, and its `Phantom` parts,
permissions included. So `decode` takes the ghost part as a second
argument, and the law is `decode(encode(v), ghost(v)) == v`: two values that
differ only in logical fields encode alike and are told apart by their
ghost parts. The ghost part comes from memory's ghost record, written by
the store that put the value there, never from the permission a load is
made through. So the permissions inside a stored value are the ones the
cell holds (`mem.cell.owns`), exactly once, whatever permissions describe
the cell: they arrive with the store in `init`, leave with the load in
`take`, and a stale snapshot cannot claim others. A program cannot observe a value's
bytes in this slice. Exact layout under `repr(C)`, byte views and transmute
are the second slice.

### Corps (`corp.trait`)

```
pub trait Corp {
    type Stake: Charter;                          // what its Shares hold
    logic fn books(m: Snap<Mem<Self>>, x: Self::Stake) -> Prop;
    logic fn born(a: Addr, n: Nat, al: Nat) -> Self::Stake;

    logic fn books_empty() -> @(Self::books(Mem::empty(), Self::Stake::empty()));
    logic fn books_valid(m: Snap<Mem<Self>>, x: Self::Stake)
        -> @(Self::books(m, x) ==> Self::Stake::valid(x));
    logic fn books_drop(m: Snap<Mem<Self>>, x: Self::Stake, y: Self::Stake)
        -> @(Self::books(m, Self::Stake::join(x, y)) ==> Self::books(m, x));
    logic fn born_ok(m: Snap<Mem<Self>>, x: Self::Stake, a: Addr, n: Nat, al: Nat)
        -> @(Self::books(m, x) && m.fresh(a, n, al)
             ==> Self::books(m.birth(a, n, al), Self::Stake::join(x, Self::born(a, n, al))));
    logic fn retire_ok(m: Snap<Mem<Self>>, x: Self::Stake, a: Addr, n: Nat, al: Nat)
        -> @(Self::books(m, Self::Stake::join(x, Self::born(a, n, al)))
             ==> Self::books(m.retire(a), x));
    logic fn born_live(m: Snap<Mem<Self>>, x: Self::Stake, a: Addr, n: Nat, al: Nat)
        -> @(Self::books(m, Self::Stake::join(x, Self::born(a, n, al))) ==> m.live(a));
}
```

`Mem<C>` is the memory restricted to the blocks tagged `C`: `books` cannot
see, and so cannot constrain, any other Corp's blocks. `books(m, x)` says
that `m` is a state the Corp's blocks may be in when the stakes it has
handed out join to `x`. `books_valid` ties the books to the charter: a
stake the books accept is valid, so `Share::validate` (RFC 0080) never
proves an invalid stake valid. `books_drop` says that the books still hold
when part of the stake is gone, because a `Share` is affine (RFC 0080 D25)
and its holder may let it go: a dropped stake is memory nobody can reach
again, which is a leak and never unsafe. A Corp that must get every stake
back, as the Heap does for its cells, wraps its Shares in a `!Discard`
permission. `born` takes the block's alignment `al` as well as its size,
so that books can promise that a cell placed in the block is aligned.
`born_live` says that books holding a block's born stake know the block is
live: without it nothing shows that the retire which takes that stake back
cannot fault. The Lean model (step 1a) found both.

**Shares.** A Corp's stakes are held as Shares of RFC 0080 (`Deed`,
renamed) at one asset per Corp, `corp_asset<C>()`, which `Share::create`
never returns. The global invariant, for every Corp `C` at every step, is
that `C::books` holds of `C`'s blocks and the join of the stakes of every
live `Share` at `corp_asset<C>()`. A Share is live while something owns it:
a local or a field of an owned value, or the ghost record of a live block
(a cell holds what its value holds, `mem.cell.owns`). A Share in a ghost
record is counted there once, not by the permissions that describe the
cell. It holds at the start by `books_empty`, and still
holds after a Share is dropped by `books_drop`.
At that asset a Share is created only by a birth (`born`, kept by
`born_ok`), given up only by a retire (`retire_ok`), and otherwise only
split, joined, validated, or changed by a load or store that `reads` or
`writes` allows (below) or by `exchange`, which needs
`forall m, rest. books(m, x · rest) ==> books(m, y · rest)` in place of
RFC 0080's charter-only `update`. `update` is refused at a Corp's asset,
because a change that keeps the charter valid need not keep the books.

**Access.** `foundation` defines, once, what it means for a stake to allow
an access:

- `reads<C, T>(x, a, v)`: `a` is in a block tagged `C`, and in every
  memory `m` with `C::books(m, x · rest)` for some `rest`,
  `observe<T>(m, a) === v`;
- `writes<C, T>(x, a, v, y)`: `a` is in a block tagged `C`, and in every
  such `m`, `observe<T>(m, a)` is defined and `replace<T>(m, a, v)` gives a
  memory `m'` with `C::books(m', y · rest)` for the same `rest`. The old
  value it returns, with its holdings, goes to the code that made the
  write.

The two are stated with logical operations, not with the machine's own:

| Operation | Result | Ownership |
|---|---|---|
| `observe<T>(m, a)` (logic only) | `Snap<T>`: the bytes decoded with the ghost record | none |
| `load<T>(a)` | `T` | a copy, for an eligible type |
| `take<T>(a)` | `T` | moves out, clears the record |
| `store<T>(a, v)` | `()` | moves in; every record it overwrites must be copyable |
| `replace<T>(a, v)` | the old `T` | `take` then `store` |

`observe` is a logical function of the model: it never runs, so it can see
a value holding Shares or linear parts without copying them, which is what
a borrow through `via` does. `replace` is derived: it is `take` followed by
`store`, and adds no trusted primitive. It lowers to the loads and stores
it needs: the load of the old value is left out when nothing uses its
runtime part (no destructor runs and the old value is not returned), so
overwriting a `u32` is one store; replacing a `Box` loads the old pointer
for its destructor; replacing a part that is all erased state moves no
data, though its old value's destructor, if it has one, still runs
(RFC 0080 lets a `Phantom` type implement `Drop`).

**Order of assignment (`mach.assign`).** A function that receives `x:
&mut Container` cannot tell whether `x` points into a local or into a heap
cell through `via_mut`, so the order of assignment cannot depend on where
the place lives. The owner decided (2026-12-18, question Q7) one order for
every assignment: `p = e` on an initialized place installs the new value
first and then drops the old one. For memory this is a `replace` followed
by the drop, so a Corp's books hold, with the new value, while the
destructor runs arbitrary code. It replaces chapter 14's drop-then-store
row, chapter 13's "Elaboration writes the drop of an old value before it"
(`core.check.assign`), and `values.open.assign`'s "drops the old value
first", and makes
array elements (`values.element.move`) no longer a special case. If the old value is
linear, the assignment is an error, as for a field or an element.
`replace(&mut place, new)` returns the old value instead of dropping it.

By the invariant, the real memory is among those `m`, so neither holds
vacuously. This is the per-step rule of the spike (`Corp.lean`'s
`Triple`), specialized to one load or one store.

### Places (`place.trait`)

A cell permission that can be dereferenced implements `Place`, and one that
can be written implements `PlaceMut`:

```
pub trait Place<T: ?Discard, a: Loc> {
    type C: Corp;
    logic fn ready(self: Snap<Self>) -> Prop;
    logic fn value(self: Snap<Self>, h: @(Self::ready(self))) -> Snap<T>;
    logic fn load_ok(self: Snap<Self>, h: @(Self::ready(self)))
        -> @(reads<Self::C, T>(stakes<Self::C>(self), a, Self::value(self, h)));
}
pub trait PlaceMut<T: ?Discard, a: Loc>: Place<T, a> {
    logic fn set(self: Snap<Self>, v: Snap<T>) -> Snap<Self>;
    logic fn store_ok(self: Snap<Self>, v: Snap<T>, h: @(Self::ready(self)))
        -> @(writes<Self::C, T>(stakes<Self::C>(self), a, v,
                                                       stakes<Self::C>(Self::set(self, v))));
    logic fn set_ready(self: Snap<Self>, v: Snap<T>) -> @(Self::ready(Self::set(self, v)));
    logic fn set_value(self: Snap<Self>, v: Snap<T>) -> @(Self::value(Self::set(self, v), Self::set_ready(self, v)) === v);
    logic fn set_frame(self: Snap<Self>, v: Snap<T>)
        -> @(frame<Self::C>(Self::set(self, v)) === frame<Self::C>(self));
}
```

`stakes<C>(s)` is the join of the stakes of the Shares at `corp_asset<C>()`
that the value `s` owns. The compiler computes it from the type's
declaration, as it computes `Held<T>`: it adds a field whose type is such a
Share, recurses into fields of runtime and `Phantom` types, takes an enum
or `Option` by its active variant, and never looks inside a `Snap`, a
logical field or a proof field, since a snapshot of a Share is not the
Share. It does not count what is stored in the cell a permission
describes: those Shares are in memory's ghost record, counted once by the
invariant. So halving a Grant whose cell holds another Grant halves only
the outer stake. So an implementation cannot claim more than it owns: a type that
owns no Share has the empty stake, and its `load_ok` cannot be proved.

`frame<C>(s)` is the rest of `s`. In each struct inside `s` that has a
field that is a Share at `corp_asset<C>()` (such as a `Grant` for
`C = Heap`), `frame<C>` replaces that Share field and the struct's logical
and proof fields (its erased state, such as `slot`, `s` and `st`) by
placeholders, and keeps every other field: runtime fields, fields that hold
other permissions or other Corps' Shares, and the type with its indices
(`T`, `a`, `f`). The compiler computes it beside `stakes`. `Grant` has no
field of the kept kinds, so `frame<Heap>(g)` is a placeholder of its type
and Grant's `set_frame` holds by computation. A permission with a runtime
field beside its Share, or a wrapper with fields beside its Grants, must
give them back unchanged. `set_frame`
says that a write changes nothing else: no runtime field, no other
permission, no Share of another Corp. Without it a wrapper holding a Grant
and a `u32` could return, from `set`, a snapshot whose `u32` is 999 while
the generated code writes only through the pointer. What `set` does to the
stakes of `C` itself is bounded by `store_ok`: `writes` holds only if
`C`'s books accept the new stakes with the memory after the store, so
`set` cannot change the state of a second `C`-permission, whose cell the
store does not touch.

### Pointers (`ptr.via`)

A `Ptr<T>` alone is an address. It can be copied, compared, offset, stored
and passed, and never dereferenced. The only access is through a
permission:

```
impl<T: ?Discard> Ptr<T> {
    fn via<a: Loc, P: Place<T, a>>(self, c: &P) -> (e: &T)
        needs(@(self.loc === a), r: @(P::ready(snap!(c))))
        gives(@(snap!(e) === P::value(snap!(c), r)))
    fn via_mut<a: Loc, P: PlaceMut<T, a>>(self, c: &mut P) -> (e: &mut T)
        needs(@(self.loc === a), r: @(P::ready(snap!(c))))
        gives(@(snap!(e) === P::value(snap!(c), r)),
              @(snap!(final!(c)) === P::set(snap!(c), snap!(final!(e)))))
}
```

They are accessors (`fn.accessor`): the place they yield borrows `c` while
it is in use. The two proofs are ordinary `needs` holes, filled by search
or passed with `#`. After `via_mut`, `PlaceMut`'s laws `set_ready` and
`set_value` give that `c` is still ready and holds what was left in the
place. Both functions are built in: no body, lowered to the pointer itself,
and sound by one Lean theorem for every `P` whose `load_ok` and `store_ok`
hold. `*p` on a `Ptr` is rejected as on any type without `Deref`
(`ops.deref`), with a note that names `via`. Types that own a pointer and
its permission, such as `Box`, implement `Deref` with `via`.

The permission is an ordinary parameter, not a `needs` entry, because a
`Grant` is not `Fungible` (RFC 0080 `fn.contract.entries`). The address is
a logical generic parameter `a`, linked to the pointer by a proof, because
a logical type argument is never an expression such as `p.addr`
(`types.param.index`).

### The Heap (`heap.grant`)

```
union Slot<T: ?Discard> { Uninit, Init(T) }       // replaces Empty/Full

#[derive(Phantom, !Discard)]
pub struct Grant<T: ?Discard, a: Loc, f: Frac> {
    pub slot: Snap<Slot<T>>,
    c: Asset<<Heap as Corp>::Stake>, ct: @(c === corp_asset<Heap>()),
    s: <Heap as Corp>::Stake,        st: @(s === cell<T>(a, f, slot)),
    share: Share<<Heap as Corp>::Stake, c, s>,     // private fields: only std::heap builds one
}
pub const HALF: Frac = 1/2;
```

`Grant<T, a, f>` is the right to the cell of type `T` at `a`, at fraction
`f`; `slot` says whether it holds a value and which. It is the only cell
permission (`PointsTo` and `Uninit` go). `slot` may be read anywhere.
Assigning it outside `std::heap` is rejected: `st` mentions it, so the
assignment opens the struct (`values.open.dependent`), and `st` cannot be
proved again without the private `s`. In logic, `ready(g)` below abbreviates
`<Grant<T, a, f> as Place<T, a>>::ready(snap!(g))`, and `value(g, h)` likewise.
Heap implements `Place<T, a>` for every `Grant<T, a, f>`, with `ready(g)`
true when `g.slot` is `Init(v)` and `value(g, h)` that `v`, and `PlaceMut<T,
a>` for `Grant<T, a, 1>`. Heap's books key cells by logical address, so
two zero-sized cells are two cells with two ghost records. `init` is a
`store`, `take` is the machine `take`, and reading through `via` borrows
the place without moving anything out of the record.

std's Heap functions are checked code over `foundation`'s operations:

```
fn init<T: ?Discard, a: Loc>(p: Ptr<T>, g: Grant<T, a, 1>, x: T) -> (h: Grant<T, a, 1>)
    needs(@(p.loc === a), @(!ready(g)))
    gives(@(h.slot === Slot::Init(snap!(x))), r: @(ready(h)), @(value(h, r) === snap!(x)))
fn take<T: ?Discard, a: Loc>(p: Ptr<T>, g: Grant<T, a, 1>) -> (x: T, h: Grant<T, a, 1>)
    needs(@(p.loc === a), r: @(ready(g)))
    gives(@(snap!(x) === value(g, r)), @(h.slot === Slot::Uninit), @(!ready(h)))
fn halves<T: ?Discard, a: Loc>(g: Grant<T, a, 1>) -> (l: Grant<T, a, HALF>, r: Grant<T, a, HALF>)
    gives(@(l.slot === g.slot), @(r.slot === g.slot),
          @(ready(l) === ready(g)), @(ready(r) === ready(g)))
fn whole<T: ?Discard, a: Loc>(l: Grant<T, a, HALF>, r: Grant<T, a, HALF>) -> (h: Grant<T, a, 1>)
    needs(@(l.slot === r.slot))
    gives(@(h.slot === l.slot), @(ready(h) === ready(l)))
```

The Place-form facts are given so that a caller never has to open Heap's
`ready` or `value`, whose bodies are sealed outside `std::heap`
(`logic.unfold.privacy`). Heap also exports the lemma that `ready(g)` holds
exactly when `g.slot` is `Init`, and that `value(g, h)` is its payload
for any proof `h`. That lemma carries a value from one Grant to another
whose `slot` is equal, so `halves` and `whole` state only `slot` and
`ready`: they never promise anything about the value of an empty cell.

`value` takes a proof of `ready` because an empty cell has no value:
logic functions are total, and for an arbitrary `T`, which may have proof
fields, no stand-in value of type `T` need exist. The Lean model states it
the same way.

**Allocation.** The root permission `Heap` (`perm.root`, which today
authorizes obtaining a block from the system allocator) becomes the type
that implements `Corp`: one name for the authority to allocate and for the
books of what was allocated.

```
#[derive(!Discard)]
pub struct New<T: ?Discard> {
    pub a: Loc,
    pub ptr: Ptr<T>,          pub at: @(ptr.loc === a),
    pub grant: Grant<T, a, 1>, pub empty: @(!ready(grant)),
    pub block: Block<SYS, a>,
}
pub fn try_alloc<T: ?Discard>() -> Option<New<T>> needs(&Heap)
pub fn alloc<T: ?Discard>() -> New<T> needs(&Heap, &Abort)      // aborts on failure
pub fn free<T: ?Discard, a: Loc>(p: Ptr<T>, g: Grant<T, a, 1>, b: Block<SYS, a>)
    needs(@(p.loc === a), @(!ready(g)))
```

The system allocator's trusted C binding lives in `std::heap` and births
each block into the `Heap` Corp as a private Share of `size` uninitialized
bytes. `try_alloc` turns those bytes into an empty cell of `T` by an
`exchange` in Heap's own books, which needs only `size_of<T>()` and
`align_of<T>()`: it is not a retyping of memory that holds a value, which
waits for phase 2. `Block<by, a>` keeps chapter 9's meaning (`mem.alloc.*`)
with the size as a logical field rather than an index. `mem.alloc.failure`
holds: `try_alloc` returns `None`, and only `alloc` aborts. An allocator of
the program's choosing, through the `Allocator` trait, is question Q3.

**Borrowing heap cells.** Fractions stay in Heap for sharing that no scope
bounds (shared ownership, frozen data, later threads). A lifetime-scoped
borrow of a heap cell is chapter 10's `Ref<k, T>` or `RefMut<k, T>`, made
by lending a Grant (or a fraction of it) for `k` and getting it back when
`k` ends. Plain `&` and `&mut` stay place loans.

### The environment (`env.birth`)

Memory enters and leaves through trusted C declarations, as `mem.alloc.sys`
has them today. Two kinds of sealed value can appear in such a declaration,
and each has its own authority:

- a `Share` at `corp_asset<C>()`: accepted only in the module that
  implements `Corp` for `C` (or a descendant). The module that declares
  `Share` itself, `foundation`, plays no part: a Corp's module, not
  `foundation`, issues that Corp's Shares;
- a value of any other sealed type (`perm.struct`): accepted only in the
  module that declares that type (or a descendant).

The check covers results, `gives` and `&mut` parameters, at any depth that
`Held` counts. So std's allocator binding in `std::heap`, the module that
implements `Corp` for `Heap`, may give the Heap's Shares; a device driver
gives its own register permissions; no other module can make a `Grant`, or
any Share of the Heap, out of a C pointer, whether bare or wrapped in a
struct of its own. When the sealed
value owns Shares of a Corp (`stakes`), the declaration's memory is born
into that Corp and the declaration must state the stake `born(a, n, al)`. A
declaration that takes such Shares by value retires the block, and must
take the whole `born(a, n, al)` back.

### What is trusted

| Trusted | Checked by |
|---|---|
| The machine model and its operations' lowering (load, store, `memcpy`, `memmove`, `memset`) | codegen tests and the differential tests against the Lean interpreter |
| `via`/`via_mut` | one Lean theorem: any `Place`/`PlaceMut` whose obligations hold is safe to use as a place |
| `stakes<C>` and `frame<C>`, computed by the compiler | their definitions in Lean and differential tests, as for `Held<T>` |
| The module restriction of `env.birth` | the Lean model of the check; litmus |
| The generated `encode`/`decode` and `size_of`/`align_of` | the round-trip law in Lean; codegen tests |
| `offset` (stays in its block) | the machine model's fault on leaving a block |
| Each trusted C declaration (the allocator) | as today (chapter 11): its contract is assumed true, and adequacy rests on that |

The trusted std functions of `mem.trusted` for single cells become checked
code. The range operations (`offset` over ranges, `range_at`,
`range_slice`, `move_range`) and `cast` stay trusted until the range
permission (Q4) and phase 2.

## Implementation plan

The owner's order (2026-12-18): first everything up to Heap, so `Box` and
`Vec` can be built; then transmute and its relatives, safely; then threads
and atomics.

### Phase 1: up to Heap (this RFC)

Needs milestone M1 finished and RFC 0080 built (with `Deed` renamed
`Share`, and without RFC 0080's `PointsTo`, which this RFC replaces).

| # | Step | Depends on | Agent-hours |
|---|---|---|---|
| 1a | Lean: move `Machine`, `Corp`, `Heap` from the spike into `lean/Proverb/Machine/`; `encode`/`decode` with union tags and the round-trip law; give `CoreSpec/Exec` a byte memory so the interpreter runs the operations; `stakes`; adequacy and the `via` theorem; first worked proof: replacing a heap value that holds a Grant and has a destructor | this RFC | 12-18 |
| 1b | Core: intrinsics for the operations and `via`, their signature checks in Lean and Rust with differential tests; lowering in the C, Cranelift and LLVM backends | 1a | 15-25 |
| 1c | `foundation` crate: `Charter` and `Share` moved in, `Mem`, `Corp`, `corp_asset`, `exchange`, `reads`/`writes`, `stakes`, `Place`/`PlaceMut`, `via` | RFC 0080 build, 1b | 10-15 |
| 1d | Opaque layout in the compiler: `size_of`/`align_of` as Core intrinsics and as opaque logic functions with their facts (the alignment is a power of two and divides the size); generated `encode`/`decode` wait for phase 2 (D167) | 1a, 1b | 6-9 |
| 1e | Environment: the `env.birth` module check, birth and retire; std's system allocator binding | 1c | 4-6 |
| 1f | std `Heap`: `Grant`, its books, `Place` impls, `init`/`take`/`halves`/`whole`/`try_alloc`/`alloc`/`free` as checked code; the root `Heap` becomes the Corp | 1c, 1d, 1e | 15-25 |
| 1g | Lending a `Grant` as chapter 10's `Ref<k, T>`/`RefMut<k, T>` | 1f | 8-12 |
| 1i | Assignment order (`mach.assign`) in elaboration, chapters 3, 13 and 14; an elaboration test that checks the generated order (`replace`, then `drop`), since no run result can tell the two orders apart; a Lean differential over the same programs | 1a | 4-6 |
| 1h | The range permission (`Grant` over `n` cells, `Seq` state), once Q4 is decided: what `Vec` needs | 1f | 10-15 |

About 85 to 135 agent-hours in all; with three agents the critical path
(1a, 1b, 1c, 1f, then 1g and 1h side by side) is about 50 to 65. 1d and 1e
run beside 1c. The main risk is 1f: Heap's proofs are the first large
proofs written in Proverb over a logical memory, and the spike found gaps
(F1 to F10 in its README) that may need small language work. After 1h,
`Box` and `Vec` can be written in std as ordinary checked code; `Box` is
the first experiment.

No step needs RFC 0081: the results that depend on one another are fields
of `New<T>`, a struct with dependent fields, and the generic results of
`halves` and `whole` depend only on generic parameters.

Verification: the Lean model first, with litmus and random tests, then the
compiler, with every example in `litmus/machine/` run on the interpreter
and the backends.

### Phase 2: transmute and its relatives (a later RFC)

Exact layout under `repr(C)` (default layout stays opaque), byte views of
memory, `FromBytes`/`IntoBytes`-style marker traits derived structurally,
checked `transmute` and retyping of memory, slice casts, and the
strict-provenance pointer operations (`addr`, `with_addr`). The spike's
`Layout.lean` already proves that pointers cannot be forged from bytes.

### Phase 3: threads and atomics (a later RFC)

Atomic operations with C++ orderings, sequentially consistent first, then
the weak-memory proofs of the spike (`Protocol.lean`, `Lend.lean`,
`TreiberHP.lean`).

## Rules

| Rule | Examples |
|---|---|
| `mach.model` | `litmus/machine/heap-cycle.accept.prvb` |
| `mach.value` | `litmus/machine/struct-roundtrip.accept.prvb`, `litmus/machine/nested-grant-halves.accept.prvb` |
| `corp.trait` | `litmus/machine/heap-cycle.accept.prvb`, `litmus/machine/place-own-wrapper.accept.prvb`, `litmus/machine/corp-empty-books.reject.prvb`, `litmus/machine/corp-invalid-born.reject.prvb` |
| `place.trait` | `litmus/machine/place-own-wrapper.accept.prvb`, `litmus/machine/place-without-proof.reject.prvb`, `litmus/machine/place-snapshot-stake.reject.prvb`, `litmus/machine/place-set-frame.reject.prvb`, `litmus/machine/place-direct-share-frame.reject.prvb` |
| `ptr.via` | `litmus/machine/via-read-write.accept.prvb`, `litmus/machine/star-on-ptr.reject.prvb`, `litmus/machine/via-mut-half.reject.prvb` |
| `heap.grant` | `litmus/machine/heap-cycle.accept.prvb`, `litmus/machine/halves-read.accept.prvb`, `litmus/machine/nested-grant-halves.accept.prvb`, `litmus/machine/read-after-take.reject.prvb`, `litmus/machine/free-while-init.reject.prvb` |
| `mach.assign` | `litmus/machine/assign-replace-then-drop.accept.prvb` |
| `env.birth` | `litmus/machine/birth-own-permission.accept.prvb`, `litmus/machine/birth-foreign-grant.reject.prvb`, `litmus/machine/birth-wrapped-grant.reject.prvb`, `litmus/machine/birth-corp-binding.accept.prvb` |

`mach.model`, `mach.value` and `mach.assign` describe meaning rather than
draw a line between programs, so they have accepting examples only. One new code:
P0290 (a trusted declaration that gives or changes another module's sealed
permission), planned. `*` on a `Ptr` uses the existing error for a type
without `Deref` (P0225); an unprovable `Place` or `Corp` law uses P0312.

## Reworded rules

Their text names the permission struct `Share`, formerly `Deed`; their meaning is unchanged.

| Rule |
|---|
| `overview.partial` |
| `types.logical.snapshot.perm` |
| `types.param.perm` |
| `fn.contract.explicit` |
| `logic.kept.deed` |
| `ops.using` |
| `perm.charter.empty` |
| `perm.deed` |
| `perm.define` |
| `perm.invariant` |
| `perm.rules` |
| `perm.rules.validate-two` |
| `perm.rules.validate-two.borrowed` |
| `perm.state` |
| `perm.state.choose` |
| `perm.state.why` |
| `mem.frac` |
| `mem.inline` |
| `mem.lend.slice` |
| `mem.no-local-ptr` |
| `life.lend` |
| `trust.base` |
| `core.check.bound` |
| `core.check.enter` |
| `core.check.enter.pinned` |
| `core.check.pack` |
| `core.check.reserved` |
| `core.ctx.own.cell` |
| `core.ghost` |
| `core.ghost.homes` |
| `core.sound.kernel` |
| `core.sound.trusted` |
| `core.syntax.steps` |
| `elab.drop-order` |
| `elab.hold` |
| `elab.table` |
| `mod.std.builtin` |
| `mod.std.trusted` |
| `mem.alloc.heap` |
| `ops.assurance` |
| `perm.fungible.builtin` |
| `perm.fungible.same.kind` |
| `perm.root` |
| `trust.import.roots.give` |
| `ops.try.cleanup` |
| `ops.try.join` |
| `ops.try.standard` |
| `ops.loop.gives` |

## Interactions

| Area | Effect |
|---|---|
| Names | `std::perm::Deed` is renamed `Share`, with its named results (`deed` becomes `share`), as the owner decided (decision L2, recorded in `spikes/storage-protocols/MIGRATION.md`). Rule ids that contain `deed` (`perm.deed`, `ops.using.deed`, `mem.deeds`, `logic.kept.deed`) keep their names so that references to them stay valid. |
| Types and interfaces | `Slot<T>`'s variants become `Uninit` and `Init(T)` (the example in `types.union`, `mem.inline`, `examples/array_vec.prvb`). `Ptr<T>` gains `via`/`via_mut` and has no `*`. |
| Contracts, logic and proofs | `stakes<C>` and `frame<C>` are new compiler-computed logic fns, like `Held<T>`. `reads`/`writes`/`corp_asset` are logic fns of `foundation`. `decode` takes a value's ghost part. |
| Ownership and permissions | `Grant<T, a, f>` replaces `PointsTo` and `Uninit`, including RFC 0080's `PointsTo<T, p: Ptr<T>, frac>`, whose runtime index the owner has since ruled out. `Share::update` is refused at a Corp's asset (replaced there by `exchange`). The root `Heap` becomes the Heap Corp. `Range`, `UninitRange` and `UninitCells` wait for the range permission (Q4). `Block` keeps its meaning, with its size as a field. |
| Erasure and runtime behavior | Grants are `Phantom` and erase. `via` lowers to the pointer. Loads and stores lower to the target's loads and stores. |
| Modules, compilation and caching | A new crate, `foundation`, under std; `Charter` and `Share` move into it. |
| C interoperability | `env.birth` restricts which module a trusted declaration giving or changing a sealed permission may be in, and how it states births and retires. |
| Diagnostics | P0290 (planned). |
| Trust model and Lean model | Removes the trusted `init`, `take`, `cell_ref`, `cell_mut`; adds the machine model, `via`, `stakes` and the generated layout functions (table above). TRUST.md changes with the build. |

Rules of chapter 9 this RFC would retire or revise when built (they stay in
force until then):

- retired: `mem.deeds`, `mem.frac` (moves to `heap.grant`), `mem.class`,
  `mem.vacate`, `mem.abandon`, and the cell items of `mem.trusted`;
- outside chapter 9: `values.open.assign`, `core.check.assign`'s note on
  where elaboration puts the drop, and chapter 14's row for `p = e`
  (assignment replaces, then drops: `mach.assign`); `values.element.move`
  keeps its order, now the general one;
- revised: `mem.cell.owns` (a Grant's value holds what it holds, as
  today); `mem.class.param` (kept: every type parameter above is
  `?Discard`); `mem.alloc.block`, `mem.alloc.sys` and `mem.alloc.trait`
  (renamed permissions, size as a field); `mem.cell.identity` and
  `mem.cell.origin` (kept as they are: the location `Loc` pairs an address
  with the cell identity a pointer already carries, and keys ghost records,
  Grants and `Place`; a fresh zero-sized cell gets a fresh identity from
  the Heap's allocation; `Block` is indexed by its base location);
  `mem.inline` (variant names);
- unchanged: `mem.model` (`Addr` is a block and an offset; pointer
  comparison observes placement), `mem.layout`,
  `mem.no-local-ptr`, `mem.lend` and `with_cell` (locals stay Core's until
  a stack Corp, a later step), `mem.containers`, `mem.alloc.failure`;
- waiting for the range permission and phase 2: `mem.retype`,
  `mem.derived`, `mem.cell.operations` for ranges, and the range items of
  `mem.trusted`.

The existing examples `litmus/mem-cell/cell-freed-with-value-inside` and
`litmus/mem-frac/write-with-half` cover the same lines as
`free-while-init` and `via-mut-half`; the build rewrites them to the new
names rather than deleting them.

## Alternatives

- **Keep chapter 9 (RFC 0061).** Fewer pieces now; every new owner of
  memory needs trusted functions, and nothing ties the contracts to codegen.
- **One fixed points-to for all memory (Iris/RustBelt).** Simpler proofs
  for each Corp, less expressive: an arena or a device could only be built
  on the heap's points-to. The owner chose expressiveness (2026-12-16).
- **A pointer that is its own permission (`Box`-like capability).** Erases
  less well and cannot express aliasing pointers; rejected 2026-12-16.
- **`*p` on `Ptr` with the permission found by search or given with `#` or
  `by`.** Considered 2026-12-18; `by` already means a proof (RFC 0036),
  and a search by trait bound is a new mechanism. The owner chose the
  explicit `via` and no `*` on `Ptr`.
- **The address in the pointer's type (`Ptr<T, a>`).** Matching by type
  alone, but a pointer stored in a struct becomes existential and the
  equality proof moves to every load of it.

## Prior art

Iris and RustBelt (a heap points-to with a state interpretation, and
library invariants on top), VST and CompCert's memory model (blocks,
offsets, abstract bytes with pointer fragments), Rust's raw pointers and
`MaybeUninit`, and Codex's Corp spike (PR #258), whose single-Corp rule this
generalizes to several Corps with tagged blocks.

## Unresolved questions

The decision issue lists them with recommendations:

- **Q1.** The spelling of the `Place` and `Corp` obligations (law members
  as above, or contracts on hidden members). Decided 2026-12-18 (D165): as above.
- **Q2.** Whether `stakes` is the right way to stop an implementation
  claiming stakes it does not own, or whether `Place` should name a field.
  Decided 2026-12-18 (D166): as above.
- **Q3.** How a program names its allocator (the `Allocator` trait with
  Heap, or a `#[global_allocator]`-style item). Decided 2026-12-18 (D168): both, the trait and a global item.
- **Q4.** The range permission `Vec` needs (a `Grant` over `n` cells, with
  `Seq` state). Blocks 1h.
- **Q5.** Whether a Corp's Shares are RFC 0080's `Share` at a reserved
  asset, with `update` refused there and books that survive a dropped
  stake (as above), or a separate sealed type of `foundation`, which could
  be linear. Decided 2026-12-18 (D164): as above.
- **Q6.** Whether the root permission `Heap` and the Heap Corp are one type
  (as above). Decided 2026-12-18 (D169): one type.
- **Q7.** Decided 2026-12-18: every assignment installs the new value,
  then drops the old one (`mach.assign`).
