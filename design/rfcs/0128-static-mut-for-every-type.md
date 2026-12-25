# RFC 0128: `static mut` for every type

- **Status:** proposed
- **Issue:** issues/static-mut-for-every-type.md
- **Supersedes:** none

## Summary

Every `static mut`, of any type a static may have, works one way. `acquire` hands
out one linear value, the right to the storage; `release` takes it back. The
right to a `static mut NAME: T` is a `StaticCell<T>`, and the storage
always holds a valid `T`. A page for an allocator is a `static mut` that
holds a `MemBlock` (RFC 0090), whose permission `into_raw` and `from_raw`
exchange for a `Fresh` over its bytes and back. A static starts from
a constant expression, and `MemBlock` gets a constant for a block that nothing
has written. No code runs to initialize a static.

This revises `static.mut`, `static.mut.acquire` and `static.mut.release`,
which give and take a `PointsTo` that no program names. The compiler builds
no `static mut` today, so no program that runs changes. Accepting this
authorizes the build.

The signatures below were type checked with the compiler of PR 463's
branch, with stand-in bodies and an ordinary struct in place of the static.
No example of this RFC has run. A fresh adversarial review of the first draft
found two holes, both fixed: `from_raw` did not ask for the exact size, and
the text did not say what the snapshots of the two types contain. That draft
named a static by an `AllocId` and ran functions in initializers. The owner
questioned both on 2026-12-25, and this text has neither. A second
fresh review read the result and found one hole: a `MemBlock` of 0 bytes was
said to be aligned to `ALIGN`, though a type of size 0 has alignment 1. It also
found nine gaps. A third fresh review read only the answers. It found the rule
for empty blocks sound and seven smaller gaps, which this text closes. The owner
then asked for a simpler `acquire`, and a cell now holds its own pointer. A
fourth fresh review read that change and found no hole. It corrected two
examples and three sentences. In the type check a cell kept its location in a
field of its own, since the compiler cannot yet read it off a stored pointer.

A `MemBlock` without its proof was tried in std: std checks, and the two arena
programs that start on one give the same results. The refusal to build one of 0
bytes was not part of that trial.

## Motivation

An arena wants a first page that costs no system call. A static is one:

```
static mut POOL: MemBlock<65536, 4096> = MemBlock::UNINIT;
```

An earlier build gave such pages a type of their own with its own `acquire`
and `release`. It repeated what `static mut` and `MemBlock` already say, and
an ordinary counter still could not be built. One design for both is
smaller, and it lets a program see what it holds: today's rules put a
`PointsTo` in scope that nothing in the program names.

## Design

### Using one

```
static mut COUNT: u32 = 0;

fn bump() -> Option<u32> needs(&Globals) {
    let Some(mut cell) = COUNT.acquire() else { return None; };
    let n = cell.get().wrapping_add(1);
    cell.get_mut() = n;
    COUNT.release(cell);
    Some(n)
}
```

`cell` is linear, so a path that forgets to release does not compile.
Releasing to another static does not either: nothing shows that the location
is that static's. The proof that `cell` is `COUNT`'s comes with `acquire`, and
`release` finds it in scope.

### Signatures

```
// std::mem
pub struct StaticMut<T> { at: Snap<Loc>, .. }

impl<T> StaticMut<T> {
    pub logic fn loc(self) -> Loc;

    pub fn acquire(&self) -> (r: Option<StaticCell<T>>)
        needs(&Globals)
        gives(@(match snap!(r) {
            Some(cell) => StaticCell::loc(cell) === self.loc(),
            None => true,
        }));

    pub fn release(&self, cell: StaticCell<T>)
        needs(@(StaticCell::loc(snap!(cell)) === self.loc()));
}

#[derive(!Discard)]
pub struct StaticCell<T> { at: Ptr<T>, value: Snap<T>, .. }

impl<T> StaticCell<T> {
    pub logic fn loc(self: Snap<Self>) -> Loc;
    pub logic fn value(self: Snap<Self>) -> Snap<T>;

    pub fn get(&self) -> (e: &T)
        gives(@(snap!(e) === Self::value(snap!(self))));

    pub fn get_mut(&mut self) -> (e: &mut T)
        gives(@(snap!(e) === Self::value(snap!(self))),
              @(Self::value(snap!(final!(self))) === snap!(final!(e))),
              @(Self::loc(snap!(final!(self))) === Self::loc(snap!(self))));
}
```

`StaticMut` is an ordinary std type, so a function may take
`&StaticMut<T>` and work on any static of `T`. Its values are the statics
and nothing else: it is sealed, and a static cannot be moved out of.

The private fields matter. If `StaticCell` had none, any two of its snapshots
would be equal, and `get_mut` would prove two different values equal. If
`StaticMut` had none, every static would have the same location.

The location is what makes `release` safe. A static's storage is never freed,
so whoever holds the right to a live `T` at `COUNT.loc()` holds `COUNT`'s
storage. An `AllocId` would say the same thing twice. Only a `Fresh` has an
origin, because an allocator that takes a block back has to be the one that
gave it.

The cell holds the pointer to its storage, as a `Box` does. An earlier version
returned the pointer, the location, a cell without bytes and the proof as four
values, and the program had to carry all of them.

`acquire` returns the cell and does not list it in `gives`, which finds an entry
by its type alone. So any two values of an entry's type must be equal
(`Fungible`), and two cells of one type may differ in their pointer and value.
Also, `acquire` may fail, and `gives` cannot give a permission in one case only.
A fact about one case it can, as `Vec::pop` does. A `Fresh` is `Fungible`, since
its type says all there is to know of it, so `into_raw` below does list it.

`T` is any type a static may have, so it is `Discard` (`static.class`), and
the value left in the storage when the program ends is not dropped. An arena or
another linear value is therefore kept by its holder, not in a static.

At run time a `StaticMut<T>` is the storage and a flag, side by side, and
`&COUNT` points to the pair. That is how one function works on every static of
a type. A program has one thread, so the flag is a plain one.

### A page

```
impl<const N: usize, const ALIGN: usize> MemBlock<N, ALIGN> {
    pub fn into_raw(cell: StaticCell<Self>) -> (a: Loc, q: Ptr<u8>)
        needs(@(layout_size<Self>() === N))
        gives(
            Fresh<a, N, ALIGN, INLINE>,
            @(q.loc() === a && a === StaticCell::loc(snap!(cell))),
            @(aligned(a, ALIGN) && N > 0 && is_pow2(ALIGN)),
        );

    pub fn from_raw<a: Loc>(q: Ptr<u8>) -> (cell: StaticCell<Self>)
        needs(
            Fresh<a, N, ALIGN, INLINE>,
            @(q.loc() === a && aligned(a, ALIGN) && N > 0),
            @(layout_size<Self>() === N),
            @(layout_align<Self>() === ALIGN),
        )
        gives(@(StaticCell::loc(snap!(cell)) === a));
}
```

A page that the Heap keeps for a while and gives back:

```
let Some(cell) = POOL.acquire() else { abort() };
let (a, q) = MemBlock::into_raw(cell);
let _here: @(a === POOL.loc()) = _;
let page = Raw<a, 65536>::adopt<4096, INLINE>(q);
// ..
let (q, block) = page.release<4096, INLINE>();
POOL.release(MemBlock<65536, 4096>::from_raw<a>(q));
```

`_here` is needed: `release` would otherwise have to join three equalities, which
the proof search does not do by itself.

Any bytes are a valid `MemBlock`, so `from_raw` asks nothing of the contents.
It does ask for the exact size. `MemBlock<10, 16>` takes 16 bytes, and
storing one into a block of 10 would write past its end. With numbers in the
types the proofs are found without being written, and a page whose size is
no multiple of its alignment is refused.

The origin is `INLINE`, that of every `MemBlock` (`mem.block`): the bytes
belong to a value and go back to no allocator, and no C declaration takes
them (`env.fresh`). An arena and the Heap give a page back at the location
they got it, so its holder can release the static. A `StaticCell` made from
the bytes that a `using` block lends is released to no static, since nothing
shows that its location is one's. It goes back by `into_raw`, which names the
location anew. The proof that both names are one place turns the `Fresh` into
the one that the `using` block takes at its end (`logic.transport`).

A static's alignment comes from the program loader, and old loaders align to
a page at most. So a static of any kind is aligned to at most 4096
(`static.align`), until a target states more.

A program that wants the page only for one block can write
`using<b> cell.get_mut() as q { .. }` and needs neither function. They are
for a page that is kept across functions, or for the whole run.

### Initial values

A `static mut` starts with a constant expression, as a `const` and a `static`
do: a number, `None`, a table, a struct of these. It calls no function, and
the compiler runs none. A type with no such value cannot be in a `static mut`
directly. `Option<T>` can, starting as `None`.

A page's value is a constant of `MemBlock`:

```
#[derive(Literal)]
struct MemBlock<const N: usize, const ALIGN: usize> { bytes: Slot<[u8; N]> }

impl<const N: usize, const ALIGN: usize> MemBlock<N, ALIGN> {
    pub const UNINIT: Self = MemBlock { bytes: Slot::Uninit };
}
```

A constant's type is `Literal` (RFC 0052), which no union is today. `Slot` is
one, so a union may now declare `Literal` as a struct does, if all its payloads
are. The variant of a constant is written in its initializer, so its value is
known in full; bytes that the variant does not use are left unwritten.

Today a `MemBlock` also holds a proof that `N` is positive and `ALIGN` a power
of two, which `new()` asks for. No constant for every `N` and `ALIGN` could have
such a proof, so the field goes. Generic code that borrows a block still learns
both facts, now from the trusted step that hands out the bytes:

- `ALIGN`: a program with a `MemBlock` whose alignment is not a power of two is
  not built (`layout.repr.align`, RFC 0111).
- `N`: a type of size 0 has alignment 1, whatever its `align` says
  (`types.zero-size`). So handing out the bytes of a `MemBlock<0, 4096>` would
  claim an alignment it does not have. The compiler knows `N` where it compiles
  that step, and refuses the program. This relies on a function with const
  parameters being compiled once for each value. A compiler that shares one body
  between values has to keep the check.

The refusal is made for each instance the program has, used or not, by
`proverb check` as well as by a build. Until then generic code may hold a fact
that is false for a block nobody can hand out: `lend<0>` would prove `0 > 0`
after it returns, but no program that contains `lend<0>` is built. No logical
code can call these steps, so nothing false is provable without running one.

`new()` keeps its two needs, so a block it makes with a bad size or alignment is
an error where it is written, also in generic code that nothing uses. A block
that starts as `UNINIT` is refused only where its bytes are handed out.

`UNINIT` names the block's private field. A module spec shows a constant's
initializer (RFC 0051), so it could not hold this one. `MemBlock` therefore moves
to an ordinary module of std, where a private field stays private. Only the
origin `INLINE`, whose definition no user may see, stays behind a spec.

Unwritten bytes take no room in the executable. Nothing about a value in a
`static mut` reaches a proof: `acquire` cannot say what an earlier holder
left.

Functions in initializers are left to a design of their own (RFC 0058). If one
is accepted, a static can use it, and nothing here changes.

## Rules

| Rule | Examples |
|---|---|
| `static.mut.handle` | `litmus/static-mut-cell/counter.accept.prvb`, `litmus/static-mut-cell/any-static.accept.prvb`, `litmus/static-mut-cell/held-gives-none.accept.prvb`, `litmus/static-mut-cell/same-location.accept.prvb`, `litmus/static-mut-cell/other-static.reject.prvb`, `litmus/static-mut-cell/foreign-block.reject.prvb`, `litmus/static-mut-cell/without-globals.reject.prvb` |
| `static.mut.cell` | `litmus/static-mut-cell/counter.accept.prvb`, `litmus/static-mut-cell/page-lent.accept.prvb`, `litmus/static-mut-cell/not-released.reject.prvb`, `litmus/static-mut-cell/initial-value.reject.prvb` |
| `static.mut.init` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/unset.accept.prvb`, `litmus/static-mut-cell/initializer-calls.reject.prvb`, `litmus/static-mut-cell/linear.reject.prvb` |
| `static.align` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/aligned-past-the-limit.reject.prvb`, `litmus/static-mut-cell/static-past-the-limit.reject.prvb` |
| `mem.block.uninit` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/page-lent.accept.prvb`, `litmus/static-mut-cell/page-positive.accept.prvb`, `litmus/static-mut-cell/page-empty.reject.prvb`, `litmus/static-mut-cell/page-empty-lent.reject.prvb`, `litmus/static-mut-cell/page-empty-unused.reject.prvb` |
| `mem.block.raw` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/page-aligned.accept.prvb`, `litmus/static-mut-cell/page-inside-using.accept.prvb`, `litmus/static-mut-cell/page-unaligned.reject.prvb`, `litmus/static-mut-cell/page-size.reject.prvb`, `litmus/static-mut-cell/page-padded.reject.prvb` |

## Rules revised when built

| Rule | Revision |
|---|---|
| `static.mut` | The storage is reached only with its `StaticCell`. The `impl` it shows is that of `StaticMut<T>`. |
| `static.mut.acquire`, `static.mut.release` | Replaced by `static.mut.handle`. |
| `static.mut.model` | `StaticMut<T>` is the library cell it describes, with the compiler as its body. |
| `static.mut.globals` | "What `acquire` gives is an ordinary memory permission" reads "is a `StaticCell`". Who needs `&Globals` does not change. |
| `mem.block` | A `MemBlock` holds no proof about `N` and `ALIGN`. What entering one says does not change; it now rests on `mem.block.uninit`. |
| `types.class.literal` (RFC 0052) | A union may declare `Literal` as a struct or enum does: every payload has it. "a union" leaves the list of types without it. |
| `const.item`, `const.expr` | A constant may also be declared in an `impl`; with parameters it is one constant for each instance. The list of literals gains union literals. |
| `static.class` (RFC 0052) | A `static mut` still needs only `Discard`. The reason given, that "no handle to it is ever formed", reads "no `Static` handle", since `&NAME` is a `&StaticMut<T>`. |
| `env.fresh`, `mach.model` | Every live block is tagged by exactly one Corp, held by exactly one `Fresh`, held by exactly one `StaticCell` that is not lent, or with its static. `into_raw` and `from_raw` move a block between a cell and a `Fresh`, also one that a `using` block has lent. While a `using` block lends the bytes of a page through `get_mut`, the cell is borrowed and the `Fresh` holds them. |
| `trusted.statics` (TRUST.md) | Names `StaticMut` and `StaticCell`. A new row for `MemBlock` names `enter_inline`, `leave_inline`, `into_raw` and `from_raw`, and the refusal they rest on. |
| `core.sound.statement` | In the model `enter_inline` and `into_raw` have no execution for an `N` of 0 or a bad `ALIGN`, and the model of erasure refuses such an instance. So the statement is about programs that are built. |
| `assumed.target` (TRUST.md) | Adds that the loader aligns a static to what the target states (`static.align`). |
| `core.ctx.own`, `core.ghost.homes` | A `static mut` that has not been acquired is the home of its `StaticCell`, in place of a `PointsTo`. The storage of a `StaticCell` is the home of what its value holds. |
| `core.dyn.static`, `core.sound.trusted`, `trust.base` | "the permission" of a `static mut` reads "the `StaticCell`". |
| `X.acquire()` in chapter 14 | A call of a `StaticMut` method like any other; the row goes. |
| `core.check.static-mut` | A `static mut X: T` declares a place of type `StaticMut<T>`, which can only be borrowed with `&`; "It is not a place" goes. The core checks its initializer as a constant term. |
| `Slot<T>` and `Once<T>` in chapter 12 | The row no longer says "replacing `static mut`". |

The examples of the old rules, `litmus/static-mut/static-mut-acquire.accept.prvb`,
`static-mut-initial-value.reject.prvb` and `static-mut-not-released.reject.prvb`,
and the three of `litmus-packages/static-globals`, keep their question and
outcome. The build rewrites them to the new calls, as expectation changes.
`static-mut-no-permission.reject.prvb`, which writes `COUNT = 1`, stays a
rejection with another reason: `COUNT` is a `StaticMut<u32>`, so P0224 becomes
P0200.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Two new std types, and the constant `MemBlock::UNINIT`. A public static's type is `StaticMut<T>` to other modules. |
| Contracts, logic and proofs | `loc()` and `value()` read private fields. Two acquisitions of one static give the same location. Nothing changes in proof search. |
| Ownership and permissions | `StaticCell` is a new sealed linear value. No `PointsTo` comes from a static. |
| Erasure and runtime behavior | A static is its storage and one flag. A `StaticCell` is one pointer, and `Option<StaticCell<T>>` is as large, since the pointer is never null. `into_raw` and `from_raw` do nothing at run time. |
| Modules, compilation and caching | A static's initial bytes depend on its initializer and the constants it names. A change to them rebuilds the static and no proof. |
| C interoperability | None. No C declaration takes a `Fresh` whose origin is `INLINE` (`env.fresh`), so C is never handed a static page to free. |
| Diagnostics | Existing codes: P0227, P0311, P0312, and P0901 for a program that is not built: a static aligned to too much, or the bytes of an empty block handed out. New: P0330, an initializer that is not a constant expression. |
| Trust model and Lean model | Trusted: `acquire`, `release`, `get`, `get_mut`, `into_raw` and `from_raw`, in place of `trusted.statics`. `enter_inline` and `into_raw` also state that `N` is positive and `ALIGN` a power of two, which `MemBlock` proved before; compiling either refuses an `N` of 0, as compiling the type refuses a bad `ALIGN`. The Lean model gains the static's storage and flag. |

## Alternatives

- **A type of its own for a page's bytes**, `StaticBlock<N, ALIGN>`. Built
  and removed: it duplicated `static mut` and `MemBlock`.
- **The Heap's `Grant` as the permission.** A static's cell would then work
  with all of the Heap's operations. But the compiler would mint claims in
  one Corp's books, and it knows no Corp today.
- **`acquire` returns the value**, moved out. It copies a 1 MB page.
- **An `AllocId` for each static**, which `acquire` and `release` take. It
  repeats what the location says, at every use.
- **Run functions in initializers**, for `MemBlock::new()`. It needs an
  evaluator in the compiler that is trusted to agree with the program.
- **A literal `Uninit`, or no value at all**, for types that std marks. It is a
  second way to give a value, with a trusted trait to say who may use it. A
  constant of the type itself needs neither.
- **Every `static mut` starts uninitialized.** A holder cannot know whether an
  earlier one wrote a value, so nothing could be kept in a static between
  holders.
- **`acquire` aborts if the storage is out**, and needs `&Abort`. A caller that
  wants this writes `else { abort() }`; one that does not could not undo it.
- **`into_raw` for every type.** `from_raw` would need a proof that the
  bytes are a valid `T`, which is `transmute`'s business (RFC 0111).

## Prior art

Rust warns against references to a `static mut` and points to
`UnsafeCell`-based types such as `Mutex` and `OnceLock`, whose constructors
are `const fn`. The shape here is that of a `try_lock` whose guard is
a linear value and whose lock is a flag.

## Unresolved questions

The owner's choices left are S4 to S8 and S10 of the
[issue](../../issues/static-mut-for-every-type.md), each with a
recommendation, which this text follows.

A Proverb program has one thread today, so the flag is a plain one. The
design for threads has to say how `acquire` works between them, and which
types a static may then hold.

The build goes in this order, the Lean model before the compiler in each
step: the static, its handle and `StaticCell`; initializers that are tuples,
structs, enums and unions, and a `const` in an `impl` with parameters, neither of
which the compiler can emit yet; `into_raw` and `from_raw`; then an arena whose
first page is static. Each step is compared with the model on the exported programs and
run on every backend.
