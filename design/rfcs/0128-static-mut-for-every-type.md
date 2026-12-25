# RFC 0128: `static mut` for every type

- **Status:** draft
- **Issue:** issues/static-mut-for-every-type.md
- **Supersedes:** none

## Summary

Every `static mut` works one way. `acquire` hands out a pointer to the
storage and a linear value, the right to it; `release` takes both back. The
right to a `static mut NAME: T` is a `StaticCell<T, a>`, and the storage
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
questioned both on 2026-12-25, and this text has neither. It has not been
reviewed since. A `MemBlock` without its proof was tried in std: std builds, and
the two arena programs that start on one give the same results.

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
    let Some((_a, p, mut cell, _at)) = COUNT.acquire() else { return None; };
    let n = cell.get(p).wrapping_add(1);
    cell.get_mut(p) = n;
    COUNT.release(p, cell);
    Some(n)
}
```

`cell` is linear, so a path that forgets to release does not compile.
Releasing to another static does not either: nothing shows that the location
is that static's. `_a` and `_at` are that location and its proof. They have no
run-time form, and `release` finds the proof in scope.

### Signatures

```
// std::mem
pub struct StaticMut<T> { at: Snap<Loc>, .. }

impl<T> StaticMut<T> {
    pub logic fn loc(self) -> Loc;

    pub fn acquire(&self) -> Option<(
        a: Loc,
        p: Ptr<T>,
        cell: StaticCell<T, a>,
        at: @(p.loc() === a && a === self.loc()),
    )>
        needs(&Globals);

    pub fn release<a: Loc>(&self, p: Ptr<T>, cell: StaticCell<T, a>)
        needs(@(p.loc() === a && a === self.loc()));
}

#[derive(Phantom, !Discard)]
pub struct StaticCell<T, a: Loc> { value: Snap<T>, .. }

impl<T, a: Loc> StaticCell<T, a> {
    pub logic fn value(self: Snap<Self>) -> Snap<T>;

    pub fn get(&self, p: Ptr<T>) -> (e: &T)
        needs(@(p.loc() === a))
        gives(@(snap!(e) === self.value()));

    pub fn get_mut(&mut self, p: Ptr<T>) -> (e: &mut T)
        needs(@(p.loc() === a))
        gives(@(snap!(e) === self.value()),
              @(snap!(final!(self)).value() === snap!(final!(e))));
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

`acquire` returns the cell and does not list it in `gives`. It may give
nothing, and `gives` has no way to say so. And a cell knows the value in its
storage, so two cells of one type are not interchangeable, which every entry
of `gives` must be (`Fungible`).

`T` is any type a static may have, so it is `Discard` (`static.class`). The
value left in the storage when the program ends is not dropped.

### A page

```
impl<const N: usize, const ALIGN: usize> MemBlock<N, ALIGN> {
    pub fn into_raw<a: Loc>(p: Ptr<Self>, cell: StaticCell<Self, a>) -> (
        q: Ptr<u8>,
        block: Fresh<a, N, ALIGN, INLINE>,
        raw: @(q.loc() === a && aligned(a, ALIGN) && is_pow2(ALIGN)),
    )
        needs(@(p.loc() === a), @(layout_size<Self>() === N));

    pub fn from_raw<a: Loc>(q: Ptr<u8>, block: Fresh<a, N, ALIGN, INLINE>) -> (
        p: Ptr<Self>,
        cell: StaticCell<Self, a>,
        at: @(p.loc() === a),
    )
        needs(
            @(q.loc() === a && aligned(a, ALIGN) && N > 0),
            @(layout_size<Self>() === N),
            @(layout_align<Self>() === ALIGN),
        );
}
```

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
shows that its location is one's. It goes back by `into_raw`, and the `using`
block takes its bytes at its end.

A static's alignment comes from the program loader, and old loaders align to
a page at most. So a static is aligned to at most 4096 (`static.mut.align`),
until a target states more.

A program that wants the page only for one block can write
`using<b> cell.get_mut(p) as q { .. }` and needs neither function. They are
for a page that is kept across functions, or for the whole run.

### Initial values

A `static mut` starts with a constant expression, as a `const` and a `static`
do: a number, `None`, a table, a struct of these. It calls no function, and
the compiler runs none. A type with no such value cannot be in a `static mut`
directly. `Option<T>` can, starting as `None`.

A page's value is a constant of `MemBlock`:

```
struct MemBlock<const N: usize, const ALIGN: usize> { bytes: Slot<[u8; N]> }

impl<const N: usize, const ALIGN: usize> MemBlock<N, ALIGN> {
    pub const UNINIT: Self = MemBlock { bytes: Slot::Uninit };
}
```

Today a `MemBlock` also holds a proof that `N` is positive and `ALIGN` a power
of two, and `new()` asks for it. No constant for every `N` and `ALIGN` could
have such a proof, so it goes:

- `ALIGN`: a program with a `MemBlock` whose alignment is not a power of two
  is not built (`layout.repr.align`). So whoever is lent the bytes may be told
  that it is one, as they are told today that the bytes are aligned.
- `N`: whoever needs a positive size proves it. With a number in the type the
  proof is found without being written.

Unwritten bytes take no room in the executable. Nothing about a value in a
`static mut` reaches a proof: `acquire` cannot say what an earlier holder
left.

Functions in initializers are left to a design of their own (RFC 0058). If one
is accepted, a static can use it, and nothing here changes.

## Rules

| Rule | Examples |
|---|---|
| `static.mut.handle` | `litmus/static-mut-cell/counter.accept.prvb`, `litmus/static-mut-cell/any-static.accept.prvb`, `litmus/static-mut-cell/held-gives-none.accept.prvb`, `litmus/static-mut-cell/other-static.reject.prvb`, `litmus/static-mut-cell/foreign-block.reject.prvb`, `litmus/static-mut-cell/without-globals.reject.prvb` |
| `static.mut.cell` | `litmus/static-mut-cell/counter.accept.prvb`, `litmus/static-mut-cell/page-lent.accept.prvb`, `litmus/static-mut-cell/not-released.reject.prvb`, `litmus/static-mut-cell/initial-value.reject.prvb` |
| `static.mut.init` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/unset.accept.prvb`, `litmus/static-mut-cell/initializer-calls.reject.prvb` |
| `static.mut.align` | `litmus/static-mut-cell/aligned-past-the-limit.reject.prvb` |
| `mem.block.uninit` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/page-lent.accept.prvb` |
| `mem.block.raw` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/page-aligned.accept.prvb`, `litmus/static-mut-cell/page-unaligned.reject.prvb`, `litmus/static-mut-cell/page-size.reject.prvb` |

## Rules revised when built

| Rule | Revision |
|---|---|
| `static.mut` | The storage is reached only with its `StaticCell`. The `impl` it shows is that of `StaticMut<T>`. |
| `static.mut.acquire`, `static.mut.release` | Replaced by `static.mut.handle`. |
| `static.mut.model` | `StaticMut<T>` is the library cell it describes, with the compiler as its body. |
| `static.mut.globals` | "What `acquire` gives is an ordinary memory permission" reads "is a `StaticCell`". Who needs `&Globals` does not change. |
| `mem.block` | A `MemBlock` holds no proof. Entering one says that `a` is aligned to `ALIGN` and that `ALIGN` is a power of two, and no longer that `N` is positive. |
| `env.fresh`, `mach.model` | Every live block is tagged by exactly one Corp, held by exactly one `Fresh`, or the storage of a `static mut`. The storage is with the static, or out as exactly one `StaticCell`, or, after `into_raw`, held by its `Fresh`. |
| `core.ctx.own`, `core.ghost.homes` | A `static mut` that has not been acquired is the home of its `StaticCell`, in place of a `PointsTo`. The storage of a `StaticCell` is the home of what its value holds. |
| `core.dyn.static`, `core.sound.trusted`, `trust.base` | "the permission" of a `static mut` reads "the `StaticCell`". |
| `X.acquire()` in chapter 14 | A call of a `StaticMut` method like any other; the row goes. |
| `core.check.static-mut` | A `static mut X: T` declares a constant of type `StaticMut<T>` and the storage for a `T`. The core checks its initializer as a constant term. |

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
| Erasure and runtime behavior | A static is its storage and one flag. `StaticCell`, `into_raw` and `from_raw` have no run-time form. |
| Modules, compilation and caching | A static's initial bytes depend on its initializer and the constants it names. A change to them rebuilds the static and no proof. |
| C interoperability | None. No C declaration takes a `Fresh` whose origin is `INLINE` (`env.fresh`), so C is never handed a static page to free. |
| Diagnostics | Existing codes: P0224, P0311, P0312, and P0901 for an initializer that calls a function and a static aligned to too much. |
| Trust model and Lean model | Trusted: `acquire`, `release`, `get`, `get_mut`, `into_raw` and `from_raw`, in place of `trusted.statics`. `enter_inline` also states that `ALIGN` is a power of two, which `MemBlock` proved before. The Lean model gains the static's storage and flag. |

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

The owner's choices left are S4 to S9 of the
[issue](../../issues/static-mut-for-every-type.md), each with a
recommendation, which this text follows.

A Proverb program has one thread today, so the flag is a plain one. The
design for threads has to say how `acquire` works between them, and which
types a static may then hold.

The build goes in this order, the Lean model before the compiler in each
step: the static, its handle and `StaticCell`; `let .. else` over a tuple
that holds a proof, which the compiler does not support yet; initializers that are
tuples, structs, enums and unions, and a `const` in an `impl` with parameters,
neither of which the compiler can emit yet; `into_raw` and `from_raw`; then an arena whose first page is
static. Each step is compared with the model on the exported programs and
run on every backend.
