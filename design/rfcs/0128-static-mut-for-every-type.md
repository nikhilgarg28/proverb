# RFC 0128: `static mut` for every type

- **Status:** draft
- **Issue:** issues/static-mut-for-every-type.md
- **Supersedes:** none

## Summary

Every `static mut` works one way. `acquire` hands out a pointer to the
storage and a linear value, the right to it; `release` takes both back. The
right to a `static mut NAME: T` is a `StaticCell<T, a, id>`, and the storage
always holds a valid `T`. A page for an allocator is a `static mut` that
holds a `MemBlock` (RFC 0090), whose permission `into_raw` and `from_raw`
exchange for a `Fresh` over its bytes and back. The initializer of a
`static mut` may call functions.

This revises `static.mut`, `static.mut.acquire` and `static.mut.release`,
which give and take a `PointsTo` that no program names. The compiler builds
no `static mut` today, so no program that runs changes. Accepting this
authorizes the build.

The signatures below were type checked with the compiler of PR 463's
branch, with stand-in bodies and an ordinary struct in place of the static.
No example of this RFC has run. A fresh adversarial review of the first draft
found two holes, both fixed here: `from_raw` did not ask for the exact size,
and the text did not say what the snapshots of the two types contain.

## Motivation

An arena wants a first page that costs no system call. A static is one:

```
static mut POOL: MemBlock<65536, 4096> = MemBlock::new();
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
    let id: AllocId = COUNT.id();
    let Some((a, p, mut cell, at)) = COUNT.acquire<id>() else { return None; };
    let n = cell.get(p).wrapping_add(1);
    cell.get_mut(p) = n;
    COUNT.release(p, cell);
    Some(n)
}
```

`cell` is linear, so a path that forgets to release does not compile.
Releasing to another static does not either: nothing shows that `id` is that
static's.

### Signatures

```
// std::mem
pub struct StaticMut<T> { key: Snap<Nat>, .. }

impl<T> StaticMut<T> {
    pub logic fn id(self) -> AllocId;

    pub fn acquire<id: AllocId>(&self) -> Option<(
        a: Loc,
        p: Ptr<T>,
        cell: StaticCell<T, a, id>,
        at: @(p.loc() === a),
    )>
        needs(&Globals, @(id === self.id()));

    pub fn release<a: Loc, id: AllocId>(&self, p: Ptr<T>, cell: StaticCell<T, a, id>)
        needs(@(p.loc() === a), @(id === self.id()));
}

#[derive(Phantom, !Discard)]
pub struct StaticCell<T, a: Loc, id: AllocId> { value: Snap<T>, .. }

impl<T, a: Loc, id: AllocId> StaticCell<T, a, id> {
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
`StaticMut` had none, every static would have the same id.

The id is what makes `release` safe. The compiler gives each static its own
key, and nothing shows a program what it is. `Fresh` already
carries such an origin, so the id goes with a page through an arena and the
Heap and comes back unchanged.

`T` is any type a static may have, so it is `Discard` (`static.class`). The
value left in the storage when the program ends is not dropped.

### A page

```
impl<const N: usize, const ALIGN: usize> MemBlock<N, ALIGN> {
    pub fn into_raw<a: Loc, id: AllocId>(p: Ptr<Self>, cell: StaticCell<Self, a, id>) -> (
        q: Ptr<u8>,
        block: Fresh<a, N, ALIGN, id>,
        raw: @(q.loc() === a && aligned(a, ALIGN) && N > 0 && is_pow2(ALIGN)),
    )
        needs(@(p.loc() === a), @(layout_size<Self>() === N));

    pub fn from_raw<a: Loc, id: AllocId>(q: Ptr<u8>, block: Fresh<a, N, ALIGN, id>) -> (
        p: Ptr<Self>,
        cell: StaticCell<Self, a, id>,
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

A `StaticCell` made from another allocator's `Fresh` covers that whole block.
Its id is that allocator's, so no static takes it, and `into_raw` gives back
the same `Fresh`.

A static's alignment comes from the program loader, and old loaders align to
a page at most. So a static is aligned to at most 4096 (`static.mut.align`),
until a target states more.

A program that wants the page only for one block can write
`using<b> cell.get_mut(p) as q { .. }` and needs neither function. They are
for a page that is kept across functions, or for the whole run.

### Initial values

`MemBlock::new()` is a call, and `const.expr` allows none. `static.mut.init`
does, for a `static mut` only.

A `const` or a `static` has a value that proofs know, so whatever computes
that value has to be trusted or checked again. Nothing is known of the value
in a `static mut` (`static.mut.cell`): `acquire` cannot say what an earlier
holder left. So it is enough that the initializer type checks as a function
that returns `T`. That also covers a type whose values hold proofs, as
`MemBlock` does. What is trusted is that the compiler runs the function as
the program would and lays the value out as the type says. If it did not, a
value that holds a proof could be read back with the proof false.

RFC 0058 (draft) states how the compiler runs code: what it may reach, what
the compiler supplies and how long it may run. `static.mut.init` uses the
same rules and bounds. It differs in two points, and for a `static mut` this
RFC's rule holds: the type need not be `Literal`, and the initializer does
not hold `&Abort`.

The first build runs calls whose bodies build a value directly: literals,
constants, operators, `let`, and calls of the same kind. It reports a loop or
a branch as not supported yet. The evaluator of RFC 0058 removes that limit.
Bytes that the value leaves uninitialized take no room in the executable.

The owner's decision is "any function that needs no permission". A function
imported from C may need none and still cannot run in the compiler, so the
rule leaves it out.

## Rules

| Rule | Examples |
|---|---|
| `static.mut.handle` | `litmus/static-mut-cell/counter.accept.prvb`, `litmus/static-mut-cell/any-static.accept.prvb`, `litmus/static-mut-cell/held-gives-none.accept.prvb`, `litmus/static-mut-cell/other-static.reject.prvb`, `litmus/static-mut-cell/foreign-block.reject.prvb`, `litmus/static-mut-cell/without-globals.reject.prvb` |
| `static.mut.cell` | `litmus/static-mut-cell/counter.accept.prvb`, `litmus/static-mut-cell/page-lent.accept.prvb`, `litmus/static-mut-cell/not-released.reject.prvb`, `litmus/static-mut-cell/initial-value.reject.prvb` |
| `static.mut.init` | `litmus/static-mut-cell/initializer-calls.accept.prvb`, `litmus/static-mut-cell/initializer-needs-permission.reject.prvb`, `litmus/static-mut-cell/initializer-unproved.reject.prvb`, `litmus/static-mut-cell/initializer-reaches-c.reject.prvb`, `litmus/static-mut-cell/initializer-never-ends.reject.prvb` |
| `static.mut.align` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/aligned-past-the-limit.reject.prvb` |
| `mem.block.raw` | `litmus/static-mut-cell/page.accept.prvb`, `litmus/static-mut-cell/page-aligned.accept.prvb`, `litmus/static-mut-cell/page-unaligned.reject.prvb`, `litmus/static-mut-cell/page-size.reject.prvb` |

## Rules revised when built

| Rule | Revision |
|---|---|
| `static.mut` | The storage is reached only with its `StaticCell`. The `impl` it shows is that of `StaticMut<T>`. |
| `static.mut.acquire`, `static.mut.release` | Replaced by `static.mut.handle`. |
| `static.mut.model` | `StaticMut<T>` is the library cell it describes, with the compiler as its body. |
| `static.mut.globals` | "What `acquire` gives is an ordinary memory permission" reads "is a `StaticCell`". Who needs `&Globals` does not change. |
| `const.expr` | The initializer of a `static mut` may also call functions (`static.mut.init`). |
| `env.fresh`, `mach.model` | Every live block is tagged by exactly one Corp, held by exactly one `Fresh`, or the storage of a `static mut`. The storage is with the static, or out as exactly one `StaticCell`, or, after `into_raw`, held by its `Fresh`. |
| `core.ctx.own`, `core.ghost.homes` | A `static mut` that has not been acquired is the home of its `StaticCell`, in place of a `PointsTo`. The storage of a `StaticCell` is the home of what its value holds. |
| `core.dyn.static`, `core.sound.trusted`, `trust.base` | "the permission" of a `static mut` reads "the `StaticCell`". |
| `X.acquire()` in chapter 14 | A call of a `StaticMut` method like any other; the row goes. |
| `core.check.static-mut` | A `static mut X: T` declares a constant of type `StaticMut<T>` and the storage for a `T`. The core checks its initializer as the body of a function with no parameters. |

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
| Types and interfaces | Two new std types. A public static's type is `StaticMut<T>` to other modules. |
| Contracts, logic and proofs | `id()` and `value()` read private fields. Nothing shows that two acquisitions give the same location. Nothing changes in proof search. |
| Ownership and permissions | `StaticCell` is a new sealed linear value. No `PointsTo` comes from a static. |
| Erasure and runtime behavior | A static is its storage and one flag. `StaticCell`, `into_raw` and `from_raw` have no run-time form. |
| Modules, compilation and caching | A static's initial bytes depend on the bodies its initializer calls. A change to one of them rebuilds the static and no proof. |
| C interoperability | None. A trusted C declaration that takes or gives a `Fresh` asserts that the origin it names is its own allocator's. One that names a static's id is false, as is one that names another allocator's. |
| Diagnostics | Existing codes: P0224, P0311, P0312, and P0901 for an initializer that cannot run and a static aligned to too much. |
| Trust model and Lean model | Trusted: `acquire`, `release`, `get`, `get_mut`, `into_raw` and `from_raw`, in place of `trusted.statics`; and a new entry, `trusted.static-init`, that the compiler runs an initializer as the program would and places its value in the type's layout. The Lean model gains the static's storage and flag, and runs the initializer. |

## Alternatives

- **A type of its own for a page's bytes**, `StaticBlock<N, ALIGN>`. Built
  and removed: it duplicated `static mut` and `MemBlock`.
- **The Heap's `Grant` as the permission.** A static's cell would then work
  with all of the Heap's operations. But the compiler would mint claims in
  one Corp's books, and it knows no Corp today.
- **`acquire` returns the value**, moved out. It copies a 1 MB page.
- **Wait for RFC 0058** for calls in an initializer. As drafted it still
  refuses `MemBlock::new()`, since the type holds a proof.
- **`into_raw` for every type.** `from_raw` would need a proof that the
  bytes are a valid `T`, which is `transmute`'s business (RFC 0111).

## Prior art

Rust warns against references to a `static mut` and points to
`UnsafeCell`-based types such as `Mutex` and `OnceLock`, whose constructors
are `const fn`. The shape here is that of a `try_lock` whose guard is
a linear value and whose lock is a flag.

## Unresolved questions

The owner's choices left are S4 to S8 of the
[issue](../../issues/static-mut-for-every-type.md), each with a
recommendation, which this text follows.

A Proverb program has one thread today, so the flag is a plain one. The
design for threads has to say how `acquire` works between them, and which
types a static may then hold.

The build goes in this order, the Lean model before the compiler in each
step: the static, its handle and `StaticCell`; `let .. else` over a tuple
that holds a proof, which the compiler does not support yet; calls in the
initializer; `into_raw` and `from_raw`; then an arena whose first page is
static. Each step is compared with the model on the exported programs and
run on every backend.
