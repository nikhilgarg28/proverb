# RFC 0082: A sequential machine model, Corps, and the Heap

- **Status:** draft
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
It would retire chapter 9's trusted primitives `init`, `take`, `cell_ref`,
`cell_mut`, `range_at` and `range_at_mut`, and its permissions `PointsTo`
and `Uninit` (listed under Interactions). Accepting it authorizes the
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
| `foundation` crate | the machine model; the memory operations; `Corp`; `Share`; `Place`/`PlaceMut`; `Ptr::via` |
| std | `Heap` and its `Grant`; the system allocator binding; `Box`, `Vec`, `Ref`/`RefMut` |

`foundation` depends only on Core, and std on `foundation`, the way Rust's
`core` sits under `std`. Core names `foundation`'s items only by language
item (RFC 0018). Core gains no rule about heap memory.

### The machine model (`mach.model`)

Memory is a set of blocks. A block has a size, an alignment, whether it is
live, the Corp it belongs to (its *tag*), and one abstract byte per offset.
An abstract byte is uninitialized, a data byte, or the `i`-th byte of a
pointer. An address is a block and an offset, as `mem.model` says today.
The model is sequential: one thread, no atomics.

The operations are: load a value of type `T` at an address, store one,
copy `n` bytes, move `n` bytes (overlapping), and `write_bytes` (memset).
Each faults when its block is dead, the range is out of bounds, the address
is misaligned for `T`, or a load's bytes do not decode as a `T`.
Pointer arithmetic (`offset`) stays inside a block and is not a memory
operation. New blocks appear only through the environment (`env.birth`)
and the stack.

A checked program never reaches a fault. That is the adequacy theorem the
Lean model proves for any program built from the rules below.

### Values in memory (`mach.value`)

A load or a store moves a whole `T`. Layout is opaque: `size_of<T>()` and
`align_of<T>()` are constants, and the compiler generates `encode` and
`decode` for every type with one law, that `decode(encode(v)) == v`. A
program cannot observe a value's bytes in this slice. Exact layout under
`repr(C)`, byte views and transmute are the second slice.

### Corps (`corp.trait`)

```
pub trait Corp {
    type Stake: Charter;                         // what its Shares hold
    logic fn books(m: Snap<Mem>, x: Self::Stake) -> Prop;
    logic fn born(a: Addr, n: Nat) -> Self::Stake;
    logic fn born_ok(..) -> @(..);              // books still hold after a birth
}
```

A Corp's `books` relate the memory it owns (the blocks tagged with it) to
the stakes it has handed out. The Shares of RFC 0080 (`Share<C, x>`, the
renamed `Deed`) are the handed-out stakes. `foundation` defines, once, what
it means for a stake to allow an access:

- `reads<C, T>(x, a, v)`: in every memory whose `C`-blocks `C::books`
  accepts together with `x` and any compatible rest, the load of a `T` at
  `a` does not fault and returns `v`;
- `writes<C, T>(x, a, v, y)`: the store of `v` at `a` turns every such
  memory into one that `C::books` accepts with `y` and the same rest.

This is the per-step rule of the spike (`Corp.lean`'s `Triple`),
specialized to one load or one store. A Corp's books see only its own
blocks, so two Corps never constrain each other.

### Places (`place.trait`)

A cell permission that can be dereferenced implements `Place`, and one that
can be written implements `PlaceMut`:

```
pub trait Place<T: ?Discard, a: Addr> {
    type C: Corp;
    logic fn ready(self: Snap<Self>) -> Prop;
    logic fn value(self: Snap<Self>) -> Snap<T>;
    logic fn load_ok(self: Snap<Self>)
        -> @(Self::ready(self) ==> reads<Self::C, T>(held<Self::C>(self), a, Self::value(self)));
}
pub trait PlaceMut<T: ?Discard, a: Addr>: Place<T, a> {
    logic fn set(self: Snap<Self>, v: Snap<T>) -> Snap<Self>;
    logic fn store_ok(self: Snap<Self>, v: Snap<T>)
        -> @(Self::ready(self) ==> writes<Self::C, T>(held<Self::C>(self), a, v,
                                                         held<Self::C>(Self::set(self, v))));
}
```

`held<C>(s)` is the join of the stakes of every `Share<C, _>` among the
fields of `s`, at any depth. The compiler computes it from the type's
declaration, as it computes `Remains<T>` (RFC 0080). So an implementation
cannot claim more than the Shares it holds: a type with no Share has an
empty stake, and its `load_ok` cannot be proved.

### Pointers (`ptr.via`)

A `Ptr<T>` alone is an address. It can be copied, compared, offset, stored
and passed, and never dereferenced. The only access is through a
permission:

```
impl<T: ?Discard> Ptr<T> {
    fn via<a: Addr, P: Place<T, a>>(self, c: &P) -> (e: &T)
        needs(@(self.addr === a), @(P::ready(snap!(c))))
        gives(@(snap!(e) === P::value(snap!(c))))
    fn via_mut<a: Addr, P: PlaceMut<T, a>>(self, c: &mut P) -> (e: &mut T)
        needs(@(self.addr === a), @(P::ready(snap!(c))))
        gives(@(snap!(e) === P::value(snap!(c))),
              @(snap!(final!(c)) === P::set(snap!(c), snap!(final!(e)))))
}
```

They are accessors (`fn.accessor`): the place they yield borrows `c` while
it is in use. The two proofs are ordinary `needs` holes, filled by search
or passed with `#`. Both are built-in: no body, lowered to the pointer
itself, and sound by one Lean theorem for every `P` whose `load_ok` and
`store_ok` hold. `*p` is not defined on `Ptr`. Types that own a pointer and
its permission, such as `Box`, implement `Deref` with `via`.

The permission is an ordinary parameter, not a `needs` entry, because a
`Grant` is not `Fungible` (RFC 0080 `fn.contract.entries`). The address is
a logical generic parameter `a`, linked to the pointer by a proof, because
a logical type argument is never an expression such as `p.addr`
(`types.param.index`).

### The Heap (`heap.grant`)

```
union Slot<T> { Uninit, Init(T) }                 // replaces Empty/Full

#[derive(Phantom, !Discard)]
pub struct Grant<T: ?Discard, a: Addr, f: Frac> {
    pub slot: Snap<Slot<T>>,
    share: Share<Heap, ..>,                       // private: only std::heap builds one
}
```

`Grant<T, a, f>` is the right to the cell of type `T` at `a`, at fraction
`f`; `slot` says whether it holds a value and which. It is the only cell
permission (`PointsTo` and `Uninit` go). Heap implements:

- `Place<T, a>` for every `Grant<T, a, f>`, ready when `matches!(g.slot,
  Slot::Init(_))`;
- `PlaceMut<T, a>` and `PlaceMut<Slot<T>, a>` for `Grant<T, a, 1>`, the
  second to write a cell that holds nothing.

std's Heap functions are checked code over `foundation`'s operations:

```
fn init<T, a: Addr>(p: Ptr<T>, g: Grant<T, a, 1>, x: T) -> (h: Grant<T, a, 1>)
    needs(@(p.addr === a), @(matches!(g.slot, Slot::Uninit)))
    gives(@(h.slot === Slot::Init(snap!(x))))
fn take<T, a: Addr>(p: Ptr<T>, g: Grant<T, a, 1>) -> (x: T, h: Grant<T, a, 1>)
    needs(@(p.addr === a), @(matches!(g.slot, Slot::Init(_))))
    gives(@(g.slot === Slot::Init(snap!(x))), @(matches!(h.slot, Slot::Uninit)))
fn halves<T, a: Addr>(g: Grant<T, a, 1>) -> (Grant<T, a, 1/2>, Grant<T, a, 1/2>)
fn whole<T, a: Addr>(l: Grant<T, a, 1/2>, r: Grant<T, a, 1/2>) -> Grant<T, a, 1>
```

Two fractions of one cell agree on its slot, and they rejoin only for the
same address. Allocation keeps chapter 9's shape (`Allocator`, `Block`,
`SYS`): `alloc` returns a pointer, a `Block` and a `Grant` whose slot is
`Uninit`, and `free` takes them back with the slot `Uninit`. Fractions stay
in Heap for sharing that no scope bounds (shared ownership, frozen data,
later threads); a lifetime-scoped borrow is `Ref<k, T>` or `RefMut<k, T>`,
which lend a fraction (or the whole) for `k` and give it back when `k`
ends. Plain `&` and `&mut` stay place loans.

### The environment (`env.birth`)

Memory enters through trusted C declarations, as `mem.alloc.sys` has them
today. A declaration that gives a new cell permission says which Corp the
memory is born into by the permission's type. Because a Corp's permissions
are sealed (RFC 0080 `perm.struct`), such a declaration is accepted only in
the module that declares the permission's type: std's allocator binding
gives `Grant`s from `std::heap`; a device driver gives its own register
permissions; no other module can make a `Grant` out of a C pointer.

The system allocator is the default `Allocator`, and a program may name
another (as Rust's `#[global_allocator]` does); the spelling is question
M3 of the issue.

### What is trusted

| Trusted | Checked by |
|---|---|
| The machine model and its operations' lowering (load, store, `memcpy`, `memmove`, `memset`) | codegen tests and the differential tests against the Lean interpreter |
| `via`/`via_mut` | one Lean theorem: any `Place`/`PlaceMut` whose obligations hold is safe to use as a place |
| The generated `encode`/`decode` and `size_of`/`align_of` | the round-trip law in Lean; codegen tests |
| Each trusted C declaration (the allocator) | as today (chapter 11) |

The trusted std functions of `mem.trusted` other than the C declarations
and the retyping steps become checked code.

## Implementation plan

The owner's order (2026-12-18): first everything up to Heap, so `Box` and
`Vec` can be built; then transmute and its relatives, safely; then threads
and atomics.

### Phase 1: up to Heap (this RFC)

Needs M1 finished and RFC 0080 built (with `Deed` renamed `Share`).

| # | Step | Depends on | Agent-hours |
|---|---|---|---|
| 1a | Lean: move `Machine`, `Corp`, `Heap` from the spike into `lean/Proverb/Machine/`; give `CoreSpec/Exec` a byte memory so the interpreter runs the operations; adequacy and the `via` theorem | this RFC | 10-15 |
| 1b | Core: intrinsics for the operations and `via`, their signature checks in Lean and Rust with differential tests; lowering in the C, Cranelift and LLVM backends | 1a | 15-25 |
| 1c | `foundation` crate: `Mem`, `Corp`, `reads`/`writes`, `held`, `Place`/`PlaceMut`, `via` | RFC 0080 build, 1b | 10-15 |
| 1d | Opaque layout: `size_of`/`align_of`, generated `encode`/`decode` with the round-trip law | 1b | 8-12 |
| 1e | Environment: birth into the declaring module's Corp; std's system allocator binding | 1c | 4-6 |
| 1f | std `Heap`: `Grant`, its books, `Place` impls, `init`/`take`/`halves`/`whole`/`alloc`/`free` as checked code | 1c, 1d, 1e | 15-25 |
| 1g | `Ref<k, T>`/`RefMut<k, T>` over lent `Grant` fractions | 1f | 8-12 |

About 80 to 120 agent-hours in all; with three agents the critical path
(1a, 1b, 1c, 1f, 1g) is about 45 to 60. 1d and 1e run beside 1c. The main
risk is 1f: Heap's proofs are the first large proofs written in Proverb
over a logical memory, and the spike found gaps (F1 to F10 in its README)
that may need small language work. `Box` is then an experiment on top;
`Vec` needs a range permission (`Grant` over `n` cells), which this RFC
does not define.

Verification: the Lean model first, with litmus and random tests, then the
compiler, with every example in `litmus/machine/` run on the interpreter
and the backends.

### Phase 2: transmute and its relatives (a later RFC)

Exact layout under `repr(C)` (default layout stays opaque), byte views of
memory, `FromBytes`/`IntoBytes`-style marker traits derived structurally,
checked `transmute` and retyping of memory that holds nothing, slice
casts, and the strict-provenance pointer operations (`addr`, `with_addr`).
The spike's `Layout.lean` already proves that pointers cannot be forged from
bytes.

### Phase 3: threads and atomics (a later RFC)

Atomic operations with C++ orderings, sequentially consistent first, then
the weak-memory proofs of the spike (`Protocol.lean`, `Lend.lean`,
`TreiberHP.lean`).

## Rules

| Rule | Examples |
|---|---|
| `mach.model` | `litmus/machine/heap-cycle.accept.prvb` |
| `mach.value` | `litmus/machine/struct-roundtrip.accept.prvb` |
| `corp.trait` | `litmus/machine/heap-cycle.accept.prvb`, `litmus/machine/place-own-wrapper.accept.prvb` |
| `place.trait` | `litmus/machine/place-own-wrapper.accept.prvb`, `litmus/machine/place-without-proof.reject.prvb` |
| `ptr.via` | `litmus/machine/via-read-write.accept.prvb`, `litmus/machine/star-on-ptr.reject.prvb`, `litmus/machine/via-mut-half.reject.prvb` |
| `heap.grant` | `litmus/machine/heap-cycle.accept.prvb`, `litmus/machine/halves-read.accept.prvb`, `litmus/machine/read-after-take.reject.prvb`, `litmus/machine/free-while-init.reject.prvb` |
| `env.birth` | `litmus/machine/birth-own-permission.accept.prvb`, `litmus/machine/birth-foreign-grant.reject.prvb` |

`mach.model`, `mach.value` and `corp.trait` describe meaning rather than
draw a line between programs, so they have accepting examples only. New
codes: P0288 (`*` on a `Ptr`), P0289 (a `Place` implementation without its
proof) and P0290 (a trusted declaration that gives another module's
permission), all planned.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Slot<T>`'s variants become `Uninit` and `Init(T)` (the example in `types.union`). `Ptr<T>` gains `via`/`via_mut` and has no `*`. |
| Contracts, logic and proofs | `held` is a new compiler-computed logic fn, like `Remains<T>`. `reads`/`writes` are logic fns of `foundation`. |
| Ownership and permissions | `Grant<T, a, f>` replaces `PointsTo` and `Uninit`; `Range`, `UninitRange` and `UninitCells` wait for the range permission that `Vec` needs. `Block` and `Allocator` keep their shape. |
| Erasure and runtime behavior | Grants are `Phantom` and erase. `via` lowers to the pointer. Loads and stores lower to the target's loads and stores. |
| Modules, compilation and caching | A new crate, `foundation`, under std. |
| C interoperability | `env.birth` restricts which module a trusted declaration giving a sealed permission may be in. |
| Diagnostics | P0288, P0289, P0290 (planned). |
| Trust model and Lean model | Removes the trusted `init`, `take`, `cell_ref`, `cell_mut`, `range_at`, `range_at_mut`; adds the machine model, `via` and the generated layout functions (table above). TRUST.md changes with the build. |

Rules of chapter 9 this RFC would retire or revise when built (they stay in
force until then): `mem.deeds`, `mem.frac` (moves to `heap.grant`),
`mem.class`, `mem.cell.owns` (a Grant's value holds what it holds, as
today), `mem.vacate`, `mem.abandon`, `mem.trusted`, and the examples of
`mem.alloc.sys` and `mem.alloc.trait` (renamed permissions). `mem.retype`,
`mem.derived` and the range operations wait for phase 2 and the range
permission.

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

- **M1.** The spelling of `Place`'s obligations (the `load_ok`/`store_ok`
  members above, or contracts on hidden members). Blocks 1c.
- **M2.** Whether `held` is the right way to stop an implementation
  claiming stakes it does not hold, or whether `Place` should name a field.
  Blocks 1c.
- **M3.** How a program names its allocator. Blocks 1e.
- **M4.** The range permission `Vec` needs (a `Grant` over `n` cells, with
  `Seq` state). Blocks `Vec`, not this RFC's build.
