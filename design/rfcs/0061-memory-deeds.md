# RFC 0061: The memory vocabulary of `std::mem`

- **Status:** draft
- **Issue:** issues/memory-deeds.md
- **Supersedes:** none

## Summary

Chapter 9 names the memory permissions (`PointsTo`, `Uninit`, `Range`,
`UninitRange`, `UninitCells`), the address type `Addr`, the pointer's
logical address `p.addr`, fractions and the trusted primitives of
`mem.trusted`. Chapter 8 (`perm.state`) shows `PointsTo` as a permission
record over a deed of a `Heap` charter. None of these is declared in
`std`, and several are not defined anywhere: there is no definition of
`Addr`, `CellId`, `Frac`, `Heap`, `cell_asset` or `cell`, and
`with_cell` (`mem.lend`) uses a permission `Cell<T>(a)` that the deed
table does not list.

This RFC defines them, so that `std::mem` can declare its primitives and
a program can make a `Ptr<T>` that holds a value. It decides the open
points as issue `issues/memory-deeds.md` lists them (M1-M6). Accepting
it authorizes the chapter 8 and chapter 9 text below and the
declarations in `std/mem`. It does not change what any primitive does.

Nothing here has been run. It is a draft: the owner has not decided M1-M6.

## Motivation

A trait value whose hidden type is behind a pointer is built from a
`Ptr<S>` (RFC 0012). Today no source program can make one, because
`std::mem` declares no way to make a `Ptr` with a value in it:

```proverb
fn boxed<S: Show>(x: S) -> Any<|S: Show| -> Owned<S>> {
    let raw = alloc_for::<S>();          // aligned_alloc, then as_cells
    init(raw.ptr, x) # (raw.cell);       // Uninit<S> -> PointsTo<S>
    Any(Owned { ptr: raw.ptr, cell: .. })
}
```

Every name in that body except `Any` is chapter 9's. They cannot be
declared until the vocabulary they mention is defined.

## Design

### Addresses and cell identities (M1)

```proverb
// std::mem
#[derive(Logical, Copy)]
pub struct Addr { block: Nat, offset: Nat }      // fields private: opaque
#[derive(Logical, Copy)]
pub struct CellId { origin: Nat, slot: Nat }     // fields private: opaque

impl Addr {
    pub logic fn null() -> Addr;                 // `Addr::NULL` of mem.model
}
```

The fields are private, so outside `std::mem` an `Addr` can only be
compared and passed on (`mem.model`: no casts between pointers and
integers). Logic inside `std::mem` uses them to state `offset`.

### The logical view of a pointer (M2)

`Ptr<T>` stays a builtin (`mod.std.builtin`). Its model is a
`std::mem::Loc`:

```proverb
#[derive(Logical, Copy)]
pub struct Loc { pub addr: Addr, pub id: CellId }
```

`p.addr` and `p.id` in logic are fields of `p`'s model, so the
spec's `PointsTo<T>(p.addr, 1)` is written as it is today. The
identity index that chapter 9's short notation leaves out is `p.id`.

### Fractions (M3)

```proverb
#[derive(Logical, Copy)]
pub struct Frac { num: Nat, exp: Nat }   // num / 2^exp, with 0 < num <= 2^exp
```

Fractions are dyadic. `halves` and `whole` (`mem.frac`) are the only
split and rejoin the spec names, and they stay within dyadic values, so
equality of fractions is decidable by normal form. `Frac::one()` is the
writable fraction.

### The heap charter (M4)

`perm.define` says every permission is defined from `Deed` by a charter.
The memory permissions share one `Heap` charter (`core.ghost.heap`). Its
value maps each cell identity to the cell's address, fraction and
contents. The contents of cells of different types are logical values
of different types, so the map needs one type for them:

```proverb
pub struct Heap { cells: Map<CellId, Part> }        // charter value
pub enum Part { Full(Addr, Frac, Stored), Empty(Addr) }
pub type Stored = Any<|S| -> Snap<S>>;              // a logical trait value
```

`Stored` is a logical trait value (RFC 0012, RFC 0022: held in L, model
opaque). `cell(a, f, v)` packs `v: Snap<T>` as `Stored`.

```proverb
perm PointsTo<T: ?Discard>(id: CellId, a: Addr, frac: Frac) {
    value: Snap<T>,
    deed: Deed<Heap>(heap_asset(), cell(id, a, frac, value)),
}
perm Uninit<T: ?Discard>(id: CellId, a: Addr) {
    deed: Deed<Heap>(heap_asset(), empty(id, a)),
}
```

There is one heap asset (`heap_asset()`, trusted), not an asset per
cell, so `perm.state`'s `cell_asset(id)` becomes `heap_asset()` and the
identity moves into the stake.

### `with_cell` (M5)

`Cell<T>(a)` in `mem.lend` and `fn.closure.result` is
`PointsTo<T>(a, 1)`, the whole writable cell. Both rules are reworded, and
the planned name `Cell` goes away.

### The trusted primitives (M6)

Each primitive of `mem.trusted` is declared in `std/mem/mem.prvb` as a
trusted function, with the contract chapter 9 gives, in the form
`std/lifetime` already uses:

```proverb
trusted "Init fills an uninitialized cell"
pub fn init<T: ?Discard>(p: Ptr<T>, x: T)
    needs(Uninit<T>(p.id, p.addr))
    gives(filled: PointsTo<T>(p.id, p.addr, Frac::one()), @(filled.value === snap(x)));
```

The first declarations are `init`, `take`, `cell_ref`, `cell_mut`,
`offset`, `cast` and the C allocation functions of `mem.alloc.sys`. They
need no closures. `with_cell` needs closures with dependent types
(`fn.closure.result`), which are not built yet.

## Rules

| Rule | Examples |
|---|---|
| `mem.model` | to be written |
| `mem.deeds` | to be written |
| `mem.frac` | to be written |
| `mem.lend` | to be written |
| `perm.state` | to be written |
| `fn.closure.result` | to be written |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Ptr<T>`'s model is `Loc`; `p.addr` and `p.id` are logical field reads |
| Contracts, logic and proofs | Fractions are dyadic and decidable; `Stored` needs logical trait values |
| Ownership and permissions | Memory permissions are permission records over one `Heap` deed (`perm.define`) |
| Erasure and runtime behavior | None: every new item is logical or trusted; primitives keep chapter 9's runtime meaning |
| Modules, compilation and caching | New items in `std::mem`; planned names `Cell`, `PointsTo`, ... become declarations |
| C interoperability | `aligned_alloc` and `free` of `mem.alloc.sys` are declared as written |
| Diagnostics | None new |
| Trust model and Lean model | `core.sound.trusted` is unchanged: the same primitives are trusted; the heap charter's laws are proved in std |

## Alternatives

- **Trusted opaque permission families** instead of records over `Heap`
  (M4 (c)). Smaller, but contradicts `perm.define` and leaves the heap
  ledger of `core.ghost.heap` without a definition.
- **One charter per element type** (M4 (b)). Avoids `Stored`, but
  `core.ghost.heap` names one heap charter, and retyping
  (`mem.retype`) would move authority between charters.
- **Rational fractions** (M3 (b)). More general, but equality needs
  normalization and nothing in chapter 9 splits other than in halves.
- **A new `Cell` permission** for lent locals (M5 (b)). One more deed with
  no rule that differs from `PointsTo` at fraction one.

## Prior art

Iris and VeriFast define points-to with fractional permissions over a
heap resource algebra. Iris uses discardable fractions over `Qp`; Viper
and VeriFast use rationals. Prusti and Verus keep raw points-to as a
built-in, as M4 (c) would.

## Unresolved questions

M1-M6 in `issues/memory-deeds.md`, each with a recommendation. The
build order once accepted: `Addr`, `CellId`, `Loc`, `Frac` and the
`Heap` charter in std (agent 5); `Ptr`'s model and `p.addr` in the typer
(agent 2); trusted primitives lowered to Core intrinsics (agents 3 and
4); `with_cell` after closures.
