# `static mut` for every type

- **Kind:** decision
- **Status:** open
- **Blocks:** building `static mut`; an arena whose first page is static
- **Rules:** `static.mut.handle`, `static.mut.cell`, `static.mut.init`, `static.mut.align`, `mem.block.raw`

## Question

Accept [RFC 0128](../design/rfcs/0128-static-mut-for-every-type.md): every
`static mut` hands out its storage as a pointer and a linear value, and a
page for an allocator is a `static mut` that holds a `MemBlock`.

## Decisions

| | Question | Recommendation |
|---|---|---|
| S1 | A type of its own for a static's bytes | **Decided 2026-12-25 03:05Z:** no, a `static mut` of type `MemBlock` |
| S2 | How the permission's type names its static | **Decided 2026-12-25 02:41Z:** by an `id: AllocId` parameter with a proof that it is the static's, so no logic fn stands in a type |
| S3 | Whether an initializer may call functions | **Decided 2026-12-25 04:14Z:** any function that needs no permission. The rule leaves out functions imported from C, which the compiler cannot run |
| S4 | Which permission `acquire` gives | `StaticCell<T, a, id>`, its own type. The Heap's `Grant` would make the compiler know a Corp |
| S5 | What the name of a static stands for | A value of the std type `StaticMut<T>`, so a function can take any static by reference |
| S6 | Whether `release` needs `&Globals` | No, as `static.mut.globals` says today |
| S7 | Which types have `into_raw` and `from_raw` | Only `MemBlock`. For another type `from_raw` would need a proof that the bytes are a valid value |
| S8 | The largest alignment of a `static mut` | 4096, which every loader honours, until a target states more |

## Log

### 2026-12-25, project thread "Add static and stack memory blocks"
Nikhil dropped `StaticBlock` (03:05Z) and chose S3 on a card (04:14Z).
RFC number 0128 from the coordinator.

### 2026-12-25, PR #689
A fresh adversarial review found two holes and eight smaller gaps. Fixed:
`from_raw` asks for the block's exact size and alignment; the rules say what
the snapshots of `StaticMut` and `StaticCell` contain; an initializer has
bounds and the reach of RFC 0058; the list of revised rules is complete.
