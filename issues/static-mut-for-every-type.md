# `static mut` for every type

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-25, accepting RFC 0128 with its recommendations (PR #689)
- **Blocks:** building `static mut`; an arena whose first page is static
- **Rules:** `static.mut.handle`, `static.mut.cell`, `static.mut.init`, `static.align`, `mem.block.uninit`, `mem.block.raw`

## Question

Accept [RFC 0128](../design/rfcs/0128-static-mut-for-every-type.md): every
`static mut` hands out its storage as one linear value, and a
page for an allocator is a `static mut` that holds a `MemBlock`.

## Decisions

| | Question | Recommendation |
|---|---|---|
| S1 | A type of its own for a static's bytes | **Decided 2026-12-25 03:05Z:** no, a `static mut` of type `MemBlock` |
| S2 | How a cell is tied to its static | Its snapshot has its location, and `acquire` proves that it is the static's. The type names neither. The owner chose an `id: AllocId` parameter on 2026-12-25 02:41Z and asked at 05:42Z why it is needed. It is not: the location identifies a static |
| S3 | Whether an initializer may call functions | **Decided 2026-12-25 05:42Z:** no; that is work of its own. This replaces the choice of 04:14Z, any function that needs no permission |
| S4 | Which permission `acquire` gives | `StaticCell<T>`, its own type, which holds the pointer. It is the only thing returned as a value. `gives` takes only interchangeable permissions, and `acquire` can fail. The Heap's `Grant` would make the compiler know a Corp |
| S5 | What the name of a static stands for | A value of the std type `StaticMut<T>`, so a function can take any static by reference |
| S6 | Whether `release` needs `&Globals` | No, as `static.mut.globals` says today |
| S7 | Which types have `into_raw` and `from_raw` | Only `MemBlock`. For another type `from_raw` would need a proof that the bytes are a valid value |
| S8 | The largest alignment of a static, of either kind | 4096, which every loader honours, until a target states more |
| S9 | How a page starts | **Decided 2026-12-25 05:55Z:** like every other static, from a literal or a constant of its type. A type without one cannot be in a `static mut`. For `MemBlock` a constant `UNINIT`, which takes the proof out of the type (agreed 06:09Z) |
| S10 | How `MemBlock` can be the type of a constant | A union may declare `Literal` (RFC 0052, accepted, says none has it), if every payload has it. The other way, constants of types that are not `Literal`, would change an accepted refusal (P0262) |

## Log

### 2026-12-25, project thread "Add static and stack memory blocks"
Nikhil dropped `StaticBlock` (03:05Z) and chose S3 on a card (04:14Z).
RFC number 0128 from the coordinator.

### 2026-12-25, PR #689
A fresh adversarial review found two holes and eight smaller gaps. Fixed:
`from_raw` asks for the block's exact size and alignment; the rules say what
the snapshots of `StaticMut` and `StaticCell` contain; an initializer has
bounds and the reach of RFC 0058; the list of revised rules is complete.

### 2026-12-25, after the owner's questions
Rewritten without the `AllocId` and without functions in initializers. The
signatures type check with stand-in bodies: a counter, a page through
`into_raw` and back, and a page lent to a `using` block pass; releasing to
another static and a page of 10 bytes aligned to 16 are refused.
A static starts from a constant of its type, as the owner said at 05:55Z.

### 2026-12-25, second review
The owner agreed to the revised design at 06:09Z. A fresh review of the text
found one hole and nine gaps. Fixed: handing out the bytes of a `MemBlock` of 0
bytes is refused when the program is built, since such a block has alignment 1;
`MemBlock` may be the type of a constant (S10); the rules now state who holds a
block, what `&NAME` points to, `Discard`, and the alignment of every static.

### 2026-12-25, third review
A fresh review of the fixes alone found the rule for empty blocks sound, and
seven smaller gaps. Fixed: the rule says which programs are refused;
`MemBlock` leaves its module spec, so that `UNINIT` can name a private field; one
example was rejected for another reason than it cites.

### 2026-12-25, a simpler `acquire`
The owner asked why `acquire` returns four things (06:39Z). It now returns one:
the cell holds its pointer, and the proof comes through `gives`. `into_raw` and
`from_raw` pass the `Fresh` through `gives` and `needs`. The new signatures type
check with stand-in bodies, `let .. else` included. A fresh review of the change
found no hole.
