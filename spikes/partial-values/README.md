# Conversions of partial values on PR 994

Trials for Steps 6 to 8 of [the plan](../../issues/partial-values.md), run on
2026-12-31 on the branch of PR 994 at `ff001a3ab4`, on a Mac. They don't check on
`main`, which has no `reinterprets`.

Programs that import `slot_image` need this below `Slot` in `std/heap/heap.prvb`,
which is the function of `partial.slot.convert` without its Lean proof:

```proverb-loose
#[attr(Erase)]
pub trusted "a filled slot stores its value at offset 0, and nothing else"
fn slot_image<T: ?Discard + ?Send>()
    gives(
        @(forall |x: Snap<T>| foundation::mem::reinterprets<Slot<T>, T>(Slot::Init(x), x)),
        @(forall |x: Snap<T>| foundation::mem::reinterprets<T, Slot<T>>(x, Slot::Init(x))),
    );
```

| Program | Result |
|---|---|
| `uninit-array` | A generic function turns `[Slot<P>; N]`, each slot filled by its own `uninit()`, into `[P; N]`. Returns 42 |
| `finish-array` | `[Slot<T>; N]` to `[T; N]` for any `T` and `N`. Returns 42 |
| `view-slice`, `view-slice-of-units` | `&[Slot<T>]` as `&[T]` at `[u8; 3]` and `[(); 3]`. The count stays 2. Return 42 |
| `lend-slot`, `lend-slice` | `&mut Slot<T>` as `&mut T`, and `&mut [Slot<u32>]` as `&mut [u32]` with the maps given. Check |
| `finish-struct`, `struct-for-all-values` | A struct from its partial form, for one value and for all. Check |
| `reject-empty`, `reject-unknown`, `reject-field-without-proof` | Refused with P0312, as they must be |
| `open-struct-without-repr-c` | Refused with P0312. Piece C makes it pass |
| `open-layout-of-generic-slot` | Refused with P0312. Piece A makes it pass |
| `open-box` | Refused with P0312. Piece F makes it pass |

Those that run were run on C and Cranelift, not on LLVM.
