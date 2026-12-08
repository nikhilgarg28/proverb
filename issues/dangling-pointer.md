# Choices for a pointer to no cell

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0021; `Vec::new` and every container that starts without an allocation
- **Rules:** `mem.ptr.dangling`, `types.ptr`, `mem.model`, `mem.cell.identity`, `mem.empty`, `mem.alloc.block`, `mem.trusted`

## Question

[RFC 0021](../design/rfcs/0021-dangling-pointer.md) proposes
`Ptr::dangling<T>()`. It answers V2 of
[sequences-constants-vec](sequences-constants-vec.md), where the owner
chose `Ptr::dangling` in an RFC of its own.

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | Where does a container that has not allocated get its pointer? Blocks `Vec::new` | A trusted `Ptr::dangling<T>()`: aligned, not null, reaching no cell. Or `Option<Ptr<T>>` in the container, with a case in every access and proof. Or `new` allocates and may fail | `Ptr::dangling`, already the owner's choice for V2. The trust it adds is what this issue asks the owner to accept |
| D2 | May a primitive that moves `n` cells take a dangling pointer when `n` is zero? Blocks what `move_range` compiles to | Yes, and the compiler does not call the C library for a zero length. Or no: such primitives need `n > 0`, and callers branch | Yes. A caller that grows from no capacity should not need a branch the model does not |
| D3 | What is `offset(p, i)`'s precondition? Blocks nothing here | State "within the block" as a proof over the block's size. Or leave it to the build of the range permissions | Leave it. This RFC uses only `offset(p, 0)` |

## Least committal choice

None is made. Nothing is implemented and no accepted rule changes.

## Log

### 2026-12-08, RFC 0021 drafted

Raised with the RFC, after the owner took the recommended option for V2
of RFC 0020. The RFC is `draft`: no fresh-session review has been done.
The trusted declaration is not added to `std` or to `design/TRUST.md`
until the owner accepts the RFC.
