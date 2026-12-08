# Choices for a pointer to no memory

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0021; `Vec::new` and every container that starts without an allocation
- **Rules:** `mem.ptr.dangling`, `mod.std.trusted`, `mem.retype`, `types.ptr`, `mem.model`, `mem.cell.identity`, `mem.empty`, `mem.alloc.block`, `mem.trusted`

## Question

[RFC 0021](../design/rfcs/0021-dangling-pointer.md) proposes
`Ptr::dangling<T>()`. It answers V2 of
[sequences-constants-vec](sequences-constants-vec.md), where the owner
chose `Ptr::dangling` in an RFC of its own.

| # | Question | Options | Recommended |
|---|---|---|---|
| D1 | Where does a container that has not allocated get its pointer? Blocks `Vec::new` | A trusted `Ptr::dangling<T>()`: aligned, not null, in a block of no bytes. Or `Option<Ptr<T>>` in the container, with a case in every access and proof. Or `new` allocates and may fail | `Ptr::dangling`, already the owner's choice for V2. It is a new trusted primitive, against the trust model's "no new primitive is trusted", and it lets zero-sized cells be made with no allocation. Both are what this issue asks the owner to accept |
| D2 | May a primitive that moves `n` cells take a dangling pointer when `n` is zero? `mem.trusted` accepts the call today and says it is `memcpy`, which C17 leaves undefined for an invalid pointer. Blocks D1 | Yes, and a zero length touches no memory and calls no C function. Or no: `move_range` gains `n > 0` or a validity precondition, and callers branch | Yes. A caller that grows from no capacity should not need a branch the model does not |
| D3 | What is `offset(p, i)`'s precondition? Today it has none, so `offset(Ptr::dangling(), 1)` is callable and leaves its block. The hole is the same for every pointer. Blocks declaring `offset` in `std` | State "within the block" as a proof over the block's size here. Or decide it with the build of the range permissions | Decide it there. This RFC uses only `offset(p, 0)` |
| D4 | Is the run-time address fixed? Blocks the backend's constant | The address `align_of<T>()`, as Rust's `NonNull::dangling`. Or unspecified beyond aligned and not null | Fixed. Pointer comparison is then determined, and the model and backend have one thing to agree on. It may equal a real object's address on some targets, which no proof can observe |

## Least committal choice

None is made. Nothing is implemented and no accepted rule changes.

## Log

### 2026-12-08, RFC 0021 drafted

Raised with the RFC, after the owner took the recommended option for V2
of RFC 0020. The RFC was `draft` until a fresh-session review was done.
The trusted declaration is not added to `std` or to `design/TRUST.md`
until the owner accepts the RFC.

### 2026-12-08, fresh-session review answered

A fresh session reviewed the draft: no way to reach a byte of memory
through the pointer, 1 blocker and 7 should-fix findings. Answers:

- The claim "no cell" was false for zero-sized types: `as_cells` makes
  zero-sized cells there from the alignment fact. The rule and RFC now
  say "no byte and no cell of positive size" and state the zero-sized
  case as a consequence the owner accepts with D1.
- The origin now comes from `mem.cell.origin`'s creation of an empty
  region, per call. The blocks of no bytes are a stated revision of
  `mem.model`.
- The trust addition is stated against `mem.trusted`,
  `mod.std.trusted` and the `trusted.memory` row, with what it relies on.
- D2 now blocks D1, and `mem.trusted` is listed as revised. D3 says the
  hole is open today. D4 (the fixed address) is new.
- The rejected write example no longer leaks a permission and cites
  `perm.find`. New examples use the two facts, claim a fact not given,
  and move zero cells.
- The examples write `Range::empty(addr, lo)` as `examples/vec.prvb`
  does; chapter 9 does not declare the creating functions.
- The order of merging after RFC 0020 is stated.

Not answered: `aligned` has no definition in the specification, so what
follows from the alignment fact cannot be checked against one. The
answers have not been reviewed by another fresh session.
