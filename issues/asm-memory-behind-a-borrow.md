# Memory behind a borrow in asm code

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0149 on a decision card, 2026-12-26
- **Blocks:** the build of `asm.mem.address` and `asm.mem.right`
- **Rules:** `mem.addr`, `core.place.ptr`, `core.place.offset`, `core.place.home`, `core.place.ptr.param`, `core.rval.addr`, `core.asm.mem.together`, `asm.mem.wrap`, `core.asm.mem.at`, `asm.mem.address`, `asm.mem.right`

## Question

RFC 0142 gave the core a form for operands in the function's own frame, and left out memory behind a
borrow, such as `rdi.at(8).mem(&n)`. That needs an address, and a proof that it is the place's own. How
does the core write both?

The owner decided on 2026-12-25 that `p.addr()` is the virtual address of the pointer. The pair of
allocation and offset that has the name on main needs another one. The recommendation is
`p.block_addr()`, of type `BlockAddr`. `foundation::mem::aligned`, which takes a `Loc`, then becomes
`loc_aligned`, since RFC 0121 gives the name `aligned` to the one that programs use.

[RFC 0149](../design/rfcs/0149-memory-behind-a-borrow-in-asm-code.md) proposes the rest: a logical
variable for the pointer of each place, and an address with its proof in the operand's argument.

## Log

- 2026-12-25: opened, with the owner's decision on `p.addr()`.
- 2026-12-26: the owner accepted the RFC on a decision card, with the names `block_addr()` and `BlockAddr`.
