# The address in a register and `p.addr()` are two functions

- **Kind:** task
- **Status:** open
- **Blocks:** meeting RFC 0149, by which `p.addr()` is the address that asm code holds
- **Rules:** `asm.mem.address.number`, `core.rval.addr`, `mem.addr`

## Goal

A proof about what asm code reads from `rdi` after `rdi = p` says something about `p.addr()`.

## Required behavior

Asm code uses `p.register_address()`, a `u64` that the logic knows nothing about except that equal pointers
have equal ones. `p.addr()` is a `Nat` made from the block and offset of `p`. Nothing relates the two, so no
proof goes from one to the other.

The owner decided on 2027-01-01 that the build of asm code goes to main first, and that the tie follows it:

- The block, offset and cell of a pointer don't depend on the type it points to. Today they are functions
  of that type too, so the core can't speak of the address of a pointer without it.
- `p.addr()` stays a `Nat`. RFC 0149 says `u64`, and an RFC changes that line.
- The core's address of a pointer is then defined from `p.addr()`, and `register_address` goes.

## Log

- 2027-01-01: filed by the build of asm code (PR 922).
