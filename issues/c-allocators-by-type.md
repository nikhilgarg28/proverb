# Two C allocators with the same number are the same allocator

- **Kind:** decision
- **Status:** open
- **Blocks:** packages for C allocators, such as `mimalloc` and `jemalloc`
- **Rules:** `env.fresh`, `mem.alloc.origin`, `mem.alloc.failure`

## Goal

No program can give a block of one C allocator to the `free` of another
without a declaration that says something false.

## Observed

`AllocId::named(k)` names an allocator by a number. Two packages that each
write `AllocId::named(7)`, and each state only true things of their own C
library, name one allocator. The `Fresh` of one is then the `Fresh` of the
other, and its block may go to the other's `free`. A program that does this
with `std`'s own `SYS`, which is `AllocId::named(0)`, checks today.

## Required behavior

As RFC 0143 says. An allocator is named by a type, `AllocId::of<Mimalloc>()`,
and `AllocId::named` goes away. `Vec::push` and `Box::new` return a
`Result` over every allocator, and `or_abort()` is the only aborting form.

## Log

### 2026-12-25, thread "Build machine model, Box and Vec"

Found while writing an allocator over C functions outside `std`.

The owner chose names by type (20:57Z), accepted RFC 0143 (21:36Z), and chose that
`push` returns a `Result`, with `or_abort()` (21:37Z, 21:43Z). What is left is the
build.
