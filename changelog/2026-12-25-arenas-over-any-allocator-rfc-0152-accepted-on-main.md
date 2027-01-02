# Arenas over any allocator (RFC 0152, accepted, on main)

2026-12-25

- `Arena<k, B>` takes its pages from any allocator `B`. Before, it needed a first page and took later ones
  from the global heap. It can start in a page of its caller's, has a fixed
  size over `NoPages`, and `reset` empties it for the next use (`mem.alloc.arena`).
- A receipt's `Issuer` says who takes memory back: a C allocator, or the ledger of one written in Proverb.
  It replaces an `AllocId` with a mark `direct` (`heap.bytes`, `mem.alloc.id`).
- The trusted rule for two borrowed shares is One-or-two: their stakes are equal or have a valid join.
  Validate-two, trusted before and in need of a proof that the stakes differ, follows from it (`perm.rules.validate-two.borrowed`).
- A logical member of an implementation may name an index that the implementation's type fixes
  (`core.check.trait`). Such a member was refused before.
