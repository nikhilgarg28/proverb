# Which logic bodies proof search sees

- **Kind:** decision
- **Status:** open
- **Blocks:** `v[i]` for `Vec` and for containers that programs write
- **Rules:** `logic.fn.open`, `logic.search.bodies`, `ops.index.bound`

## Goal

An author can say that callers may rely on what a logic fn is defined as, and
proofs then use the definition without more words.

## Observed

`v[i]` asks for `Index::in_bounds(v, i)`. Its body is closed to search, so a
program that has checked `i < v.len()` still has to prove the bound by hand.

## Question

What is left is the build of
[RFC 0063](../design/rfcs/0063-search-visible-bodies.md), and one part of the decision that
it leaves out: that a closed fn of an `impl` can be opened anywhere in its module, by a
free fn too (`logic.unfold.lookup`).

## Log

### 2026-12-12

The owner decided on `open logic fn`: closed everywhere unless `open`, a word of the
signature, and for a trait's member the trait decides (08:36Z, 08:58Z). The text was PR 191.

### 2026-12-26, thread "Build machine model, Box and Vec"

The owner proposed it for `Index::in_bounds` (10:49Z). RFC 0063 is rewritten for today's
language, with `ops.index.bound` added.
