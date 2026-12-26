# Containers generic over the Corp that keeps their memory

- **Kind:** design
- **Status:** later
- **Rules:** `corp.trait`, `heap.grant`, `env.birth`

## Scope

`Box` and `Vec` are generic over their allocator from day 0: an
allocator decides where bytes come from (the system allocator, an
arena, `mmap`, a static buffer), and the `Heap` Corp keeps the books for
every cell they hold. This issue is the next step: a container generic
over the Corp itself, so that a `Vec` can live in memory whose books
another Corp keeps (a static region's Corp, a device's, a user Corp with
stronger guarantees) without first being adopted into `Heap`.

## Questions it must answer

- What a container needs of a Corp: a trait over Corps whose cells are
  `Place`/`PlaceMut` (RFC 0082 `place.trait`), with cell Shares split and
  joined by fraction and by byte range (RFC 0082 Q4, the range
  permission).
- How `Grant<T, a, f>` generalizes: one cell Share type per Corp, or one
  generic `Cell<C, T, a, f>` with `Heap` as the default `C`.
- Decided (owner, 2026-12-19 19:52Z): the allocator names its Corp as an
  associated type, `type Corp: Corp = Heap`, the Corp that adopts what it
  births. A container's cells are Shares at `A::Corp`, so `Box<T, A>` and
  `Vec<T, A>` keep one allocator parameter, and an allocator fixes which
  Corp its memory goes to. Allocators that name none keep `Heap`, so
  Heap-only containers built first need no change.
- The cost: every container method generic over `C` is checked once, but
  monomorphized per Corp; whether that matters for compile time.

## Log

### 2026-12-19, project thread "Build the sequential machine model up to Heap"
Nikhil chose (card, 18:51Z) to make `Box` and `Vec` generic over the
allocator now and asked for this issue so that generality over the Corp
is done later.

Nikhil asked (19:48Z) whether the allocator itself could be generic over
the Corp; the reply proposed an associated type with `Heap` as its
default, and he agreed (19:52Z). Box and Vec are still built over `Heap`
first.

### 2026-12-26, project thread "Build machine model, Box and Vec"
The owner chose (card, 2026-12-24) one trait `Cells: Corp`, stated over
untyped records, for what a container needs of a Corp. Small programs then
showed that no generic code over a Corp can be used at `Heap`
([generic code at the Heap](generic-code-at-the-heap.md)). The owner paused
this work (card, 2026-12-26) and keeps `Box` and `Vec` on `Heap`: arenas and
memory from `mmap`, the stack or statics already reach it through `adopt`.
