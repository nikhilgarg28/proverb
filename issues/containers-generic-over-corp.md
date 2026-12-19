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
- Whether `Box<T, A>` becomes `Box<T, A, C = Heap>`, or the allocator
  names its Corp as an associated type (`A::Corp`), so existing code keeps
  one parameter.
- The cost: every container method generic over `C` is checked once, but
  monomorphized per Corp; whether that matters for compile time.

## Log

### 2026-12-19, project thread "Build the sequential machine model up to Heap"
Nikhil chose (card, 18:51Z) to make `Box` and `Vec` generic over the
allocator now and asked for this issue so that generality over the Corp
is done later.
