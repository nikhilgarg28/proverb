# Should the compiler make a missing `&mut Malloc`?

- **Kind:** decision
- **Status:** open
- **Blocks:** nothing
- **Rules:** `fn.contract.ambient`

## Question

If a call needs `&mut Malloc` and the caller holds none, the compiler makes
one. `Malloc` is a type that anyone may make, and
`#[derive(Ambient)]` marks it for this. It is the only type in std that has
the mark.

```rust
fn add(v: &mut Vec<u32, Malloc>) needs(&Heap, &Abort) { v.push(1) }     // accepted
fn add<a: ArenaId>(v: &mut Vec<u32, Arena<a>>) needs(&Heap, &Abort) { v.push(1) }     // error: no arena
```

The first signature doesn't say that the function allocates from `Malloc`.
The second would have to. Should both follow one rule?

The owner keeps the mark for now (2026-12-26). This issue is for looking at
it again.

## Options

**(a) Keep it.** Code over the default allocator stays short.

**(b) Remove `Ambient`.** A function that uses `Malloc` lists it, or makes
one itself, which anyone may:

```rust
fn add(v: &mut Vec<u32, Malloc>) needs(&Heap, &Abort, &mut Malloc) { v.push(1) }
fn add(v: &mut Vec<u32, Malloc>) needs(&Heap, &Abort) {
    let mut m = Malloc {};
    v.push(1)
}
```

- One rule for all allocators, and one less for the compiler.
- Once containers have a `drop` ([RFC 0049](../design/rfcs/0049-drop-contracts.md)),
  the mark also hides that a function frees memory: it makes the `Malloc` for
  the `drop` at the end of a block too.
- Generic code gains nothing from the mark. It takes `A` from its caller.
- The cost is an entry in every function between `main` and the allocation,
  or a line in one of them. `Heap` and `Abort` are listed there already.

**(c) Keep it for calls and not for `drop`.** This needs an exception, since
a `drop` is checked as a call.

Recommendation: (b), once RFC 0049 is built and there are larger programs to
see the cost on.

## If it is removed

- `fn.contract.ambient` goes, by an RFC that amends RFC 0090, and so do
  `foundation::marker::Ambient`, its derive and the check of it.
- Examples that allocate without naming `Malloc` get an entry or a `let`:
  `litmus/allocator/global-is-ambient.accept.prvb`,
  `litmus/allocator/malloc-needs-no-import.accept.prvb` and about ten more in
  `mem-containers`, `values-alias`, `values-open`, `values-modes`,
  `values-exclusive` and `types-logical`.

## Log

### 2026-12-26, RFC 0049

It was proposed that a `Vec` over `Malloc` may be dropped anywhere, because
the compiler can make the `Malloc`. The owner refused an exception for one
allocator. That raised the question whether the mark should exist at all. The
owner's answer: keep it for now, and file an issue to reconsider or remove it.
