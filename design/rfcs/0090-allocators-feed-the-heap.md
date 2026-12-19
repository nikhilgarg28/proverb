# RFC 0090: Allocators feed the Heap; containers take an allocator

- **Status:** draft
- **Issue:** issues/allocators-feed-the-heap.md
- **Supersedes:** none

## Summary

RFC 0082 (accepted) gives memory to a Corp only through a trusted C
declaration in the Corp's own module, and gives the Heap one allocator,
the system's. The owner decided (2026-12-19) that `Box` and `Vec` are
generic over their allocator from the start, so that a program can back
them with an arena, `mmap`ed pages or a static buffer, while the `Heap`
Corp keeps the books of every cell. Being generic over the Corp itself is
recorded for later (`issues/containers-generic-over-corp.md`).

This RFC splits birth in two:

1. **A trusted declaration gives a fresh block.** `foundation::Fresh<a>`
   is the right to a live block at `a` that no Corp keeps yet. Any
   module's trusted declaration may give or take one, because it holds no
   Corp's Shares; its C contract says the block is fresh.
2. **A Corp adopts it.** `foundation::adopt<C>(f)` tags the block as
   `C`'s and gives the Share at `C::born(a, n, al)`; `foundation::release`
   takes the whole born stake back and gives the `Fresh` back. Both are
   checked code, accepted only in the module that implements `Corp` for
   `C`, and their soundness is `born_ok` and `retire_ok`, which every Corp
   already proves.

The Heap's module wraps them as `Heap::adopt` and `Heap::release` over a
new public Share, `Bytes<a, n>`: `n` uninitialized bytes at `a` in the
Heap. An allocator (chapter 9's `Allocator` trait, revised) hands out
`Raw<a>`, its `Block` entry together with `Bytes`. `Box<T, A>` turns
whole `Bytes` into a `Grant<T, a, 1>` by an exchange in Heap's books, as
RFC 0082's `try_alloc` does today. `Vec<T, A>` needs a range of cells,
which waits for RFC 0082's Q4.

Accepting this authorizes changing `env.birth` (accepted with RFC 0082,
not yet built), `mem.alloc.trait`, `mem.alloc.sys` and `mem.containers`
(chapter 9), and adding `env.fresh`, `corp.adopt` and `heap.bytes`. Nothing
here has been built or run; the examples are paper examples.

## Motivation

A request handler allocates many small values and frees them all at once.
With only the system allocator every `Box` costs a `malloc` and a `free`:

```
fn handle(arena: &Arena, req: &Request) -> Response {
    let header = Box::new_in(parse_header(req), arena);   // bump, no malloc
    let body = Box::new_in(parse_body(req), arena);
    respond(&header, &body)
}   // both boxes go back to the arena; the arena frees its pages once
```

And a kernel or embedded program has no `malloc` at all: its memory is a
linker-provided region or pages from `mmap`. Under RFC 0082 neither can
give the Heap memory, because only `std::heap` may bind a C declaration
that gives Heap's Shares, and it binds only `aligned_alloc`. A program can
write its own Corp, but then it cannot use `Box`, `Vec`, or any code
written over `Grant`.

## Design

### Fresh blocks (`env.fresh`)

```
// foundation::mem
#[derive(Phantom, !Discard)]
pub struct Fresh<a: Addr> {
    pub n: Nat, pub al: Nat,
    _seal: (),
}
```

`Fresh<a>` is the right to the block at `a` of `n` bytes, aligned to
`al`, while no Corp keeps it: it is live, its bytes are uninitialized, and
no ghost record is in it. The machine's invariant gains one clause: every
live block is either tagged by exactly one Corp or held by exactly one
`Fresh`. `Fresh` is linear, so a fresh block is never lost without an
explicit `leak`.

`env.fresh`: a trusted declaration in any module may give `Fresh` in its
results or `gives`, and take it by value. Giving one states that the block
is fresh; taking one ends the program's right to it. This is the only
sealed type a trusted declaration outside its declaring module may give,
and it is safe to make it so because a `Fresh` holds no Corp's Shares: no
Corp's books depend on it.

```
use "sys/mman.h" {
    trusted "mmap: n fresh bytes, page aligned, or MAP_FAILED"
    fn mmap_anon(n: usize) -> (r: Option<(a: Addr, p: Ptr<u8>, f: Fresh<a>)>)
        needs(@(n > 0))
        gives(@(match r { Some((a, p, f)) => p.addr === a && f.n === n && f.al === PAGE, None => true }));
    trusted "munmap: returns a block mmap gave"
    fn munmap<a: Addr>(p: Ptr<u8>, f: Fresh<a>) needs(@(p.addr === a));
}
```

### Adoption (`corp.adopt`)

```
// foundation::corp
pub fn adopt<C: Corp, a: Addr>(f: Fresh<a>)
    -> (c: Asset<C::Stake>, s: C::Stake, share: Share<C::Stake, c, s>)
    gives(@(c === corp_asset<C>() && s === C::born(a, f.n, f.al)));
pub fn release<C: Corp, a: Addr, n: Nat, al: Nat, c: Asset<C::Stake>, s: C::Stake>(
    share: Share<C::Stake, c, s>) -> (f: Fresh<a>)
    needs(@(c === corp_asset<C>() && s === C::born(a, n, al)))
    gives(@(f.n === n && f.al === al));
```

The asset and the stake are results bound by name and tied down by a
fact, because RFC 0080 allows only variables, constants and literals as
logical type arguments.

`adopt` tags the block `C`'s; `C`'s books hold afterwards by `born_ok`.
`release` untags it; the books hold by `retire_ok`, and `born_live` shows
the block is live. Both are accepted only in the module that implements
`Corp` for `C`, or a descendant: the same authority `env.birth` gives that
module today. They are not trusted: their contracts follow from the
`Corp` obligations, and the Lean model proves that once.

`env.birth` then loses its last clause. A trusted declaration no longer
gives a Corp's Shares, and none is born into a Corp: memory reaches a
Corp only through `adopt`. Its first clause stays for sealed types other
than `Share` and `Fresh` (a device driver's register permission).

### The Heap's bytes (`heap.bytes`)

```
// std::heap
#[derive(Phantom, !Discard)]
pub struct Bytes<a: Loc, n: Nat> { ... }   // n uninitialized bytes at a, in Heap

impl Heap {
    pub fn adopt<a: Addr>(f: Fresh<a>) -> (l: Loc, b: Bytes<l, f.n>) gives(@(l.addr === a));
    pub fn release<a: Loc, n: Nat>(b: Bytes<a, n>) -> (f: Fresh<a.addr>) gives(@(f.n === n));
}

impl<a: Loc, n: Nat> Bytes<a, n> {
    // a cell of T, when T fits: the exchange RFC 0082's try_alloc makes
    pub fn into_grant<T: ?Discard>(self) -> Grant<T, a, 1>
        needs(@(size_of<T>() <= n && aligned(a, align_of<T>())))
        gives(@(!ready(result)));
    pub fn from_grant<T: ?Discard>(g: Grant<T, a, 1>) -> Bytes<a, size_of<T>()>
        needs(@(!ready(g)));
}
```

`Bytes` is what RFC 0082 called the private Share of a block's bytes,
made public. Splitting a `Bytes` into two ranges, which an arena needs, is
RFC 0082's Q4 (the range permission), and is not in this RFC.

### Allocators (`mem.alloc.trait`, revised)

```
#[derive(!Discard)]
pub struct Raw<a: Loc> {
    pub ptr: Ptr<u8>, pub at: @(ptr.loc === a),
    pub size: usize, pub align: usize,
    pub block: Block<a>,                  // block.by: the allocator's identity
    pub bytes: Bytes<a, size>,
    pub aligned: @(aligned(a, align)),
}

pub trait Allocator {
    logic fn id(self: Snap<Self>) -> AllocId;
    fn alloc(&self, size: usize, align: usize) -> Option<(a: Loc, r: Raw<a>)>
        needs(@(size > 0 && is_pow2(align)))
        gives(@(match result { Some((_, r)) => r.block.by === self.id() && r.size === size, None => true }));
    fn free<a: Loc>(&self, r: Raw<a>) needs(@(r.block.by === self.id()));
}
```

`Block`'s allocator becomes a logical field, `by`, rather than an index:
RFC 0080 allows only variables, constants and literals as logical type
arguments, so a type written `Block<self.id(), a>` is not allowed, and a
proof `r.block.by === self.id()` says the same thing.

The trait keeps chapter 9's shape: an allocator's `Block` entries are its
own ledger, a library permission (`mem.alloc.ledger`), and `free` takes
back only what this allocator gave. What changes is what comes with the
entry: Heap `Bytes` in place of chapter 9's `UninitRange`, which RFC 0082
retired. Methods take `&self`, as Rust's `Allocator` does, so one arena
serves many containers at once; an allocator that needs mutation keeps it
inside, behind a permission it owns.

The system allocator (`mem.alloc.sys`, revised) is ordinary checked code
over the C binding:

```
// std::heap
pub struct System;
impl Allocator for System {
    logic fn id(self: Snap<Self>) -> AllocId { SYS }
    fn alloc(&self, size: usize, align: usize) -> Option<(a: Loc, r: Raw<a>)> {
        let (ptr, fresh, block) = aligned_alloc(align, size)?;   // trusted: gives Fresh
        let (a, bytes) = Heap::adopt(fresh);
        Some((a, Raw { ptr, at: _, size, align, block, bytes, aligned: _ }))
    }
    fn free<a: Loc>(&self, r: Raw<a>) {
        free(r.ptr, Heap::release(r.bytes), r.block)                // trusted: takes Fresh
    }
}
```

`Global` is the language item D168 names, the system allocator unless a
program names another.

### Containers (`mem.containers`, revised)

```
pub struct Box<T: ?Discard, A: Allocator = Global> {
    alloc: A,
    ptr: Ptr<T>, a: Loc, at: @(ptr.loc === a),
    grant: Grant<T, a, 1>, full: @(ready(grant)),
    block: Block<a>, from: @(block.by === alloc.id()),
}

impl<T: ?Discard, A: Allocator> Box<T, A> {
    pub fn try_new_in(x: T, alloc: A) -> Result<Self, (T, A)>;
    pub fn new_in(x: T, alloc: A) -> Self needs(&Abort);
    pub fn into_inner(self) -> T;
}
impl<T> Box<T> { pub fn new(x: T) -> Self needs(&Abort); }
impl<T: ?Discard, A: Allocator> Drop for Box<T, A> { ... }    // take, from_grant, free
```

The box stores its allocator, as Rust's `Box<T, A>` does. `Global`,
`System` and `&Arena` are zero-sized or one pointer, so a `Box<T>` is one
pointer at run time: every other field is a permission or a proof, and
erases. Chapter 9's form, where a container stores only the allocator's
identity and every call that may allocate or free is given the allocator,
becomes a library pattern rather than the rule, because a container that
stores its allocator can implement `Drop`; question D3 asks the owner.

`Vec<T, A: Allocator = Global>` has the same shape, with a range of cells
in place of one `Grant`, and waits for RFC 0082's Q4.

## Rules

| Rule | Examples |
|---|---|
| `env.fresh` | `litmus/allocator/fresh-from-any-module.accept.prvb`, `litmus/allocator/fresh-forged.reject.prvb` |
| `corp.adopt` | `litmus/allocator/adopt-own-corp.accept.prvb`, `litmus/allocator/adopt-foreign-corp.reject.prvb`, `litmus/allocator/release-partial-stake.reject.prvb` |
| `env.birth` | `litmus/allocator/fresh-from-any-module.accept.prvb`, `litmus/allocator/birth-share-from-c.reject.prvb` |
| `heap.bytes` | `litmus/allocator/bytes-into-grant.accept.prvb`, `litmus/allocator/bytes-too-small.reject.prvb` |
| `mem.alloc.trait` | `litmus/allocator/mmap-allocator.accept.prvb`, `litmus/allocator/free-to-other-allocator.reject.prvb` |
| `mem.containers` | `litmus/allocator/box-new-in.accept.prvb`, `litmus/allocator/box-leak-allocator.reject.prvb` |

## Rules revised when built

These rules keep their text until the build lands. Then each reads as
shown here.

| Rule | Revision |
|---|---|
| `env.birth` | Its first clause applies to sealed types other than `Share` and `Fresh`. No trusted declaration may give a `Share` at a Corp's asset, and none births memory into a Corp: memory reaches a Corp only through `corp.adopt`. |
| `mem.alloc.trait` | `Allocator` has `logic fn id`, and `alloc` and `free` take `&self` and move a `Raw<a>`: the allocator's `Block<a>`, whose logical field `by` is the allocator's identity, with the Heap's `Bytes`. |
| `mem.alloc.sys` | The C binding gives and takes a `Fresh` and a `Block` with `by === SYS`; `System` is checked code that adopts and releases through `Heap`. |
| `mem.containers` | A container stores its allocator, as `Box<T, A: Allocator = Global>`, and implements `Drop`; giving every call an allocator is a library pattern, not the rule. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `Box` and `Vec` gain an allocator parameter with a default, so `Box<T>` keeps its meaning. `Allocator`'s methods take `&self`. |
| Contracts, logic and proofs | `adopt` and `release` are proved from each Corp's `born_ok` and `retire_ok`; no new obligation for Corp authors. |
| Ownership and permissions | `Fresh` is a new sealed, linear permission. A Corp's Shares come only from `adopt`. `Bytes` becomes public. |
| Erasure and runtime behavior | `Fresh`, `Bytes`, `Block` and `Grant` erase. A box over a zero-sized allocator is one pointer. |
| Modules, compilation and caching | `adopt` and `release` are restricted to the Corp's module, as `env.birth` is. |
| C interoperability | Any module's trusted declaration may give or take `Fresh`; none may give a Corp's Share. `birth-corp-binding.accept.prvb` (RFC 0082) becomes a rejection, and its Corp adopts instead. |
| Diagnostics | `adopt` or `release` outside the Corp's module, and a trusted declaration giving a Corp's Share, report P0290 (RFC 0082). |
| Trust model and Lean model | Trusted: each C declaration's statement that the block it gives is fresh, as today. Not trusted: `adopt`, `release`, the allocators. The Lean model of RFC 0082 (`lean/Proverb/Machine`) gains the fresh-block clause of the invariant and the two operations, proved from the `Corp` obligations. |

## Alternatives

- **Keep RFC 0082's birth, and let each allocator be a Corp.** Then a box
  over an arena holds the arena's Shares, not the Heap's, and `Box` must be
  generic over the Corp: the step the owner put off.
- **Let any trusted declaration give Heap Shares directly.** Simpler, but
  a binding outside `std::heap` would then state facts about Heap's books,
  which only Heap's module can keep true.
- **Keep chapter 9's containers that store only the allocator's
  identity.** No allocator in the value, but no `Drop` either: every
  container must be ended by hand with its allocator. Rust chose to store
  the allocator; a zero-sized one costs nothing.

## Prior art

- Rust's `Allocator` trait (unstable, `allocator_api`): `&self` methods,
  `Box<T, A>` and `Vec<T, A>` store `A`, `Global` the default.
- Zig passes an allocator to every allocating call and stores it in
  managed containers (`ArrayList` vs `ArrayListUnmanaged`): both forms.
- Iris's `gen_heap` has one heap and allocation as a single step; it has
  no notion of memory changing hands between owners.

## Unresolved questions

Listed with recommendations in `issues/allocators-feed-the-heap.md`:

- **D1.** Birth only through `adopt` (recommended), or keep RFC 0082's
  trusted Share-giving declarations as a second way.
- **D2.** `Allocator` methods take `&self` (recommended, as Rust), or
  `&mut self` (chapter 9).
- **D3.** Containers store their allocator (recommended), or keep chapter
  9's identity-only form as the rule.

Build order after acceptance: the Lean model (fresh blocks, `adopt`,
`release`, their proofs from `born_ok`/`retire_ok`), then `foundation`,
then `std::heap` (`Bytes`, `Heap::adopt`, `System`), then `Box`. `Vec`
follows RFC 0082's Q4.
