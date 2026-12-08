# 25. Proposed: a pointer to no memory (RFC 0021)

**The rule in this chapter is proposed by
[RFC 0021](../design/rfcs/0021-dangling-pointer.md). It is not accepted and
not implemented.** If the RFC is accepted, the rule moves to chapter 9 and
the revisions at the end of this chapter apply.

r[mem.ptr.dangling]
`Ptr::dangling<T>()` returns a pointer to offset zero of the block of no
bytes for the alignment `align_of<T>()` (`mem.model`). The pointer is not
null and its address is aligned for `T`; the contract gives these two
facts and no other. Each call makes a new origin with no cells and no
ownership, and the pointer's cell identity is that origin with the empty
path. No byte of the block exists, so no permission for a byte, for a
cell of positive size or for a nonempty range of such cells reached
through the pointer exists or can be created. Empty ranges and an empty
`Block` may be held at its address, as at any address, and zero-sized
cells may be created there by `as_cells` as a fresh region
(`mem.retype`). At run time the pointer is the address `align_of<T>()`.

```
fn empty<T: ?Discard>() -> (p: Ptr<T>)
    gives(@(aligned(p.addr, align_of<T>())))
{ Ptr::dangling() }                                           // accept

fn wide() -> (p: Ptr<u8>)
    gives(@(aligned(p.addr, 8)))
{ Ptr::dangling() }                                           // reject: only `aligned(p.addr, 1)` is given

fn write(x: u32) -> (p: Ptr<u32>)
    gives(PointsTo<u32>(p.addr, 1))
{
    let p: Ptr<u32> = Ptr::dangling();
    init(p, x);                                               // reject: no `Uninit<u32>(p.addr)` in scope (perm.find)
    p
}
```

## Revisions to existing rules

| Rule | Revision |
|---|---|
| `mem.model` | Besides allocation blocks, memory has one block of no bytes for each alignment. It exists for the whole run and is never allocated or freed |
| `mem.trusted` | `Ptr::dangling` joins the trusted memory primitives. A primitive that copies or moves `n` cells (`move_range`) touches no memory and calls no C function when `n` is zero; it is `memcpy` otherwise |
| `mod.std.trusted` | No change of text: `Ptr::dangling` is a trusted declaration of `std::mem` as one of the memory primitives |
