# 25. Proposed: a pointer to no cell (RFC 0021)

**The rule in this chapter is proposed by
[RFC 0021](../design/rfcs/0021-dangling-pointer.md). It is not accepted and
not implemented.** If the RFC is accepted, the rule moves to chapter 9.

r[mem.ptr.dangling]
`Ptr::dangling<T>()` returns a pointer to offset zero of a block of no
bytes that is never allocated or freed; there is one such block for each
alignment, and the pointer's is `align_of<T>()`. The pointer is not null
and its address is aligned for `T`. Its cell identity has an origin with
no slots, so no permission for a cell or a nonempty range reached through
it exists or can be created. Empty ranges and an empty `Block` may be held
at its address, as at any address. At run time it is the address
`align_of<T>()`, and it is the same for every call with one `T`.

```
fn empty<T: ?Discard>() -> Ptr<T> { Ptr::dangling() }          // accept

fn write(x: u32) {
    let p: Ptr<u32> = Ptr::dangling();
    init(p, x);                                               // reject: no `Uninit<u32>(p.addr)` exists
}
```
