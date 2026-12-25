# 139. Proposed: named allocators (RFC 0139)

**This chapter is from
[RFC 0139](../design/rfcs/0139-allocators-are-named.md), accepted 2026-12-25
and not yet built.** `std::alloc::Malloc` takes the place of `System` and
`Global` wherever chapters [9](09-memory.md) and
[90](90-proposed-allocators.md) name them: an arena's page allocator, and the
ambient allocator of `fn.contract.ambient`.

`mod.prelude`: the table gains the row "`Malloc` | `std::alloc`".

r[mem.alloc.malloc]
`std::alloc::Malloc` is the C library's allocator, and the only one in `std`
that gets memory from outside the program. Its identity is
`Issuer::Direct(SYS)`, and it is ambient (`fn.contract.ambient`). The methods
of containers that abort when memory runs out exist over it. No item names an
allocator for the whole program: a type names the one it uses.

r[mem.containers.allocator]
`Box<T, A>`, `Vec<T, A>` and `Arena<k, A>` name their allocator `A`. It has no
default, so a type that leaves it out is an error.

r[gen.infer.known]
Every type in runtime code is known when its function has been read. A type
argument that is not written comes from the types of the arguments, the
contract entries passed after `#` included, from the type the result is
expected to have, or from a later use of the value in the same function. It
never comes from the permissions in scope (`fn.contract.find`). If none of
them says what it is, the program is an error: at the call, or at the
variable whose type is not whole. A type argument of a logic call, and a
logical argument of any call, may also come from the proofs given
(`logic.call.infer`).
