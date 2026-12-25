# 143. Proposed: C allocators are named by types (RFC 0143)

**This chapter is from
[RFC 0143](../design/rfcs/0143-allocators-are-named-by-types.md). It is a
proposal, and nothing here binds yet.** It replaces `AllocId::named` in
`env.fresh` (chapter 90), the last sentence of `mem.alloc.failure` (chapter 9)
and the third sentence of `mem.alloc.malloc` (chapter 139).

r[mem.alloc.origin]
`AllocId::of<T>()` is the origin that the type `T` names. Two types name one
origin only if they are the same type. A trusted declaration without a body
that takes a `Fresh` names its origin with a constant whose initializer is
`AllocId::of<T>()`, or the name of another such constant, in parentheses or
not. `T` is a struct or an enum that the crate of that constant declares, so
no two crates name one origin by accident. A crate that binds more functions
of another crate's allocator uses that crate's public constant, as
`std::alloc::SYS` for C's `malloc` and `free`. There is no other way to make
an `AllocId`.

r[mem.alloc.abort]
A function of a container may end the program when its allocator has no
memory, whichever allocator that is, if its contract asks for `&Abort`. One
that does not ask for it returns a `Result`. `Box::new` makes a box over
`Malloc`, because nothing in the call could name another allocator.
