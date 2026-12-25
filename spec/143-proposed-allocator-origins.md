# 143. Proposed: C allocators are named by types (RFC 0143)

**This chapter is from
[RFC 0143](../design/rfcs/0143-allocators-are-named-by-types.md), accepted
2026-12-25 and not yet built.** It replaces `AllocId::named` in
`env.fresh` (chapter 90), `mem.alloc.failure` (chapter 9)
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

`mem.alloc.failure` reads: `alloc` returns `None` on failure. A function that
allocates returns a `Result` when allocation fails, whichever allocator it has,
and gives back in `Err` the value that it was to store. It never ends the
program itself. `Result::or_abort`, which needs `&Abort`, does that for a caller
who asks. So `Vec::push` and `Box::new` return a `Result` and exist over every
allocator, and there is no `try_push` or `try_new_in`.
