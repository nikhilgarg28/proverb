# 24. Proposed: root permissions for the host (RFC 0019)

**Every rule in this chapter is proposed by
[RFC 0019](../design/rfcs/0019-host-roots.md). None is accepted and none is
implemented.** If the RFC is accepted, these rules join `perm.root` in
chapter 8 and `trust.import.roots` in chapter 11, and the revision at the
end of this chapter applies. The chapter depends on the language-item mark
of [RFC 0018](23-proposed-lang-items.md) (draft) and on the root
permissions of [RFC 0003](18-proposed-fungible-contracts.md).

## The roots

r[perm.root.host]
Besides `Abort`, `Heap` and `Globals`, the roots are `Stdio`, `Fs`, `Net`,
`Env`, `Clock`, `Random`, `Process` and `Host`. Holding one authorizes the
operations of its row and nothing else.

| Root | Holding it authorizes |
|---|---|
| `Heap` | Obtaining memory from the operating system: a block from the system allocator, or pages mapped by `mmap`, `brk` or the like |
| `Stdio` | Reading standard input, and writing standard output or standard error other than by `debug` |
| `Fs` | Opening, creating, removing and inspecting files, directories and links |
| `Net` | Sockets, name resolution, listening and connecting |
| `Env` | Reading the program's arguments, its environment variables and its working directory |
| `Clock` | Reading a clock, sleeping and waiting on a timer |
| `Random` | Obtaining entropy from the operating system |
| `Process` | Starting, replacing, waiting for or signalling another process, and loading code |
| `Host` | Any other effect on the host that no root above authorizes |

The name `Threads` is reserved for the root that will authorize spawning a
thread ([chapter 12](12-deferred.md)).

r[perm.root.mark]
`Abort` and `Globals` are declared by the specification. Every other root
is a permission type of `std::host` marked
`#[attr(Lang { item: "root" })]` ([mod.std.lang](23-proposed-lang-items.md)).
A type so marked has no parameters and no fields, and `perm.root` applies
to it. The rules that name roots, `fn.entry.roots`, `trust.import.roots`
and `trust.import.roots.give`, apply to exactly these types.

## Trusted imports

r[trust.import.roots.host]
A trusted declaration also asserts that it borrows `Host` only for an
operation that no other root authorizes, and that, if its `needs` block
borrows no root, it performs no effect on the host. Calls to it need the
roots it lists as any `needs` entry is needed.

## Existing rules this chapter would revise

These revisions are not in force.

| Rule | Revision |
|---|---|
| `perm.root` | The roots are those of its table and of [perm.root.host](#the-roots), recognized by [perm.root.mark](#the-roots). `Heap` authorizes all memory obtained from the operating system, as `perm.root.host` says, and moves to `std::host` |
