# 24. Proposed: root permissions for the host (RFC 0019)

**Every rule in this chapter is proposed by
[RFC 0019](../design/rfcs/0019-host-roots.md). None is accepted and none is
implemented.** If the RFC is accepted, these rules join `perm.root` in
chapter 8 and `trust.import.roots` in chapter 11, and the revisions at the
end of this chapter apply. The chapter depends on the language-item mark
of RFC 0018 (draft, `mod.std.lang`) and on the root permissions of
[RFC 0003](18-proposed-fungible-contracts.md).

## The roots

r[perm.root.host]
Besides `Abort`, `Heap` and `Globals`, the roots are `Stdio`, `Fs`, `Net`,
`Env`, `Clock`, `Random`, `Process` and `Host`. Holding one authorizes the
operations of its row. An operation that two rows describe needs both.

| Root | Holding it authorizes |
|---|---|
| `Heap` | Obtaining from the operating system memory that the caller receives or that outlives the call: a block from the system allocator, or pages mapped by `mmap`, `brk` or the like |
| `Stdio` | Reading standard input, and writing standard output or standard error, other than by `debug` or the diagnostic written by `abort` |
| `Fs` | Opening, creating, removing and inspecting files, directories, links and special files, by path or by a descriptor not obtained under a permission the call borrows |
| `Net` | Sockets, name resolution, listening and connecting |
| `Env` | Reading or changing the program's arguments, its environment variables and its working directory |
| `Clock` | Reading a clock, sleeping and waiting on a timer |
| `Random` | Calling an entropy source of the operating system |
| `Process` | Starting, replacing, waiting for or signalling another process, and loading code |
| `Host` | Any other effect on the host that no root above authorizes, including identity and limits of the process and operations on a raw descriptor |

An operation on a host object through a permission the call borrows, such
as reading from a file whose permission was obtained under `Fs`, needs no
root beyond that permission. Returning what a function was given needs no
root ([perm.root](18-proposed-fungible-contracts.md)).

The name `Threads` is reserved for the root that will authorize spawning a
thread ([chapter 12](12-deferred.md)). Until it is added, no trusted
declaration may create a thread.

r[perm.root.mark]
`Abort` and `Globals` are declared by the specification. Every other root
is a permission type of `std::host` marked with its own language item:
`#[attr(Lang { item: "root.heap" })]`, `"root.stdio"`, `"root.fs"`,
`"root.net"`, `"root.env"`, `"root.clock"`, `"root.random"`,
`"root.process"` and `"root.host"`. A type so marked has no parameters and
no fields, implements `Fungible`, and `perm.root` applies to it: no
literal builds one, and no function gives one it was not given. The rules
that name roots, `fn.entry.roots`, `trust.import.roots` and
`trust.import.roots.give`, apply to exactly the two declared by the
specification and the items `root.*`. Every root is in the prelude.

## Trusted imports

r[trust.import.roots.host]
A trusted declaration also asserts three things. It borrows `Host` only
for an operation that no other root authorizes. If its `needs` block
borrows no root, it has no effect on the host beyond operations on the
permissions it borrows and returning what it was given. And its result
depends only on its arguments and the permissions it borrows: state that C
keeps between calls, such as that of `rand`, `strtok` or `errno`, is
reached under `Globals`. These are trusted, not checked. A call needs the
roots a declaration lists as it needs any `needs` entry.

r[trust.import.roots.address]
A function value is not made from a trusted import whose `needs` block
lists a root ([trust.abi.pointer](11-trust-and-c.md)). Its roots would be
lost at a call through the value.

## Existing rules this chapter would revise

These revisions are not in force.

| Rule | Revision |
|---|---|
| `perm.root` | The roots are those of its table and of [perm.root.host](#the-roots), recognized by [perm.root.mark](#the-roots). `Heap` authorizes what `perm.root.host` says and moves to `std::host` |
| `perm.token`, `perm.define`, `mod.std.builtin` (as RFC 0003 revises them) | `Token`, `Abort` and `Globals` are the primitive permission types the specification declares; the other roots are declared in `std::host` and are primitive in the same way, not defined from `Token` |
| `perm.fungible.builtin` | Every root implements `Fungible` |
| `mem.alloc.heap`, `mem.alloc.sys` | `Heap` is `std::host::Heap` |
| `mod.prelude` | Every root is in the prelude |
| `trust.abi.pointer` | Restricted by [trust.import.roots.address](#trusted-imports) |
| `trust.import.contract` | Its example `read` takes the permission of the descriptor it reads from, or borrows `Host` for a raw descriptor |
| `mod.std.lang` (RFC 0018) | Its table gains the items `root.heap` to `root.host`, each on its root in `std::host` |
