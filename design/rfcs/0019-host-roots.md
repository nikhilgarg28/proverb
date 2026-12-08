# RFC 0019: Root permissions for the host

- **Status:** draft
- **Issue:** issues/host-roots.md
- **Supersedes:** none

## Summary

[RFC 0003](0003-fungible-contracts.md) introduced root permissions:
`Abort`, `Heap` and `Globals`, which exist only because an entry was
granted them, so that a signature says what a function may do to the
world. It deferred every other effect on the operating system (its F17).
This RFC completes the set. It adds eight roots for the host, `Stdio`,
`Fs`, `Net`, `Env`, `Clock`, `Random`, `Process` and a catch-all `Host`,
and reserves `Threads` for when threads exist. It widens `Heap` to all
memory obtained from the operating system. Roots other than `Abort` and
`Globals` are declared in `std` and recognized by the language-item mark
of [RFC 0018](0018-lang-items.md), not by name.

With every root out of reach, a function only computes: up to `debug`,
stack exhaustion and true trusted contracts, it reads and writes what it
was handed, it ends only by returning, and it returns the same result for
the same inputs. Each root out of reach gives one narrower conclusion.

It depends on RFC 0003 (accepted), on RFC 0018 (draft) for the mark, and
on RFC 0017 for the `perm` spelling of the declarations.
Nothing here has been run; the examples are paper examples.

## Motivation

```
fn summarize(log: &str) -> Summary { .. }
```

Under RFC 0003 this signature already says that `summarize` does not
abort, allocate from the system or touch a `static mut`. It does not say
that `summarize` opens no file, sends nothing over the network, and gives
the same answer tomorrow. Those are the questions a reviewer, an auditor
of a dependency, or a proof about determinism asks first. They are
answered today only by reading the body and every function it calls, and
by trusting that every C import does what its name suggests.

With this RFC the same signature answers all of them, and a function that
does read a file says so:

```
fn load(path: &str, a: &mut System) -> Result<Vec<SYS, u8>, IoError>
    needs(&Fs, &Heap)
```

## Design

### Which permissions are roots

A permission is a root when it guards something outside what the program
owns (the process, the operating system, or state no permission of the
program describes), when a caller would want to rule its effect out by
reading a signature, and when nothing inside the program could make it.
Roots are coarse on purpose. A finer capability, such as one directory or
one socket, is an ordinary library value that needs the root to be made:
`Dir::open` needs `&Fs`, and the `Dir` it returns carries its own
permission.

### The roots

| Root | Guards | Covers | Not in reach: the function |
|---|---|---|---|
| `Abort` | Ending the process other than by returning from the entry | `abort`, `assert`, `exit`, `_exit`, ending signals | does not end the process |
| `Heap` | Memory from the operating system | `System`'s allocation; `mmap`, `brk`, page allocators | obtains no memory from the system that it can hand back |
| `Globals` | Mutable global state | `acquire` of a `static mut` | touches no `static mut` |
| `Stdio` | The standard streams | reading standard input; writing standard output and error, other than by `debug` | reads no input and prints nothing |
| `Fs` | The file system | opening, creating, removing and inspecting files, directories and links | touches no file it was not handed |
| `Net` | The network | sockets, name resolution, listening, connecting | sends and receives nothing |
| `Env` | What the launcher passed | arguments, environment variables, the working directory | does not depend on how the program was started |
| `Clock` | Time | reading clocks, sleeping, timers | does not depend on time and does not wait |
| `Random` | Entropy from the system | `getrandom`, `/dev/urandom`, hardware generators | uses no entropy from the system |
| `Process` | Other processes and code | spawning, `exec`, waiting, signals sent to other processes, loading code (`dlopen`) | starts, stops and loads nothing |
| `Host` | Any other effect on the host | a raw system call, `ioctl`, an import whose effect no other root covers | performs no other effect on the host |

`Threads` is reserved for spawning threads. It is added with threads
([chapter 12](../../spec/12-deferred.md)), and a spawned thread then
borrows its roots from its parent; no thread is granted new ones.

A seeded random generator is ordinary code and needs no root. Arguments
are reached through `Env` rather than as parameters of `main`, so that
they are one grant like the others. `debug` stays ambient (RFC 0003,
F21).

### Declaration

`Abort` and `Globals` stay declared by the specification, since the
core's own `abort` and `acquire` take them. `Heap` and the host roots are
declared in `std::host` and marked as roots:

```
#[attr(Lang { item: "root" })]
pub perm Fs;
```

(`perm` is the declaration form of permission types after RFC 0017.)

The mark is RFC 0018's: its field is private to `std`, so user code
cannot declare a root. A type marked `root` must have no parameters and
no fields, and `perm.root`'s other properties apply to it unchanged: it is
never `Copy`, it is `Discard`, it is borrowed by `&`, and it may be a
field. The entry rule (`fn.entry.roots`), `trust.import.roots` and
`trust.import.roots.give` recognize roots by this mark, so a root added
later is a change to `std` and to the table above, not to the core.

### Trusted imports

`trust.import.roots` already requires a trusted import to borrow the root
of each operation it performs. With `Host` as the catch-all, every import
has a root to name. Two clauses are added to what a trusted declaration
asserts. It borrows `Host` only for an effect that no other root covers.
An import whose `needs` block borrows no root performs no effect on the
host. That second clause is what makes a plain `strlen` mean what it
says, and it is shown in the build's trust report.

### Example

```
use std::host::{Stdio};
use "stdio.h" {
    trusted "writes one byte to standard output"
    fn putchar(c: i32) -> i32 needs(&Stdio);
}

fn greet() -> i32 needs(&Stdio) { putchar(72i32) }
fn main() -> u32 needs(Stdio) { greet(); 0u32 }
```

`greet` without `needs(&Stdio)` is rejected: no permission of type
`Stdio` is in scope at the call of `putchar`.

## Rules

`perm.root` is revised as chapter 24 says; the other three rules are new.

| Rule | Examples |
|---|---|
| `perm.root` | `litmus-packages/host-roots/main-lists-host-roots.accept.json`, `litmus-packages/host-roots/print-without-stdio.reject.json` |
| `perm.root.host` | `litmus-packages/host-roots/print-with-stdio.accept.json`, `litmus-packages/host-roots/print-without-stdio.reject.json`, `litmus-packages/host-roots/map-pages-needs-heap.accept.json`, `litmus-packages/host-roots/map-pages-without-heap.reject.json` |
| `perm.root.mark` | `litmus-packages/host-roots/main-lists-host-roots.accept.json`, `litmus-packages/host-roots/user-root-mark.reject.json` |
| `trust.import.roots.host` | `litmus-packages/host-roots/ioctl-needs-host.accept.json`, `litmus-packages/host-roots/ioctl-without-host.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Nine permission types in `std::host` (eight roots and `Heap`). `Threads` is reserved |
| Contracts, logic and proofs | None beyond RFC 0003: roots are found and passed as any `needs` entry is |
| Ownership and permissions | `perm.root` lists the roots by its table and the mark, rather than by name |
| Erasure and runtime behavior | Roots are zero-sized and erase; the launcher creates nothing at run time |
| Modules, compilation and caching | `std::host` is a new module of `std` |
| C interoperability | Every trusted import names the roots of its effects; `Host` covers the rest. Existing imports in `std` gain `needs` entries |
| Diagnostics | No new code: a missing root is the existing missing-permission error, and a user root mark is RFC 0018's visibility error |
| Trust model and Lean model | `assumed.c-contracts` widens by the two clauses on imports. The Lean model gains the root table as data |

## Alternatives

- **One `Host` root for everything.** It is one line in a signature, but
  it supports one conclusion only ("touches the host"), and nearly every
  program would hold it; a reviewer learns little.
- **Fine-grained roots with no catch-all.** Every effect would need its
  own root before any import could be written, and an import with an
  unusual effect would have no honest way to declare it.
- **Finer roots** (read and write separately, one root per directory).
  Attenuation belongs to library values made from a root, which can be as
  fine as a program wants without changing the language.
- **Arguments as `main`'s parameters.** Rust and C pass them so, but then
  arguments are not a grant, and a function deep in a program can read
  the environment but not the arguments, or the reverse.
- **Declaring every root in the specification**, as `Abort` is. Adding a
  root would be a change to the core and its model.

## Prior art

Deno's runtime permissions (`--allow-read`, `--allow-net`, `--allow-env`,
`--allow-run`, `--allow-ffi`, `--allow-sys`) split the host much as this
table does, but are granted per process and checked at run time. WASI
passes capabilities for directories and sockets to a module, and has no
ambient file system. Object-capability languages (E, Pony, Austral) make
authority a value passed down from the entry, as here. Effect systems
(Koka, Effekt) track effects in types and infer them; Proverb writes them
in signatures and checks them, and erases them.

## Unresolved questions

The owner's choices are recorded in [host-roots](../../issues/host-roots.md).
Implementation sequence after acceptance: declare `std::host` with the
mark (after RFC 0018), give each trusted import in `std` its roots, add
the roots to the Lean reference's table, and check the examples on every
stage.
