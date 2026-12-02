# Build RFC 0003: contracts, fungibility and capabilities

- **Kind:** task
- **Status:** open
- **Blocks:** acceptance of RFC 0003, which the owner means to decide once the implementation is trusted
- **Rules:** `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible`, `fn.contract.determined`, `fn.contract.determined.gives`, `fn.contract.find`, `fn.contract.find.choice`, `perm.root`, `fn.entry.roots`, `ops.abort.authority`, `ops.no-test`, `ops.as.value`, `ops.assurance`, `mem.alloc.heap`, `static.mut.globals`, `trust.import.roots`

## Goal

The Lean model, the core checker, the type checker, elaboration and the
standard library implement the rules of
[RFC 0003](../design/rfcs/0003-fungible-contracts.md), in slices that each
leave every suite passing.

The RFC is `draft`. The owner asked for the build to start before it is
accepted, in pull requests that are merged after it. Until then every pull
request under this task says that it implements rules that do not yet
bind.

## What the compiler can and cannot do today

Measured on the branch this task was opened from.

| Area | State | Consequence |
|---|---|---|
| Permissions in `needs` and `gives` | Elaboration reports "a permission in a contract" as not yet supported | No rule about finding a permission can be built in the front end before this is |
| Generic functions, interfaces and implementations | Not in the implemented core; RFC 0001 on pull request 44 is a draft | `Fungible`, `Assurance` and `Allocator::Needs` cannot be declared or checked |
| Operators | Elaborated for `u32` and `bool` only, to two-operand primitives | `as`, the other integer types and the methods that take an assurance wait on integers and generics |
| The core's proof search | Evaluates constants, finds a known fact, and handles two special cases. It has no `linear` procedure, in the model or in the compiler | See the measurement below |
| `abort` | A statement of the core, accepted anywhere. The front end does not emit it yet | The operand of `ops.abort.authority` can be added without breaking a source program |
| Entries | `core.check.foreign` and the launcher reject any `needs` block | The grant of `fn.entry.roots` is a change to both |

**Proved arithmetic, measured.** `add`, `sub` and `mul` on `u32` were made
to need their bound in the compiler's core checker, as an experiment that
was not kept.

| Suite | Before | With the bound needed |
|---|---|---|
| `litmus-core`, accepted fixtures | 81 accepted | 16 rejected |
| `litmus/` through the front end, programs that reach the core | 42 accepted by the core | 8 rejected |

Every one of the 24 fails on an addition whose bound is not a known fact.
Most are a counter stepped under a test, `i < n` and then `i + 1`, which
`linear` would prove and the core's search cannot. One,
`multiplication-overflow-aborts`, exists to show an abort on overflow and
changes meaning under the RFC. So `ops.no-test` cannot be switched on
before the core has `linear`: nearly every program with a loop would be
rejected.

## Slices

In the order they can be built. Each is model first.

| # | Slice | Rules | Needs first | Touches |
|---|---|---|---|---|
| 1 | The four root types in the core; the grant at an executable's entry and at a defined `extern fn`; `abort` takes `&Abort` | `perm.root`, `fn.entry.roots`, `ops.abort.authority` | Nothing | Lean model, core checker, core format, the launcher's entry check, erasure of the operand, core fixtures |
| 2 | `linear` in the model's search and the compiler's | None of the RFC's; `logic.hole.linear` | Nothing | Lean model, core search |
| 3 | Arithmetic proved in the core; the checked primitives removed | `ops.no-test` | 2 | Lean model, core checker, back ends (which stop compiling a test), the 24 fixtures and programs above |
| 4 | Permissions in `needs` and `gives` in the type checker and elaboration, found by exact type, any of several, with explicit parameters fixed by a generic argument or a passed entry | `fn.contract.determined`, `fn.contract.determined.gives`, `fn.contract.find`, `fn.contract.find.choice` | Nothing in the core | Type checker, elaboration, their Lean references |
| 5 | Roots in source: `needs(&Abort)`, entries that list roots, `abort` and `assert` | `perm.root`, `fn.entry.roots`, `ops.abort.authority` | 1, 4 | Type checker, elaboration, `std` |
| 6 | `Fungible`, the declaration check, and the library's implementations | `perm.fungible`, `perm.fungible.builtin`, `fn.contract.fungible` | 4, and generics and interfaces | Type checker, `std` |
| 7 | `Assurance`, the integer methods, operators elaborated to them, `as` | `ops.assurance`, `ops.as.value` | 3, 6 | `std`, elaboration |
| 8 | One family of containers, `Allocator::Needs`, `Heap` on the system allocator | `mem.alloc.heap` | 5, 6 | `std` |
| 9 | `Globals` on `acquire`; roots on the library's trusted imports | `static.mut.globals`, `trust.import.roots` | 5 | `std`, elaboration |

Slices 1, 2 and 4 depend on nothing unbuilt and can start now. Slice 1 is
the part of the trusted base that the RFC changes, and is first.

## Required behavior

- Every slice adds its rules' examples as litmus programs, moved from the
  package cases of the RFC, with the verdicts the RFC gives.
- For each rule a slice builds, switching the rule off makes its rejected
  examples accepted.
- The model and the compiler agree on every fixture after every slice.
- Slice 3 lists each decided example whose program changes, which is F23
  of [the decision issue](fungible-contracts.md). No decided example is
  changed before the owner has seen that list.
- Each new error follows `design/diagnostics.md`, with a code, a page and
  a test of its rendered text.

## Out of scope

- Generic declarations in the core, which are RFC 0001.
- Defaults for generic parameters and the grammar of generic arguments
  that are expressions, each with its own issue.
- Threads, and whether a root permission can be shared.

## How it is verified

`cargo xtask check`, `cargo xtask diff-core`, `cargo test --workspace` and
the Lean suite on every slice, with what each printed in the pull request.

## Log

### 2026-12-02, opened

Opened at the owner's request to start the build in a pull request
separate from the RFC's. The state of the compiler and the measurement
above were taken first, since they decide the order. The Lean toolchain
could not be installed in the session that opened this: the host that
`elan` downloads from was refused by that session's network policy, so no
Lean was run there. Continuous integration runs it.
