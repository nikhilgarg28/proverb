# Capabilities: where authority comes from

- **Kind:** decision
- **Status:** open
- **Blocks:** the contracts of `abort`, `assert` and the integer operators in `std`; `std::alloc`; what an executable's entry may need
- **Rules:** `overview.rule.signatures`, `ops.split`, `ops.abort`, `ops.assert`, `mem.containers.sys`, `static.mut.acquire`, `text.debug`, `trust.import.all-trusted`

## Question

`overview.rule.signatures` says there are no ambient capabilities, and five exist: any function may abort, make a `System` allocator, import and call a system call, acquire a `static mut`, and write to standard error with `debug`. Should authority be given to the entry and passed down through signatures, and how is arithmetic then written in a function that may not abort?

## Where

[design/capabilities.md](../design/capabilities.md), which gives the
options and what each costs.

## Options

The record's recommendations, K1 to K13. Each can be decided on its own,
except that K3 to K5 follow from K2.

| # | Decision | Recommendation |
|---|---|---|
| K1 | Authority starts at an entry: `main` and a defined `extern fn` may list root permissions in `needs` | Yes |
| K2 | `abort` and `assert` need `&Abort` | Yes |
| K3 | Arithmetic without `&Abort` | A mode type parameter (`Checked`, `Proved`), over two named operations, contract alternatives, or one erased argument |
| K4 | The default for an unwritten mode | From the enclosing signature alone |
| K5 | Which operations take a mode | Only the checked column of `ops.split` |
| K6 | Allocation | `&Heap`, with the everyday containers kept; over one container family that takes its allocator at every call |
| K7 | The operating system | A `Host` permission owned by a runtime value; subsystem interfaces, with `Io` building on all of them |
| K8 | Storing a capability in a field | Allowed |
| K9 | `acquire` of a `static mut` needs `&Globals` | Yes |
| K10 | A trusted import asserts it uses no root permission it does not list | Yes |
| K11 | `debug` stays ambient | Yes |
| K12 | Which standard interfaces have a `Needs` | `Iterator`, `Allocator`, `Clone` |
| K13 | Names | `Abort`; the rest are placeholders |

## Least committal choice

None is needed. Nothing in the specification, the model or the compiler
changes until this is decided.

## Log

### 2026-12-01, the capabilities record

Raised with the record. Before it was written the owner said: an entry
declaring what it needs and being given the language's permissions that
way is right (K1); storing a capability is acceptable (K8); the operating
system should have two levels, subsystems and bundles (K7); and arithmetic
should be explored through generics, with one interface the compiler knows
(K3). On allocation the owner leaned to removing the implicit allocator
and keeping only the allocator-passing containers. The record recommends
the other option for K6, because without `Drop` every container is
released by hand and `?` is refused while one is live; that difference is
for the owner to settle.
