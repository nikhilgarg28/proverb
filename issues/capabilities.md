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

The record's recommendations, K1 to K16. Each can be decided on its own,
except that K3 to K5 and K14 follow from K2, and K15 and K16 from K1.

| # | Decision | Recommendation |
|---|---|---|
| K1 | Authority starts at an entry: `main` and each defined `extern fn` may list root permissions, granted at the boundary | Yes |
| K2 | `abort` needs `&Abort`, in the core as well as the library, and `assert` with it | Yes |
| K3 | Arithmetic without `&Abort` | A mode type parameter (`Checked`, `Proved`), over two named operations, contract alternatives, or one erased argument |
| K4 | The default for an unwritten mode | Five steps over the enclosing signature, with `Checked` and `Proved` designated by the specification |
| K5 | Which operations take a mode | The checked column of `ops.split`, including compound assignment, narrowing `as` and signed `MIN / -1` |
| K6 | Allocation | `&Heap`, with the everyday containers kept, as the step now; one container family or two is decided with cleanup |
| K7 | The operating system | A `Host` permission owned by a runtime value; subsystem interfaces, with `Io` building on all of them |
| K8 | Storing a capability in a field | Allowed, with guarantees stated over reach |
| K9 | `acquire` of a `static mut` needs `&Globals` | Yes, as a gate on acquisition |
| K10 | A trusted import lists the authority for each operation it performs | Yes |
| K11 | `debug` stays ambient | Yes, as a named diagnostic exception |
| K12 | Which standard interfaces have a `Needs` | `Iterator`, `Allocator`, `Clone` |
| K13 | Names | Keep `Abort`; the rest are placeholders |
| K14 | Tests in a mode-generic body in a development build | Kept, and unable to fire at `Proved`; over specializing on the mode in development builds |
| K15 | How roots are defined | A closed set of four built-in permission types; over a declaration form for the standard library |
| K16 | An `extern fn` that lists a root, as a callback | Not admitted |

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

### 2026-12-01, PR #37 review

The review supported the direction and asked for the record to be revised
before acceptance. The record was revised:

- Guarantees are stated over a function's reach (its `needs` block, what
  its parameters hold, closures it is passed, storage it is lent), not
  over its `needs` block alone. The claims that `Drop`, `Hash` and the
  formatting interfaces cannot abort or allocate were withdrawn.
- `Globals` is described as a gate on acquisition. Storage already
  acquired and lent may be written without it.
- A bound such as `I: Fs` is described as a restriction on callers.
- Each root authorizes one abstract operation, so allocation, freeing and
  abort need no `Host` for what they do inside the host.
- The core's `abort` takes the permission as an operand.
- Roots are four built-in permission types; the grant is a rule at the
  two entry boundaries, and an ordinary call of an entry discharges its
  `needs` block (K15).
- The default mode is five steps that name `Checked` and `Proved`; no
  implementation is looked up by its `Token`.
- A mode-generic body in a development build keeps a test that cannot
  fire at `Proved` (K14). The owner asked for this and the other
  recommendations to be written in.
- An `extern fn` that lists a root is not a callback address (K16).
- `add` and `sum` are written out with their lemmas and what is compiled
  in both modes and both profiles; a routine that can fail to allocate is
  written out with each authority and each cleanup; formatting has an
  example with an effectful sink.
