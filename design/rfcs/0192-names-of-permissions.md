# RFC 0192: The permissions of threads and fibers need no import

- **Status:** accepted
- **Issue:** issues/names-of-permissions.md
- **Supersedes:** none

## Summary

`Spawn`, `Suspend`, `Deadlock` and `Schedule` join the names that need no import, as `Abort`, `Heap` and `Globals` have.
RFCs 0134 and 0150 forgot to say so. Their accepted examples already use the four names without an import.

## Motivation

These names stand in the lists of functions that have nothing else to do with threads:

```proverb
fn load(path: &str) -> Vec<u8> needs(heap: &mut Heap, &mut Suspend) { .. }
```

`Suspend` is asked for by everything that waits, so it will be in many files. An import would be needed for it and not for
the `Heap` beside it.

## Design

The table of `mod.prelude` gains `Spawn`, `Suspend` and `Deadlock` of `std::thread` and `Schedule` of `std::fiber`. As with
each name there, a declaration or an import of the module hides it. `Current<t>` still needs an import: the examples
import it, and few functions name their thread.

## Rules

| Rule | Examples |
|---|---|
| `mod.prelude` | `litmus-packages/threads/suspend-needs-no-import.accept.json`, `litmus-packages/threads/suspend-is-hidden-by-a-declaration.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | Four more names in the table. A program that declares one of them keeps its own. |
| C interoperability | None. |
| Diagnostics | None. |
| Trust model and Lean model | The Lean model of name resolution has the same table. |

## Alternatives

**Import them.** Then the accepted examples of RFCs 0134 and 0150 change, and each file with a function that waits has one
more import.

## Prior art

Rust's prelude has `Send` and `Sync`. It has no permissions.

## Unresolved questions

None.
