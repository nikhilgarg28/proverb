# RFC 0103: Explicit fixed-size loans into slices

- **Status:** draft
- **Issue:** issues/checked-array-loans.md
- **Supersedes:** none

## Summary

The owner chose explicit accessors. A caller with a proof of exact length
can pass a borrowed slice to code that requires an array loan. This draft
specifies the corresponding checked place projection. It preserves
the existing decisions on checked element projections, receiver lengths,
release proofs and the Core prelude's logical models. It changes no
accepted decision. The examples describe proposed outcomes.

## Motivation

```
let middle = &mut data[1..3];
let pair = &mut as_mut_array<u32, 2>(&mut middle);
write(&mut pair);
```

Here `write` takes `&mut [u32; 2]`. Today `as_fixed_mut` proves the
length but returns `&mut [u32]`. A copied array cannot preserve storage
identity or expose intermediate writes through valid reborrows.

## Design

Use the signatures in [array.md](../../spec/array.md). The surface call
passes the width as a const argument. Elaboration checks the ordinary
accessor contract. Its implementation uses one checked place operation
for both modes. The projection consumes the equality at the current
slice, so a proof for another slice cannot justify it. In particular,
a bound sufficient for a prefix requires first borrowing that prefix.

Core retains the original loan path. An element reached through the
array aliases the corresponding slice element. Existing rules govern
disjoint sibling ranges, the parent's suspension and reborrows. The
snapshot of a projected array has the same element list. Its array length
witness supplies the slice length proof on restoration. For a mutable
subrange, splice the restored list into the parent at the original cut.
A zero-width loan borrows an empty range without dereferencing its base.

## Rules

| Rule | Examples |
|---|---|
| `types.slice.array-loan` | `litmus/types-slice/array-loan.accept.prvb`, `litmus/types-slice/empty-array-loan.accept.prvb`, `litmus/types-slice/array-loan-width.reject.prvb` |
| `core.check.array-loan` | `litmus/types-slice/array-loan.accept.prvb`, `litmus/types-slice/empty-array-loan.accept.prvb`, `litmus/types-slice/array-loan-width.reject.prvb` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | An explicit call provides a fixed-size loan. Expected types never insert a conversion. |
| Contracts, logic and proofs | Require exact length and preserve the list of element snapshots even for a custom model. |
| Ownership and permissions | Preserve the input mode and origin. No storable borrow or new permission. |
| Erasure and runtime behavior | Erase equality evidence. Carry the original element storage and the statically selected extent. |
| Modules, compilation and caching | The ordinary std signatures are public dependencies. Include the width in instance identity and version serialized place representations. |
| C interoperability | A middle range has no enclosing array wrapper. Use an element-address representation for array loans. Lower whole-array reads and writes with valid element operations, including zero-sized elements. |
| Diagnostics | Missing equality is P0312. A slice used as an array without the accessor remains a type error. |
| Trust model and Lean model | Check equalities independently in both kernels. Add no trusted functions, pointer casts in user code or assumptions about element models. |

## Alternatives

Implicit coercion would require new inference and trait selection rules.
Logical widths alone retain the existing API but cannot supply a typed
array parameter. The owner selected the explicit form.

## Prior art

Rust's [slice methods](https://doc.rust-lang.org/std/primitive.slice.html)
offer checked fixed-size chunk views and optional access. Proverb uses
the caller's proof for the total accessor. Callers can branch on length
before asking for the loan.

## Unresolved questions

The surface choice is recorded in the linked issue. The detailed rule
awaits review. First compare Rust and Lean acceptance of the same Core
terms, including forged evidence and parent conflicts. Then exercise
typed elaboration, mutable release, erasure and C, Cranelift and LLVM
execution. Compare middle-range reads, whole-array writes, overlapping
loans, zero width and non-Copy elements with Rust and rejection tests.
