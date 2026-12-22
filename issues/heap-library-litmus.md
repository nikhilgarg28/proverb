# Reconcile schematic container examples with the checked library

- **Kind:** task
- **Status:** open
- **Blocks:** complete source coverage for the container examples
- **Rules:** `mem.containers`, `logic.fn.kinds`, `place.trait`, `heap.grant`

## Goal

Run the existing examples against concrete declarations. Preserve the
decided outcomes. Track what the type checker currently reports in
`compiler/crates/types/tests/litmus.txt`. That file records a single stage.
Removing a type diagnostic from a rejected program needs a check that the
intended later rule still rejects it.

## Cases

* The alias and accessor examples use `v.len()` in propositions and
  `v.update(i, x)` on the model. The current Vec library exposes a runtime
  length and a logical sequence `Vec::elems(snap!(v))`. Its write contract
  uses `set` on that sequence. Keep arbitrary runtime calls out of proofs.
* The for, using and closure examples need consuming iteration or a loan
  with an iterator. An owning iterator must account for the remaining
  elements and allocator permission on early exit. See the
  [allocation audit](assurance-arithmetic.md).
* The open-state examples mention `Box<Node<T>>` with a schematic payload.
  Check their payload bounds and the allocation effects separately from
  the rule on restoring an open value.
* The original place wrapper and conditional allocation examples use
  earlier grant and raw allocation interfaces. The library now separates
  the cell, the carve remainder and the allocator receipt. Check both a
  forwarding wrapper and one that changes the frame. Only the former may
  pass. Keep the return right linear.
* The equality fixtures include implementations predating the symmetry
  and transitivity obligations. Check these obligations independently of
  the selected relation. The local records fixture also uses the name
  `Box` for a failed import that now overlaps a real prelude name.

## Verification

Run the type inventory and the individual accepted and rejected programs.
Compare the diagnostics with each program's cited rule. Run the checked
allocation, place and container clients on every backend. A new spelling
may be tested alongside an existing case. Any change to a decided program
or outcome needs owner review.

## Log

### 2026-12-22, PR #359

Loading the real Heap, Vec and Box declarations and the checked logical
interfaces exposed additional diagnostics in these programs. The
[original allocation audit](assurance-arithmetic.md) already identifies
some of the affected Vec clients. No decided example was changed.
