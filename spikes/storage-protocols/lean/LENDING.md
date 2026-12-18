# Lending: hazard pointers in the per-thread proof framework

**Status (12-17): built.** `Storage/Lend.lean` (framework) and
`Storage/TreiberHP.lean` (the stack) compile with no `sorry`, and the main
theorems use only Lean's standard axioms. Differences from the design below:
completeness of the free is proved from conservation of pieces (`located`)
plus the fence argument, and when the reader holding a piece is the freeing
thread itself, from RC11 read coherence (`self_sees`). The one new graph
assumption is that coherence axiom (`coh`). `Storage/TreiberHPX.lean` is a
concrete execution (push, pop with free, push reusing the node) that meets
every assumption.

Design for the general Treiber stack with hazard pointers (any threads, any
push/pop scripts, addresses reused). It extends `Protocol.lean`, where each
thread is a state machine and every proof obligation is about one step of
one thread, for every value the step may read.

## What the program does

* **Allocator**: one atomic location `L` whose value is the set of free
  addresses (a bitmask). `alloc` is an RMW that takes the lowest free
  address; `free a` is an RMW that adds `a` back. Its messages carry the
  Stakes of the free addresses, so a free hands the whole node to the next
  allocation of the same address (the allocator's contract, now checked).
* **Push**: `a := alloc`; loop { `h := load head`; `a.next := h` (plain);
  CAS `head` from `h` to `a` }.
* **Pop**: loop { `h := load head`; if `h = 0`, return empty;
  `hp[t] := h`; fence; `h2 := load head`; if `h2 ≠ h`, retry;
  `n := h.next` (plain read); CAS `head` from `h` to `n`; on failure retry }.
  Then `hp[t] := 0`, and reclaim: loop { fence; load every `hp[u]`; if none
  is `h`, `free h` and stop }.

## Stakes

Per address `a`, a set of **keyed pieces** plus the recorded `next` value.
A key is a pair `(w, r)` of events: the piece that the head write `w`
(which wrote `a` to `head`) lends to the load `r`. All of `a`'s keys
together are exclusive ownership of the node: needed to write `a.next` and
to free. Any one key lets you read `a.next`, and every holder of a key of
`a` records the same `next` value (that is what `valid` checks).

* The head message carries, for each node in the stack, every key of that
  node not yet lent (the node's *pool*), with its recorded `next`.
* A head write `w` of value `a` lends the keys `(w, r)` of `a`, for every
  event `r`, as separate keyed messages. The next CAS on `head` takes only
  the pool, not those.
* A validating load `r` of `head` that returns `a` takes its piece `(w, r)`
  from the write `w` it read. The next store to `hp[t]` returns it.
* A successful pop CAS takes the pool; the popper keeps `a`'s keys.
* The free collects every key of `a` that it does not hold: those no load
  took and those returned. With them it holds all of `a`, and hands `a` to
  the allocator.

**ABA falls out of `valid`.** The pop's CAS withdraws the pool of whatever
it read. If `a` had been freed and pushed again, that pool would record the
new `next` while the popper's piece records the old one, so the two would
not be valid together: the case cannot happen. The popper's CAS writes the
`next` it read, which is the current one.

## What the framework adds (three things)

1. **Keyed deposits**: a write deposits, besides its message, one keyed
   message per event `r`. Local obligation: for every `n`, the write's
   exchange stays valid with the keyed parts for `r < n` added.
2. **Taking reads**: a non-RMW acquire load that takes its own keyed piece
   from the write it reads (instead of copying).
3. **Collecting steps**: a step whose inbox is computed by the framework:
   every message carrying pieces of address `a` that nobody else took. Its
   local obligation may assume the inbox is *complete* (its holding plus the
   inbox holds every key of `a`).

Completeness is the one cross-thread fact. The framework proves it once,
from the fence rule (`dekker`), for programs whose events have the
hazard-pointer shape: on the reader side, claim store, fence, taking load,
then a later store to the same slot that returns the piece; on the collector
side, the unlink write, fence, a scan of each slot that does not see the
claim, then the collect. Plus one condition on the unlink: no head write at
or after it in modification order lends keys of the same allocation, which
follows from `valid` because the popper holds those keys until the free.

## Results to prove

* `treiberHP_drf`: no data race in any execution, for any number of
  threads and any push/pop scripts (in particular, no read of a node races
  with its free or with a later allocation's writes).
* `pop_reads_current`: a successful pop's CAS writes the `next` of the
  allocation it read: no ABA.
* A concrete execution where a node is popped, freed, reallocated and
  pushed again while another thread's pop of the old node fails validation.

## Assumptions (graph facts)

RC11/C++20: reads see a write's value; release/acquire synchronizes; RMWs
read their immediate modification-order predecessor; seq_cst fences are
totally ordered with the fence rule; read coherence; modification order
agrees with program order for one thread's stores. No new assumption about
the allocator: it is part of the checked program.
