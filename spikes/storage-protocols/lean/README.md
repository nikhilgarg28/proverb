# Storage protocols in Lean

Part 2 of the spike: the Proverb sketches in `..` (machine model, Corps,
Heap, locks, atomics, transmute) checked in Lean 4.36, with no `sorry` and
no axioms beyond Lean's standard three (`propext`, `Quot.sound`,
`Classical.choice`).

```
lake build            # elan, or PATH=/opt/lean-4.36.0-linux/bin:$PATH
```

The aim was to test the design against real-world complexity, not a
simplified model. So the machine has bytes (not words), pointer fragments,
physical addresses that dead blocks keep (ABA), relational outcomes
(malloc may fail, `read(2)` writes an unknown number of unknown bytes),
any number of Corps at once, and weak memory with no "no thin air" axiom.

## Files

| File | What it holds |
|---|---|
| `Charter.lean` | The five Charter laws, joins over finite families, function and product Charters. |
| `Machine.lean` | Processor-only machine: tagged byte blocks with physical bases, ops (load/store/copy/fill/forget/CAS/volatile), environment effects (birth/retire/writes-data/reads-data/retag), the `Step` relation, well-formedness preserved by every step, an ABA example. |
| `Corp.lean` | A Corp = a Charter family + its own interpretation `bal` of its own blocks. One global rule (`GStep`), `adequacy` (any run, any number of Corps: never faults, every Corp's books stay balanced), modular `Triple` (one Corp's proof gives the global rule), `VTriple` (a step may move Stakes of OTHER Corps into or out of a vault). |
| `Heap.lean`, `HeapOps.lean` | std's Heap as an ordinary Corp: fractional `Init` cells and allocation tokens; `malloc`, `free`, `load`, `store` proved as Triples, with malloc's failure case. |
| `Lock.lean` | A spin lock as a Corp whose vault holds Heap Stakes: CAS acquire takes the guard and the vault's contents, release deposits them back. |
| `Graph.lean` | Weak memory: `drf`, race freedom from Stakes over any execution graph whose happens-before is acyclic. |
| `GraphUse.lean` | `reads_latest`; per-byte Stakes (plain/atomic/mixed size) and `mode_switch`; message passing; RMW once-only withdrawal. |
| `Protocol.lean` | The link: per-thread proofs that hold for every value a read may return give a Stake flow for every execution graph (`protocol_ok`), so the program is race-free (`protocol_drf`). |
| `Protocols.lean` | A spin lock and Arc proved this way, plus a concrete lock execution showing the graph assumptions can be met. |
| `Publish.lean` | Persistent (duplicable) Stakes: a writer publishes versions of a node; any number of readers copy "node frozen" from the message they read and read that node. |
| `Layout.lean` | Transmute: `encode`/`decode` for scalars and `repr(C)` structs; no pointer or provenance forging. |

## The questions raised, and where each is answered

| Question (from the thread or the Proverb spike) | Answer | Theorem |
|---|---|---|
| Does one global rule suffice for many Corps, each interpreting its own blocks? | Yes: one invariant, adequacy for every run, Corps can't see or break each other's blocks. | `Corp.adequacy`, `no_fault`, `others_unchanged` |
| Can a Corp prove only its own ops and still get the global rule? | Yes. | `triple_gstep` |
| Can a Corp's holding contain another Corp's Stakes (a lock guarding Heap memory)? This is where Iris needs step-indexing. | Yes, with no step-indexing: Stakes are plain values and `bal` is a fixed predicate, so there is no circularity to break. | `vtriple_gstep`, `Lock.acquire_ok`, `release_ok`, `heap_load_justified` |
| Is Heap provable with real fractions, failing malloc and a byte machine? | Yes. | `HeapOps.load_ok`, `store_ok`, `malloc_ok`, `free_ok` |
| ABA: a freed block's address reused, pointer CAS succeeds on an old pointer. | Modeled, not assumed away: CAS compares physical addresses, so it succeeds while the logical pointers differ. Corps must prove their CAS Triples against this. | `aba_cas_succeeds`, `aba_logically_different` |
| Outcomes the machine can't predict (malloc fails, syscalls fill buffers). | `Step` is a relation; Triples quantify over every outcome. | `Step`, `malloc_ok` |
| Do Stakes rule out data races under weak memory (RC11, LLVM, IMM), including load buffering? | Yes, assuming only that happens-before is acyclic. No SC, no total order, no `po ∪ rf` acyclicity. | `Graph.drf` |
| Mixed-size atomics, atomic/plain mode switch, byte-wise atomic memcpy (seqlocks). | Mixed-size atomics conflict unless same range (C++20). The byte Charter's separation law is proved, so all three are just accesses. Switching modes is one Exchange. | `bytes_separate`, `mode_switch` |
| Do plain reads still see "the" value under weak memory? | In a race-free execution a plain read reads the hb-latest write, so Heap's sequential `Init` reasoning holds. | `reads_latest` |
| Release/acquire message passing: provable? Relaxed: rejected? | Release/acquire has a Stake flow; with a relaxed flag no flow exists for ANY Charter, as a consequence of `drf`, not an extra rule. | `mp_flow_ok`, `mp_relaxed_unprovable` |
| Can two threads withdraw the same deposit (a lock acquired twice)? | Not if withdrawals are RMWs: RMW atomicity gives once-only. | `rmw_once`, `wd_once_of_rmw` |
| Do a Corp's per-step proofs carry over to weak memory? | Yes, for Corps whose proofs hold for every value an atomic read may return and whose Stakes move along release/acquire edges. A thread is a state machine; its proof is thread-local; the only shared fact is a message invariant (what a write of value `v` deposits). From that and RC11's standard facts (reads see their source's value, release→acquire synchronizes, RMW atomicity) a Stake flow exists for EVERY execution graph. | `protocol_ok`, `protocol_drf` |
| Do real protocols fit that shape? | A spin lock (any number of threads and critical sections) and Arc (N shares; each fetch_sub passes the accumulated shares on, so a write of `v` carries `N - v`; the thread that reads 1 holds all N and frees) are proved race-free in every graph. Odd values are covered too: a CAS that reads 7 or a fetch_sub that reads 0 gets nothing it can use. | `lock_drf`, `arc_drf` |
| Can many readers take something from ONE message (OnceCell, RCU-style publication, message passing through plain acquire loads)? | Yes: a Stake may have a persistent part (Iris's "core": duplicable, `pers a ⋅ a = a`). Any number of acquire loads copy it; once sent it stays in the books, whoever withdraws the rest. The race-freedom proof carries this for every graph. Readers that see an old version read the old node, which stays frozen. | `drf` (generalized), `pub_drf` |
| Are the graph assumptions satisfiable, or vacuous? | Satisfiable: a concrete two-thread lock execution meets them. | `lockX_graph` |
| Transmute: can bytes forge a pointer, or a pointer's bytes launder into an int? | No: a pointer decodes only from its own eight fragments in order; pointer fragments never decode as an integer; uninit never decodes; `bool` only from 0/1; integers decode from any data bytes (`FromBytes`); a padded struct isn't `IntoBytes`. Shares can't be forged since `Value` has no Share. | `decode_encode`, `decode_ptr`, `no_ptr_from_data`, `no_int_from_ptr`, `no_decode_uninit`, `int_from_bytes`, `S_not_into_bytes` |

## What is still open

These are honest limits of this spike, not assumptions in the theorems above.

1. **Weak memory, functional side.** `drf` and `reads_latest` cover plain
   memory. For atomics, a Corp still reasons about which value an atomic
   read returns. The examples here (lock, message passing) work. A general
   method for lock-free structures needs per-thread views of the kind
   iRC11 and Cosmo use. That's a proof-technique question: the Corp
   interface and the machine model don't change.
2. **Proofs that use a plain read's value.** Obligations hold for every
   value an atomic read returns, and publication shows proofs can depend on
   that value (which node to read). A Treiber stack's `pop` goes one step
   further: it uses the value of a PLAIN read (`h.next`) in its CAS, so its
   proof needs "a plain read of a frozen location returns the frozen
   value". That follows from `reads_latest` once the prefix is race-free,
   which means proving race freedom and value facts together by induction
   along happens-before. Not written yet.
3. **Logically atomic specs and prophecy.** Needed to state what an
   `AtomicUsize::fetch_add` does for a caller, and for helping algorithms.
   Expressible as Corps. Not written.
4. **Safe memory reclamation** (hazard pointers, epochs). Needs a fact the
   graph assumptions leave out: the order seq_cst fences impose (RC11's
   `psc`), because a hazard pointer's "announce, fence, re-check" relies on
   it. Not written.
5. **Fences** are modeled only through `sw` edges. A fence-based
   message-passing example would only change which `sw` edges the memory
   model supplies, but it isn't written.
6. **Layout** covers scalars and `repr(C)` structs. Enums (tag + payload)
   and unions follow the same pattern and aren't written.
