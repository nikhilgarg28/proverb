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
| Transmute: can bytes forge a pointer, or a pointer's bytes launder into an int? | No: a pointer decodes only from its own eight fragments in order; pointer fragments never decode as an integer; uninit never decodes; `bool` only from 0/1; integers decode from any data bytes (`FromBytes`); a padded struct isn't `IntoBytes`. Shares can't be forged since `Value` has no Share. | `decode_encode`, `decode_ptr`, `no_ptr_from_data`, `no_int_from_ptr`, `no_decode_uninit`, `int_from_bytes`, `S_not_into_bytes` |

## What is still open

These are honest limits of this spike, not assumptions in the theorems above.

1. **Weak memory, functional side.** `drf` and `reads_latest` cover plain
   memory. For atomics, a Corp still reasons about which value an atomic
   read returns. The examples here (lock, message passing) work. A general
   method for lock-free structures needs per-thread views of the kind
   iRC11 and Cosmo use. That's a proof-technique question: the Corp
   interface and the machine model don't change.
2. **Linking the two halves.** `Corp.lean` reasons over one sequentially
   consistent step at a time. `Graph.lean` reasons over execution graphs.
   They share Charters and permission laws, but there is no single
   theorem stating "a Corp's Triples give a Stake flow for any graph".
   That's the next theorem to write, and it's mechanical given `GStep`.
3. **Logically atomic specs and prophecy.** Needed to state what an
   `AtomicUsize::fetch_add` does for a caller, and for helping algorithms.
   Expressible as Corps. Not written.
4. **Safe memory reclamation** (hazard pointers, epochs). Expressible as
   a Corp over the ABA-aware machine. Not written.
5. **Fences** are modeled only through `sw` edges. A fence-based
   message-passing example would only change which `sw` edges the memory
   model supplies, but it isn't written.
6. **Layout** covers scalars and `repr(C)` structs. Enums (tag + payload)
   and unions follow the same pattern and aren't written.
