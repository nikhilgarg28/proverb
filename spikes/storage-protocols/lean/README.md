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
| `Graph.lean` | Weak memory: `drf`, race freedom from Stakes over any execution graph whose happens-before is acyclic. `drf_on` needs only the part of the graph before the racing pair to be justified, which lets later proofs use race freedom inside an induction. |
| `GraphUse.lean` | `reads_latest`; per-byte Stakes (plain/atomic/mixed size) and `mode_switch`; message passing; RMW once-only withdrawal. |
| `Value.lean` | Values under weak memory: Stakes may record what a cell holds; a plain read whose Stake records `u` returns `u` (`value_read`). What an event consumes is valid (`inS_valid`). |
| `Protocol.lean` | The link: per-thread proofs give a Stake flow for every execution graph (`protocol_ok`), so the program is race-free (`protocol_drf`). A step may assume what it holds plus what it receives is valid, and (`vread`) that a plain read returns the recorded value; `vread_ok` discharges that for every graph. |
| `Protocols.lean` | A spin lock and Arc proved this way, plus a concrete lock execution showing the graph assumptions can be met. |
| `Publish.lean` | Persistent (duplicable) Stakes: a writer publishes versions of a node; any number of readers copy "node frozen" from the message they read and read that node. |
| `FenceLog.lean` | seq_cst fences as a generic proof rule: the C++ fence facts once (`SCFences`), the read rule, `dekker` (two threads each store, fence and load the other's cell: one load sees the other's store), and two helper lemmas for cells one thread alone writes (`single_writer`) and release/acquire cumulativity (`cert_hb`). Stakes never move along the fence order. |
| `Hazard.lean` | Hazard pointers: any number of readers protect, fence, validate and read a node, and a reclaimer publishes it, unlinks it, fences, scans every slot and frees it. The graph assumptions add the C++ seq_cst fence rule. Plus a concrete execution in which a validated read and the free both happen. |
| `Epoch.lean` | Epoch-based reclamation: readers read the epoch and pin with it, fence, read the node, unpin; the reclaimer unlinks, advances the epoch, fences, scans, and frees once no reader is pinned in the old epoch (a reader pinned in the new epoch does not stop it). Adds RC11 read coherence. Plus a concrete execution where the scan sees a reader pinned in the new epoch and frees. |
| `Many.lean` | Epoch-based reclamation where one pin protects many nodes: `K` nodes, each with its own `head[i]` and data cell. A reader pins once, fences, then validates and reads every node, and one unpin returns the pieces of every load that validated, in one message. The reclaimer publishes all nodes, unlinks all, advances the epoch once, fences, scans, and frees all. Plus a concrete execution with two nodes where the one unpin returns both pieces. |
| `Reuse.lean` | Hazard pointers with address reuse: one address reused by any number of successive allocations (generations), each publishing, unlinking, fencing, scanning and freeing; readers validate, read and re-check `head` (a pop's CAS) before resetting their hazard. Adds the allocator's contract (a free happens before the next allocation of the same memory) and RC11 read coherence. Plus a concrete execution with two generations and a reader that reads and re-checks in both. |
| `Treiber.lean` | A Treiber stack: any number of threads, any mix of pushes and pops, push retries that rewrite `next`, pop's CAS using the value of a plain read. Plus a concrete two-thread execution meeting every assumption. |
| `Lend.lean` | Lending, for the per-thread framework: a write's deposit split into keyed pieces (key = the load that may take it, plus an owner key never lent), a charter for them, and a conservation law over cuts (every piece is in exactly one place: a thread, a message in transit, or a pool). |
| `TreiberHP.lean` | A Treiber stack with hazard pointers, freeing and reuse: any number of threads, any push/pop scripts. Allocation is a CAS on a bitmask cell; a pop protects, fences, validates, reads `next`, CASes, resets, retires, scans and frees. Proved per thread on top of `Lend.lean`: race freedom, no ABA, the head is always a list, and a free gets the whole node back. Adds RC11 read coherence. |
| `TreiberHPX.lean` | A concrete execution meeting every `TreiberHP` graph assumption: one thread pushes node 1, pops it, scans both hazard slots, frees it, and pushes it again (reuse). The free and no-ABA theorems are applied to it. |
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
| Can a proof use the value a PLAIN read returns (a Treiber pop reads `h.next`, then CASes the head to it)? | Yes. A charter may record what a cell holds; records must agree when combined. Each step obeys two record laws, checked per step: a plain write of a cell leaves no other value recorded for it, and nothing else creates a record. Then in every justified prefix a recorded value is the value of the prefix's last write to the cell, and a plain read returns what its Stake records. Race freedom and these value facts are proved together, by induction along a rank order, so race freedom of the earlier part is available when a later read is justified. | `rec_cut`, `value_read`, `vread_ok` |
| Does it work for a real lock-free structure? | A Treiber stack with no reclamation: any number of threads each run any sequence of pushes and pops; a push may fail its CAS and rewrite `next` many times before publishing; a pop acquire-loads the head, reads `next` with a plain load and CASes the head to the value read. Proved race-free in every graph, every plain read returns the `next` frozen into the node when it was pushed, and every head write publishes a closed, read-only list. | `treiber_drf`, `treiber_reads`, `treiber_head` |
| What does the plain-read value proof assume about the hardware? | RC11's facts about plain reads, for programs that access each cell at one size and one mode: a plain read returns the value of a plain write to its cell; that write comes earlier in a rank order that also extends happens-before (no load buffering for plain reads); no write to the cell happens between them (coherence). C++ requires more: a non-atomic read returns a *visible* side effect, which happens before it. Here happens-before is derived from race freedom instead of assumed. | `PlainGraph`, `value_read` |
| Does a thread's Stake plus what it receives stay valid? | Yes, once everything before it is justified, so per-thread proofs may assume it (a pop that copies a frozen list never meets a conflicting record). | `inS_valid` |
| Can a Stake flow hand one write's content to MANY readers, each its own piece? | Yes. A Flow's messages are numbered apart from its events: an event may deposit several messages, each withdrawn at most once. All earlier results are the case of one message per event. | `Flow.msgs`, `Flow.out`, `cut_step` |
| Does safe memory reclamation work under weak memory (hazard pointers)? | Yes. The only new graph assumption is the C++ seq_cst fence rule (store, fence, later fence, load: the load sees that store or a later one). The publishing store deposits one piece of the node per possible load, whatever happens later; a load that validates takes its piece and returns it when it resets its hazard slot; the step before the free takes every returned piece and every piece no load took. |  `hp_drf`, `hp_read_before_free`, `hX0_graph` |
| Does hazard protection survive address reuse, and does it rule out ABA? | Yes, and Shares need no generation counter beyond the address. Which generation a load saw is a fact about the execution (which store it read), not the value. The only new assumptions are the allocator's contract (free happens before the next allocation of the same memory) and RC11 read coherence. A validated read happens before its own generation's free and after its initialization, and a re-check of `head` that returns the node (the pop's CAS) read the same generation's publish: a later generation can only start after the hazard is reset, and an earlier one's publish is overwritten in happens-before. | `Reuse.hp_drf`, `hp_read_before_free`, `reads_own_generation`, `aba_same_generation`, `cX_graph` |
| Does epoch-based reclamation work under weak memory? | Yes, for one node, as `Hazard`'s proof plus one lemma: a round that validates pinned in the old epoch. A round pinned in the new epoch read the advance, which comes after the unlink, so by coherence its load of `head` cannot see the node. That is what lets the free ignore readers pinned in the new epoch. No new kind of Stake; the only new graph assumption is RC11 read coherence. | `Epoch.pin_epoch0`, `Epoch.hp_drf`, `Epoch.hp_read_before_free`, `eX_graph` |
| Does one epoch pin protect many nodes at once? | Yes, with nothing new: the same pieces, keyed by the load that takes them, and one unpin message that carries the join of all its section's pieces. Each node's publish deposits the pieces of the loads of its own cell; the step before the first free withdraws every returned piece and every piece no load took. The data permission stays coarse (one Stake for all nodes' data). | `Many.hp_drf`, `Many.hp_read_before_free`, `Many.own_iff`, `mX_graph` |
| Can a Treiber stack with hazard pointers free and reuse nodes, for any threads and any push/pop scripts? | Yes, as a per-thread proof. The framework gains *lending* (`Lend.lean`): a write's deposit is split into keyed pieces, a validating hazard load takes the piece keyed by its own event, the next RMW takes only the rest, and a free collects every untaken and returned piece. Completeness of the free (it gets the whole node back) comes from conservation of pieces plus two local arguments: a reader still holding a piece would contradict the fence rule (`dekker`), and when the reader is the freeing thread itself, RC11 read coherence. Nodes are allocated from a bitmask cell by CAS (checked, no trusted contract) and reused. A pop installs the `next` recorded when the node was pushed (no ABA), and the head always publishes a duplicate-free list. No generation counter. One new graph assumption: RC11 read coherence (`coh`). | `treiberHP_drf`, `treiberHP_pop`, `treiberHP_list`, `treiberHP_free` |
| Can the fence argument be a local rule instead of a global proof? | Yes, without any new kind of Stake. Fences never carry Stakes; they only tell a proof which store a later load sees. The one cross-thread step is the generic `dekker` lemma (from fence totality and the fence rule). The rest is one thread at a time: the reader's side (a validating load cannot see the unlink) and the reader's certificate for its own hazard cell (a scan that sees this round's hazard store but reads something else read a later reset, so the reset happens before the scan). Ghost claims at fences were not needed: who takes each piece is decided by the load's own result. | `FenceLog.dekker`, `reader_side`, `hazard_cert`, `fence_lemma` |
| Are the graph assumptions satisfiable, or vacuous? | Satisfiable: a concrete two-thread lock execution meets them, and so does a two-thread Treiber execution in which the pop reads the pusher's plain write. | `lockX_graph`, `tX_graph`, `tX_plain` |
| Transmute: can bytes forge a pointer, or a pointer's bytes launder into an int? | No: a pointer decodes only from its own eight fragments in order; pointer fragments never decode as an integer; uninit never decodes; `bool` only from 0/1; integers decode from any data bytes (`FromBytes`); a padded struct isn't `IntoBytes`. Shares can't be forged since `Value` has no Share. | `decode_encode`, `decode_ptr`, `no_ptr_from_data`, `no_int_from_ptr`, `no_decode_uninit`, `int_from_bytes`, `S_not_into_bytes` |

## What is still open

These are honest limits of this spike, not assumptions in the theorems above.

1. **Weak memory, functional side.** Proofs here learn what an atomic read
   returns through message invariants (what a write of `v` deposits) and
   what a plain read returns through records. That covers the lock, Arc,
   publication and Treiber. Algorithms that depend on how different threads
   see the order of atomic writes (beyond release/acquire) need per-thread
   views of the kind iRC11 and Cosmo use. That's a proof-technique question:
   the Corp interface and the machine model don't change.
2. **Logically atomic specs and prophecy.** Needed to state what an
   `AtomicUsize::fetch_add` does for a caller, and for helping algorithms.
   Expressible as Corps. Not written.
3. **Safe memory reclamation.** Hazard pointers (one node, `Hazard.lean`;
   reuse and ABA, `Reuse.lean`; a full Treiber stack with freeing and
   reuse for any threads and scripts, `TreiberHP.lean`) and epochs (one
   node, `Epoch.lean`; one pin over many nodes, `Many.lean`) are done.
   `TreiberHPX.lean` shows `TreiberHP`'s assumptions are satisfiable.
   Not yet done: epoch reclamation inside the Treiber stack, and nodes retired across several
   epoch advances. A protocol whose fences decide ownership with no later
   load to learn it from (if one exists) would need ghost claims at fences.
4. **Release/acquire fences** are modeled only through `sw` edges (seq_cst
   fences have their own rule, used by `Hazard.lean`). A fence-based
   message-passing example would only change which `sw` edges the memory
   model supplies, but it isn't written.
5. **Layout** covers scalars and `repr(C)` structs. Enums (tag + payload)
   and unions follow the same pattern and aren't written.
6. **Values of mixed-size plain reads.** `value_read` covers cells accessed
   at one size and one mode. A plain read that spans bytes from several
   writes is race-checked (`bytes_separate`) but its value isn't tracked.
