# Can Proverb use full IMM as its source contract and lower directly to LLVM?

**The direct dependency-preserving argument fails.** This spike proves a counterexample in Lean, reproduces it with LLVM 19 and GenMC, and proves a sufficient condition for conservative lowering. It also implements the original IMM graph predicate and uses it with a Corp, Heap, Partial, threads and migrating tasks. The result is a research prototype. Production Proverb and its trust policy are unchanged.

## The counterexample

Both threads use relaxed atomics. Initially x and y are zero.

```text
A                                  B
r = load x                         s = load y
store y, (r | 1) & 1               store x, (s | 1) & 1
```

Each value being stored equals 1 for every possible input word. In the original event graph, each read has a data dependency into its store. If r and s both equal 1, each store supplies the other thread's read. This creates a cycle in IMM arbitration.

```text
read x ──data──▶ write y ──external reads-from──▶ read y
  ▲                                                │
  └──────external reads-from────── write x ◀─data───┘
```

LLVM 19.1.7 at O2 turns both expressions into the constant 1. The corresponding graph has no data edges. Lean proves that this graph with both reads returning 1 satisfies every well-formedness and consistency clause. GenMC v0.20.0 in IMM mode reports the outcome unreachable on the original IR and reachable on the optimized IR. Strengthening all four operations to seq_cst excludes it on both. This is a problem with a proposed source-to-IR contract. It establishes no LLVM bug or observed hardware behavior.

Start with [Controls.invalidRewrite](Negative.lean), [Program.forbidGenerated and optimizedExecution](Program.lean), [Fold.optimizedAllowed](Dependency.lean) and [Graph.dependentLB](Laws.lean). After the optional external checks, compare `dependent.ll`, `dependent.opt.ll` and `dependent.opt.ll.log` in the output directory.

**Recommendation.** Use IMM to check target-side reasoning. With ordinary LLVM optimizations enabled, avoid relying on syntactic dependencies for source safety. Use explicit synchronization or prove a preservation argument for each lowering policy. Using seq_cst everywhere is a sufficient discipline in the closed model studied here, with a potential performance cost. A proof for arbitrary mixed orderings through LLVM remains open.

## Which IMM?

The reference is original IMM from [weakmemory/imm at 4ca191b072df081dd3a6d9aa755959dc901b1bd0](https://github.com/weakmemory/imm/tree/4ca191b072df081dd3a6d9aa755959dc901b1bd0/src). The upstream project distinguishes IMM from IMMs and has separate hardware and traversal developments. The port targets the full graph acceptance predicate in `imm.v`. Its relations are mathematical predicates over arbitrary event identities, and transitive closure is inductive. There is no bound on graph size, number of locations, agents, or path length in the predicate. Natural numbers encode locations, values, indices and thread names, with 0 reserved for initialization in the operational examples.

| Upstream definitions | Lean counterpart in [IMM.lean](IMM.lean) |
| --- | --- |
| basic/Events.v | Event, Label, all six modes, both exclusivity flags, before, optional locations and values |
| basic/Execution.v | Graph, sb, WF, fr, rfe/rfi, coe/fre, detour, Wex, completeness, RMW atomicity |
| basic/Execution_eco.v | eco including co and fr followed by optional rf |
| imm/imm_hb.v | rs, release, sw, hb, coherence, including same-location paths, fences and RMW chains |
| imm/imm_bob.v | fwbob and bob |
| imm/imm_ppo.v | dep, ppo, arInt including detours, exclusive read and strong exclusive write cases |
| imm/imm.v | scb, pscBase, pscF, psc, ar and all five consistency conditions |

The 27 WF fields cover index uniqueness, the dependency and control conditions grouped as in the source, RMW endpoints/location/immediacy, RF endpoints/location/value/functionality, CO endpoints/location/transitivity/totality/irreflexivity, initialization, CAS dependencies and threads. Domain and range restrictions use one implication since membership in a restricted relation already implies membership in the original relation. The five consistency conditions are completeness, coherence, arbitration acyclicity, mixed SC acyclicity and RMW atomicity. Both WF and Consistent are required by Legal. This is a manual port. No mechanized Coq-to-Lean equivalence proof is claimed. See [upstream license](IMM-LICENSE.md).

[Program.lean](Program.lean) implements register and dependency evaluation, conditional addressing, assignment, branches, reads, writes, fences, fetch-add, exchange, and both CAS outcomes. It retains the source's natural-number arithmetic and adds bitwise OR and AND for the counterexample. An arbitrary finite terminating path generates a per-agent event list. Global assembly adds initializers and candidate RF and CO relations. A legal program execution must pass the graph rules. The source model allows loops through program-counter branches. It makes no fairness or termination claim.

## How the libraries fit together

[Corp.lean](Corp.lean) instantiates the actual Proverb ledger Charter with pointwise, exclusive quantities. A portfolio can cover any set of keys. Keys can be split by field or region. A book records which holder has each asset and its payload. Proofs cover splitting, recombination, holder separation, conservation with an arbitrary external frame and unique ownership. The book is logical. No runtime inventory is emitted.

[Heap.lean](Heap.lean) specializes the book to cells. Allocation issues fresh keys. Initialization, load, store and take maintain per-key access histories. Free requires every selected field vacant and retains retired identities to prevent reuse. Partial is indexed by a key set and an arbitrary mask of optional originating writes. Packing requires every field initialized. The read theorem derives the observed write from an ordered history, absence of an intervening write and coverage of every real write on the key. This last condition is essential. External writes invisible to the book would invalidate local reasoning.

[Runtime.lean](Runtime.lean) uses a second book for scheduler records. A numbered continuation identifies saved control state. A thread is pinned to a carrier. A task can resume on another idle carrier. A running job can transfer a selected portfolio to a fresh child. A completed job can transfer its remaining portfolio back to its running parent once. A retired handle stays retired through every finite suffix. Every transition preserves exclusivity of workers, affinity, custody of live fields and pairwise happens-before ordering of recorded accesses.

[Custody.lean](Custody.lean) strengthens the invariant for queued and completed portfolios. Each has an actual publication and evidence that its last accesses precede that publication. The receiving acquire must observe the right write. `resumeSafe` derives the ordering of a subsequent access for any reachable suspended portfolio. This distinguishes ownership from visibility. Multiple readers can see one write. The unique job record governs which dispatch consumes the queued state.

[Laws.lean](Laws.lean) also proves direct, fence and release-sequence synchronization, protection against stale reads, and exclusion of two competing external successful RMWs reading the same modification under the stated separation hypotheses.

## End-to-end proof

[Integration.lean](Integration.lean) connects the same graph, Corp, heap and scheduler definitions. The example consists of six initial locations, four carriers and five publications, with fourteen resource and scheduling transitions.

```text
root on 1          initialize a word, fork pinned thread, transfer the field
thread on 2        acquire, submit task, transfer the field
task on 3          acquire, suspend with continuation 201
same task on 4     acquire, take the word, publish completion
thread on 2        join task, publish thread exit
root on 1          join thread, free vacant field
```

- `Demo.allCompleted` proves the payload on every legal completed graph with the example's event set and successful flag observations. It derives all five reads-from identities. The payload read is initially unconstrained in value.
- `Demo.endToEnd` constructs a legal graph and the actual transition derivation for every natural payload. Its postcondition includes the returned value, retired storage and two retired handles.
- `Runtime.always` proves the scheduler and publication invariants for every finite execution from the initial state, independently of this example's schedule.
- [Negative.lean](Negative.lean) checks forbidden parent access, incomplete packing, premature free, use after free, double dispatch, migration of a pinned thread, double join, forged acquisition, duplicate holdings, SC cycles and RMW interference.

## LLVM proof boundary

1. [Serial.lean](Serial.lean) proves that a single order advancing program order, reads-from, coherence and from-read, with complete reads and indivisible RMWs, satisfies all five consistency conditions of any well-formed source graph. This covers all source modes and dependency relations, even if syntactic dependencies disappear in the target.
2. [Lower.lean](Lower.lean) reconstructs RF and CO from a target schedule and the origins of observed values. A well-formed source skeleton, total schedule, last preceding write rule, and contiguous RMW pairs suffice for all 27 WF conditions and the serial theorem.
3. [LLVM.lean](LLVM.lean) checks a typed instruction representation for aligned system-scope seq_cst i32 loads, stores, fences, exchanges and strong compare-exchanges. Successful and failed CAS expand differently. Word narrowing requires a bound. The instruction observations for the integrated program agree with the source labels even when the payload result is initially unknown. `LLVM.refineCompleted` proves that every completed execution satisfying the explicit SC target contract returns the original UInt32 and has a matching legal source graph, resource execution and final invariant. `LLVM.completesSC` gives a target witness for every UInt32.
4. [Validate.lean](Validate.lean) renders LLVM text, supplies a GenMC harness, runs LLVM verification and O2, emits x86-64 and AArch64 assembly, and checks the before/after IR under GenMC's IMM model. The four worker bodies project the proved successful path. Unavailable signals branch to early exit. Only the final successful receipt marks completion. Both reachability and wrong-value queries are tested. These external tests supply no Lean proof premises.

**The outstanding refinement obligation** is that actual LLVM executions of the rendered and optimized code satisfy the modeled contract, including control flow, initialization, FFI and worker behavior. The [LangRef](https://releases.llvm.org/19.1.0/docs/LangRef.html#atomic-memory-ordering-constraints) and LLVM verifier alone do not prove this. The counterexample independently rules out the general theorem for a naive relaxed dependency mapping. The seq_cst argument requires a closed program using the stated discipline, without unmodeled mixed accesses.

Other open work includes a verified transformation from arbitrary Proverb programs to these semantics, full byte layout, pointer provenance and reuse, general allocation and cancellation, a concrete queue implementation that realizes each scheduler transition, OS thread adapters, liveness and total correctness. The operational generator is connected to the dependency example. The integrated example uses an explicit event skeleton. Neither is a theorem about all source programs. The machine treats scheduler transitions as indivisible logical operations. An actual implementation must justify those transitions. The proof covers exclusive portfolios. It does not derive every possible Charter or an implementation of arbitrary read sharing.

## Reproduce

The code and the runner are Lean. From `spikes/imm` with Lean 4.36.0 on PATH, run the following.

```sh
lean -DwarningAsError=true --run Check.lean
```

This compiles the repository ledger and all proof modules in a fresh temporary directory, audits imported proof declarations and performs five negative mutations. The audit rejects additional axioms outside Lean's standard propext, Classical.choice and Quot.sound. The declaration count includes generated lemmas. The hand-written proof source contains 135 named theorems and six closed examples.

The optional external checks require LLVM 19.1.7 opt and llc, and [GenMC v0.20.0](https://github.com/MPI-SWS/genmc/tree/v0.20.0) built with LLVM 19. Use a fresh output directory.

```sh
evidence="$(mktemp -d)"
lean -DwarningAsError=true --run Check.lean "$evidence"
```

The runner writes the original IR, optimized IR, assembly and GenMC logs to the supplied directory.

The full run passed. It caught discarded CAS, address and control dependencies, a load redirected to a neighboring word and a join that failed to retire its handle. LLVM accepted all 14 harness modules. GenMC ran 26 reachability queries covering both versions of the dependency test, both outcomes for each of five payloads before and after optimization, and a deliberately incorrect payload. The external pass uses GenMC's own transformations and ABI. No native target execution or production Proverb test suite ran.
