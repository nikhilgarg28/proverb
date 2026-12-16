# What should Proverb promise about weak atomics?

Can Core describe relaxed and acquire/release communication precisely enough to prove a handoff and check an LLVM lowering?

**Yes for this fragment.** A small graph model gives us a publication theorem and concrete counterexamples. One additional condition on the graph changes an observable result. We would need to justify that condition for every enabled backend before depending on it in Proverb proofs.

This is an isolated experiment on Proverb `9c9c8afd3`. No new language rules, trust declarations, production dependencies or compiler changes. The earlier [Heap Corp spike](../corp/README.md) used sequential consistency. This one studies the memory layer independently and generates its own LLVM IR.

## The key example

All locations start at zero. In this first example both locations are atomic.

```text
Producer                             Consumer
payload.store(42, Relaxed)           f = flag.load(Acquire)
flag.store(1, Release)               x = payload.load(Relaxed)
```

When the acquire observes the release, the payload write happens before the payload read. The read must see that version or a later one. Here the only version after initialization is 42.

| Change to the example | Can the consumer get (1, 0)? |
| --- | --- |
| None | No |
| Weaken either end or both to relaxed | Yes |
| A third thread also stores 1 to flag using relaxed ordering | Yes, if the load observes the other store |

The **identity of the write** matters. A contract that inferred ownership from the numeric value 1 alone would be unsound. For a Corp, a successful synchronization event can justify a visibility fact. Transferring a unique Share still needs a single-use exchange rule. Several readers can observe a single release.

A second experiment uses [Handoff.c](Handoff.c), where only the flag is atomic and the payload read occurs inside the successful branch. The other branch never touches the payload. Lean checks the ordering of the two conflicting accesses on that branch. GenMC checks the C program. Weakening either end exposes a race. An atomic payload with weak synchronization can instead produce a stale but legal result.

## What the model checks

[Model.lean](Model.lean) defines a program as a list of threads containing loads, stores and exchanges. Each location is a distinct initialized i32. Writes use constants. Each exchange reads and writes indivisibly, returning the previous value. Flags on the instruction select the order. Loads can acquire, stores can release and exchanges can do both.

For each program, `candidates` and `consistent` jointly implement these rules.

1. Give the writes at a location distinct ranks from 1 through the number of writes there. Rank 0 is initialization. This chooses a modification order per location.
2. Give each load a source rank. An exchange reads the rank immediately before its own write. This determines the reads-from edges.
3. A release synchronizes with an acquire that reads its write or the end of an unbroken sequence of exchanges following it in modification order. An intervening store breaks the sequence.
4. Close program order and synchronization edges transitively to obtain happens-before. Reject cycles.
5. If two events touch the same location and the first happens before the second, the second must see at least the first event's rank. A subsequent write must occupy a strictly greater rank. This checks read/read, read/write, write/read and write/write coherence.
6. Optionally reject cycles consisting of program order and reads-from edges. This additional condition is taken from RC11. The base variant omits it.

The enumerator explores small complete executions. It is an oracle for testing a semantics, never a proposed algorithm for the application checker.

[Proofs.lean](Proofs.lean) proves the same-location bound, the synchronization edge for a direct read, the happens-before path across a handoff and the resulting lower bound on the payload read, for arbitrary traces meeting the stated hypotheses. `noStale` rules out initialization after the direct handoff. `payloadIff` computes the exact condition on the guarded example. The outer events there mark program order only. We have no general semantics for plain races here.

[Litmus.lean](Litmus.lean) adds ten kernel-checked finite statements using `decide`, including stale-read witnesses, store buffering, load buffering, equal-valued publications and a release sequence through a relaxed exchange. The runner prints axiom dependencies for three key theorems. All use only standard Lean foundations.

## Why the source contract matters

```text
Thread A                             Thread B
r = x.load(Relaxed)                  s = y.load(Relaxed)
y.store(1, Relaxed)                  x.store(1, Relaxed)
```

Can both reads see 1? The writes are unconditional. With the extra cycle check the answer is no. Without it the answer is yes. GenMC's RC11 and IMM modes produced the corresponding answers on the same LLVM IR. LLVM optimization at O2 preserved both results in this experiment. Neither mode is an implementation of the entire LLVM LangRef.

A forward interpreter that can read only already-executed writes excludes this outcome automatically. That choice needs a compilation argument. [Promising Semantics](https://sf.snu.ac.kr/promise-concurrency/) gives an operational account in which threads can announce future writes subject to certification. That solves a harder problem than keeping a history of completed writes. This spike uses graphs and never implements promises or certification.

The [LLVM 19 LangRef](https://releases.llvm.org/19.1.0/docs/LangRef.html#memory-model-for-concurrent-operations) defines happens-before, byte reads and [atomic constraints](https://releases.llvm.org/19.1.0/docs/LangRef.html#atomic-memory-ordering-constraints). It delegates thread creation and joining to platform techniques and refers to language standards for additional precision. Use it to choose an IR mapping. A source guarantee also needs a precise admissibility rule and an argument that every observable compiled behavior is allowed by the source. More source outcomes may be allowed than a given processor ever exhibits.

## Reproduce

Use Python 3.10+, Lean 4.36.0, LLVM 19.1.7 (`clang`, `opt`, `llc` with x86 and AArch64) and [GenMC v0.20.0](https://github.com/MPI-SWS/genmc/tree/v0.20.0) built against that LLVM. Put the executables on PATH. GenMC needs its C runtime headers. Keep its build tree available or install them. The runner uses the GenMC v0.20.0 Linux x86-64 thread harness ABI and its diagnostic wording. Assembly checks assume the tested LLVM version and baseline targets.

```sh
cd spikes/weak-memory
python3 -u check.py
```

For just the Lean definitions and proofs, run these commands from this directory.

```sh
export LEAN_PATH="$(mktemp -d)"
lean -DwarningAsError=true -o "$LEAN_PATH/Model.olean" Model.lean
lean -DwarningAsError=true Proofs.lean
lean -DwarningAsError=true --run Litmus.lean
```

## Validation and limits

[check.py](check.py) wraps Lean-emitted instructions in workers. Each result goes into a separate slot read only after all joins. For each possible tuple, one assertion fires exactly when that result is observed. A GenMC assertion violation with the exact query label counts as a witness. Other verification failures stop the run.

The comparison covers 20 named tests plus 32 seeded two-thread programs. The 388 tuples include impossible combinations. Every tuple was checked on raw and `opt -passes='default<O2>' -verify-each` IR under both models, for 1,552 GenMC reachability queries. GenMC can itself transform its input. Counts refer to distinct tuples summed across programs.

| Candidate | GenMC mode | Allowed before O2 | Allowed after O2 | Tuple differences |
| --- | --- | ---: | ---: | ---: |
| Graph plus extra cycle check | RC11 | 204 | 204 | 0 |
| Base graph | IMM | 205 | 205 | 0 |

The base graph omits many constraints of [IMM](https://github.com/MPI-SWS/genmc/blob/v0.20.0/doc/manual/references.md), including dependency reasoning. Both comparisons are observations over this corpus. No equivalence theorem follows.

- Clang's independent C builtins matched all eight forms, including LLVM `monotonic` for relaxed. The runner compiled one module per program for each CPU using `llc`. It spot-checks three instruction sequences. The AArch64 handoff used `stlr` and `ldar`, the relaxed pair used `str` and `ldr`, and both used `movl` on x86-64.
- LLVM rejected release loads and acquire stores. It accepted downgrading either valid end of the handoff to monotonic. Both GenMC modes then witnessed the stale atomic payload. Removing synchronization from Lean made the kernel reject the message-passing example as expected.
- GenMC reported a non-atomic race for each of the three weaker variants of Handoff.c in both modes. The release/acquire pair passed in both.

Skipped by design: real hardware execution, full LLVM refinement, dependency-bearing programs, loops, compare-exchange failure, fences, mixed SC, liveness, scopes, TLS, mixed-size accesses, general plain data races, arbitrary pointer lifetimes, and connecting these events to the Corp proof rules. No production test suite ran. A suitable next experiment is a one-shot publication Corp with multiple readers, explicit write identity and a proof that only one successful claim can transfer an exclusive Share.
