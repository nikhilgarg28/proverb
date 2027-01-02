# Spikes

Throwaway experiments. Each answers one question and may be deleted at any
time. Nothing outside this directory may depend on anything in it; to keep
something from a spike, rewrite it under a task.

A spike is a directory with a `README.md` that states the question, what
was tried, and the answer.

## Can Heap and Partial live in libraries?

These five Lean experiments explore how much ownership policy a library can
prove from general rules for resources and memory. They use separate models.
The first calls a Corp a “Company”. The last imports the graph definitions
and proofs from [imm](imm/README.md).

**Start with [Heap Corp](corp/README.md)** for the library boundary. For
the optimization problem, read the [IMM counterexample](imm/README.md#the-counterexample)
and then the [source model](source-memory/README.md).

### How a library can justify a load

A pointer supplies an address. The machine model specifies when a load at
that address succeeds and which value it returns. A compiler that recognizes
the load intrinsic can lower it once the caller proves that contract.

A **Corp** issues **Shares** against **Assets**. Each Share carries a
**Stake** describing its holder's rights in that Corp. The **Charter** says
which Stakes can coexist and how the total must balance against the Assets.
The library supplies a state interpretation that connects the Assets to
machine memory.

For example, the Heap Charter allows two halves of a cell only when they
agree on its value. With one half promising 42, the library can prove that
the machine will read 42. To write 7, it must recover exclusive access.
Otherwise the other half would still promise 42. The general proof rule
checks the operation against every compatible memory and every possible
holding of others. It must succeed and preserve their holdings. This is a
proof obligation and requires no runtime scan.

[Partial](imm/Heap.lean) applies the idea to disjoint field keys. Each key
records whether it has been initialized. A pair with only its first field
initialized can be split by field, but packing the whole pair requires the
second field too. The model checks this using keys and a mask. A native
implementation would also need to justify the layout of the fields.

### What changed across the experiments

| Experiment | Question and result | Where to check |
| --- | --- | --- |
| [1. Companies](companies/README.md) | Can a loan prevent premature reclaim? Editing reserves a live unit until the borrower returns the cell. The same exchange rule supports field ownership, arena generations and ranked locks. | [Loan rules](companies/Companies.lean), [lock context](companies/Context.lean) |
| [2. Heap Corp](corp/README.md) | Can the machine stay independent of PointsTo? A library proves access rules and two complete programs for all interleavings of a sequentially consistent word machine. | [General proof rule](corp/Corp.lean), [Heap proofs](corp/Heap.lean) |
| [3. Weak memory](weak-memory/README.md) | When can a consumer see stale data? The release/acquire handoff orders the payload when the acquire observes the publication. Weakening either end admits a stale result in the tests. | [Publication proofs](weak-memory/Proofs.lean), [litmus tests](weak-memory/Litmus.lean) |
| [4. Intermediate Memory Model (IMM)](imm/README.md) | Does transferring ownership also establish visibility? The worked example proves both for a thread and a migrating task. A separate counterexample shows why source proofs cannot rely on every syntactic dependency surviving LLVM optimization. | [Custody](imm/Custody.lean), [integrated example](imm/Integration.lean), [dependency witness](imm/Dependency.lean) |
| [5. Source memory](source-memory/README.md) | Which proofs survive constant folding? A semantic dependency rule handles equivalent pure expressions on a fixed event graph. A separate safety proof checks every scheduler prefix, even if a completed graph would rule out that path. | [Refinement](source-memory/Meaning.lean), [safety](source-memory/Safety.lean), [lost update](source-memory/Lost.lean) |

The distinction matters in two lines of code. A store of `(r | 1) & 1`
always writes 1. LLVM 19 folds it to a constant, removing a dependency
on the read of `r`. A store of `r` itself still depends on that read.
[Replay.lean](source-memory/Replay.lean) proves different outcomes for
the two cases in the same two-worker program.

### Reproduce the checks

Run from the repository root with Lean and Lake 4.36.0 and Python 3.10+.
These commands use temporary build directories.

```sh
python3 spikes/companies/run.py --lean-only
python3 spikes/corp/run.py
(
  cd spikes/weak-memory || exit 1
  export LEAN_PATH="$(mktemp -d)"
  lean -DwarningAsError=true -o "$LEAN_PATH/Model.olean" Model.lean &&
  lean -DwarningAsError=true Proofs.lean &&
  lean -DwarningAsError=true --run Litmus.lean
)
(cd spikes/imm && lean -DwarningAsError=true --run Check.lean)
(cd spikes/source-memory && lean -DwarningAsError=true --run Check.lean)
```

The individual READMEs give the extra steps for the Proverb compiler probes
and LLVM 19.1.7 / GenMC 0.20.0 checks. Model checking tests particular
programs. The Lean proofs use no results from those external tools.

### Open questions

- How would the production checker enforce fresh Corp identities, sealed
  operations and linear use of Shares? How much would the proofs cost?
- How should a field key relate to native byte ranges, provenance, allocation
  reuse and values that themselves carry resources?
- Can a synchronization protocol transfer rights in the source safety proof
  when the proof currently considers every possible atomic reply?
- Which other optimizer transformations preserve source observations?
  Control flow, address changes and event removal remain open. The IMM port
  is manual, and the lowering proofs concern explicitly modeled programs.

These experiments leave the language, trust policy and production compiler
unchanged. They do not establish an end-to-end proof for arbitrary Proverb
programs compiled through LLVM.
