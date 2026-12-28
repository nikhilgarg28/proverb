# Can local rules justify a compiler stage?

**Yes for total decisions on a defined input domain.** The hardest part was
specifying which information survives a stage boundary. The most instructive
failure was a proof that succeeded. Lean's checker and judgment agreed about
an integer literal. Both omitted a condition required by the English rule.

This is a throwaway experiment against `6537054ed`. Nothing in the compiler,
model or CI depends on it. The [earlier verified-stages spike](../verified-stages/README.md)
tested implementing lookup in Proverb and exporting it. Here we use Lean
directly to ask how to state, compose and audit the rules.

[Transformations](Transformations.lean) binds all 55 indexed claims and
the seven concrete stage decisions to the shared site interface. Its
result adapter keeps an unsupported pipeline port blocked. The compiler
and the current validity models have no dependency on the spike.
`check.py` builds and checks these bindings with the rest of the experiment.

## What was tried

[The review index](Rules.md) links **54 different English rules** to 55
specific theorem statements. A row means that the stated claim has been
proved. Many rules contain several more requirements. For example, the
assertion trace theorem checks evaluation order and when a message runs.
It does not check permission handling or the lifetime of borrowed inputs.

| Experiment | Rule IDs | Evidence |
|---|---:|---|
| [Configuration, package edges, test discovery and assertions](Selection.lean) | 12 | Properties of the existing reference functions on parsed inputs |
| [Resolution and coherence](Resolution.lean) | 12 | Properties of the existing reference, including induction over all scope stacks, import trees and ordered orphan heads |
| [Numeric typing and primitives](Numbers.lean) | 11 | Existing source literal admission, Core checker, Core judgment and primitive computations |
| [Ownership](Ownership.lean) and [composition](Contract.lean) | 15 | A new executable fragment, independent derivations of acceptance and rejection, Core checks and erasure simulation |
| [Integer type admission](Widths.lean) | 1 | A proposed stronger predicate and an executable counterexample to the current boundary |
| [Multiple locals and control flow](Branch.lean) | 3 more | Joins, the resulting occupancy and conditional values. A second claim for linearity also covers transfers |

The first 35 exercise existing functions. Some are small boundary claims,
such as the choice between two method candidates. Others cover arbitrary
inputs of a recursive type. The remaining claims concern new code here.
The 54 IDs measure breadth. They are neither a count of fully implemented
rules nor a random sample from which to estimate the rest of the compiler.

## Proposed inputs and outputs

[Interfaces.lean](Interfaces.lean) checks the following choices against the
existing Lean types. Its adapters call existing functions. The `FrontEnd`
and `Backend` structures list the joins that still need implementations.
Merely defining a record does not certify its producer.

| Stage or query | Input | Successful result |
|---|---|---|
| Build planning | Resolved manifest snapshot, crate roots, package configuration and target | `Plan` with crate identities, active dependency edges, reserved names, pointer width and alignment |
| Lexing | File identity, bytes and source block | Same source with an array of tokens and byte spans |
| Parsing | Source and tokens | `SFile` with a flat concrete tree and line starts |
| Selection and discovery | Plan and parsed files, opening new files on demand | Active `SPackage` trees and the plan |
| Expansion | Selected syntax | Expanded trees with generated-node to source origins |
| Resolution | Expanded packages, prelude and reserved names | `TFile` trees with per-token resolved definitions, plus resolution records |
| Trait solving and coherence | Resolved world, receiver, application, indices and assumptions | Evidence for the selected application, or an explained rejection |
| Typing | Resolved trees and a trait solver | Per-node types, modes, indices, callees and evidence paired with the input |
| Proof search | Program, local logical context and expected proposition | Candidate kernel term |
| Proof checking | Goal and candidate term | Kernel success or an error |
| Elaboration | Typed package and proof search query | `Kernel.Program` with origins for generated statements |
| Core admission | Elaborated program | Same program paired with a proof that `Program.check` succeeded |
| Linking, specialization and erasure | Checked program and specialization policy | `Erase.IProgram` with target layout |
| Core and IR interpretation | Respective program, main entry and fuel | Returned cells, abort, stuck or out of fuel |
| IR validation | Erased program and target | Proof of the supplied target-specific IR judgment or a validation error |
| Native code generation and linking | Validated IR, target, ABI and backend profile | Image for that target, such as linked bytes or a loaded JIT entry |
| Native execution and comparison | Image, target and entry result type | Mathematical integer result after ABI decoding, or abort, for the supported entry shape |

[Tests.lean](Tests.lean) runs three valid direct Core programs through the
existing checker and Core interpreter, then erases them with each of the
share and specialize policies and runs the IR interpreter. Both must agree
with the expected integer, including a result of 2^32 on a 64-bit target.
These exercise real joins in addition to the fragment proofs below. There is
no native execution in this experiment. Comparing pointers or aggregate
results would need a richer observation.

Three boundaries deserve particular care.

* **Keep facts typed.** The existing typing report contains printable facts
  and skipped ranges. The proposed elaborator input retains structured
  decisions. A call may need a mode, implementation, logical arguments and
  conversions even when its displayed result type is unchanged. A production
  format still needs complete logical identities, coercions and origins.
* **Keep queries local.** Trait and proof search run in the context where a
  requirement arose. Proving a proof term valid is different from proving the
  automatic search complete for the language's specified search procedure.
* **Separate gaps from verdicts.** Excluded input, a skipped subtree, a stuck
  interpreter or a fuel limit cannot count as a language rejection. The current
  adapters still expose raw stage reports. A production join must inspect gaps
  before passing an output along. A pair of matching timeouts proves nothing.

## How much of the proposed contract works?

A stage fixes an input domain, an output type, an error type and a checker.
Inside the stage, each rule can use the shape of evidence it needs.
A straight-line block uses a sequence of steps. A branch needs two
subderivations from the same starting state and a separate join judgment.
The algorithm computes the resulting state and code. The proof constructs
the derivation in Lean's logic. A pass such as lexical lookup can use
induction on the scope stack directly.

`Stage I O E` has independent `valid : I → O → Prop` and
`rejects : I → E → Prop` relations and a total `check : I → Except E O`.
For deterministic decisions prove the two biconditionals

```lean
check i = .ok o    ↔ valid i o
check i = .error e ↔ rejects i e
```

These imply total coverage of the input type and disjointness of the
verdicts. `Stage.thenDo` proves both equivalences for the composition. A
downstream error must exhibit a valid intermediate. The executable function
only computes the intermediate once. The derivation lives in `Prop`.

Use a domain subtype when only part of the input language is modeled.
Prove that upstream outputs meet the next domain. Where several answers are
permitted, use observational equivalence or acceptance completeness instead
of demanding that one algorithm produce every possible answer. For a
potentially diverging execution, use a step simulation and a separate
termination claim on the intended domain. A fuelled run alone cannot supply it.

### Using an existing checker

[Existing.lean](Existing.lean) packages the unchanged
[`orphanCheck`](../../lean/Reference/Organization/Modules.lean#L70) as a stage.
For the ordered head test in `mod.coherence.orphan`, the implementing crate
must own the trait or meet the inductive [`Anchored`](Resolution.lean) rule.
The proof of `orphan` connects that rule to the existing list algorithm.
The input already contains normalized heads. The proof says nothing about
the correctness of normalization or the rest of coherence. This helper is
a standalone reference decision. The proof does not establish that the
source checker invokes it on every implementation.

For an existing function used inside the source checker, see
[`literalFits`](../../lean/Reference/Types.lean#L135) and the
[range theorem](Numbers.lean#L27). The theorem applies at its
[call site](../../lean/Reference/Check.lean#L6769). Verifying that the caller
supplies the right type, sign, magnitude and target is a separate job.

`Stage.ofDecision` derives rejection from the absence of any valid output.
This works when the rule only specifies the verdict. It erases the choice of
error in the wrapper, leaving the original diagnostic available to other
callers. Use the full `Stage` contract to certify a specific error code.
An implementation that skips cases or runs out of fuel needs a separate
account of coverage before its failures can be treated as rejections.

Lean treats `partial def` as opaque in proofs. For example, the existing
[`zonk`](../../lean/Reference/Check.lean#L218) follows type substitutions.
To reason about a recursive traversal like this, isolate the recursion and
prove termination on well-formed inputs, or use an explicit bound and prove
it suffices on that domain. A wrapper cannot supply the missing theorem.

### A complete small example

The ownership fragment has one immutable local, an arbitrary list of already
typed assignments, by-value calls to a consuming sink and unused logical reads.
A natural number identifies the payload. Class checking takes a list of field
classes and declaration marks. Field type derivation and any destructor body
are inputs already checked elsewhere. The example excludes control-flow joins,
borrows, permissions, subplaces, generics and interacting locals.

1. `Admissible` and `Classification` describe permitted declarations and their
   resulting classes. `classes` connects them to the Boolean field checks.
2. `Step` describes a single lowering, the resulting slot and observable
   events. `Valid` chains steps and requires `Finish`. `Reject` requires a
   legal prefix ending at an illegal command or an unconsumed linear value.
3. `correct` proves by induction on the input that the computation supplies
   the appropriate derivation. `complete` and `reject_complete` go back by
   induction on the derivation. `unique` proves the emitted code deterministic.
   `linearOnce` proves exactly one transfer of a live linear payload.
4. `preserves` checks the generated code against a separate instruction
   checker. `erasure` proves equality of the source and runtime event traces,
   including order, payloads and cleanup, for arbitrary stale storage bits.
5. `checkedThroughErasure` composes these results from marks and commands to
   runtime. `compile.errors` gives the converse for each stage's error.

For example, assigning 42, taking a snapshot and exiting with a managed
value emits `store 42, ghost, drop, endLocal`. The runtime observes one
drop of 42. With a linear value, the same commands must reject at exit.
Removing the finalization requirement would lose this distinction.

The surface needs three slot states. After a move an immutable local may
not be assigned a second time. Core needs only empty or full. The erased
runtime needs just the payload. The simulation explains why each loss of
information is legitimate.

### Multiple locals and nested joins

[Branch.lean](Branch.lean) replaces the one slot with a state indexed by
`Fin n`. A transfer checks the source, destination and class together. A
move invalidates the source and a copy leaves it live. Each conditional
checks both arms from the same state. The result summarizes what every
continuation may assume, independently of the runtime choice.

| Incoming states of one local | State after the join | Work on the incoming edges |
|---|---|---|
| Both fresh | Fresh | None |
| Both live | Live | Keep the value chosen by the guard |
| Neither live, at least one spent | Spent | None |
| Only one live, plain or Copy | Spent | Forget the live value |
| Only one live, managed | Spent | Drop on the live edge only |
| Only one live, linear | Rejection | Identify a local whose obligation differs |

An initially unassigned immutable local is a useful test. If just one
branch assigns it, a later read fails because one path has no value. A
second assignment also fails because the first path already assigned it.
A single available/unavailable bit loses this distinction.

Consider three managed slots in declaration order. Initialize slot 2 to 55.
On the outer true arm initialize slot 0 to 11, then either move it into
slot 1 or just read it. On the outer false arm read slot 2. At the inner
join either slot 1 or slot 0 drops 11. On the outer false path neither
does. Slot 2 always drops 55 at exit. [BranchTests.lean](BranchTests.lean)
checks all three traces, plus a case where two simultaneous drops must
run newest first. There are no runtime availability flags.

[BranchSemantics.lean](BranchSemantics.lean) proves the independent
instruction checker accepts the generated code. It can track just
occupancy. The source denotation describes effects without invoking the
checker. `throughErasure` relates it to an interpreter over raw memory for
all guard choices and all initial memory contents. `branchValue` relates the
payload of each live merged slot to the conditional of the source values.
The instruction language here is a small model. A refinement into the
full Chapter 13 join, jump, logical arguments and proof terms remains open.

[Conservation.lean](Conservation.lean) gives a second, global proof for
`types.class.discard`. Fix an arbitrary payload. For any subprogram, its
initial live count plus introductions along the selected route equals its
final live count plus transfers to the sink. An internal transfer between
slots changes neither total. Exit disallows outstanding linear values, so
`linearCount` equates introductions in the source and transfers in the
erased trace. Repeated equal payloads are counted with multiplicity. This
is a counting theorem. Distinguishing identities with equal payloads
would require an additional identity in the model.

[Correspondence.lean](Correspondence.lean) states the whole source
property without mentioning the checker or even the target language.
`Legal k p` means there is a derivation of the source meaning from fresh
slots and no outstanding linear obligation at exit. The end-to-end results
for this input domain are

```lean
(∃ c, (compile k).check p = .ok c)    ↔ Legal k p
(∃ e, (compile k).check p = .error e) ↔ ¬ Legal k p
```

In particular the meaning of the program can be reviewed independently
of the algorithm chosen to decide it. Both use the same formal rules for
a step and a join. Checking those rules against the English is a human
review obligation.

### What scaled

| Experiment | Lean lines | What was proved |
|---|---:|---|
| Single local and reusable stage contract | 508 | Class assignment, acceptance, rejection, instruction checks and erasure |
| Additional multiple-local model | 242 | Transfer, arbitrary nested joins, success and rejection in both directions, scope exit |
| Additional instruction and runtime semantics | 249 | Instruction legality, branch value and event preservation |
| Additional global invariant | 117 | Linear payload conservation across moves and joins |
| Source legality and correspondence | 36 | Acceptance and rejection against the source meaning alone |

The extension adds 644 lines of model and proof plus 99 lines of tests
and measurement. It reuses `Kind`, `Stage` and `thenDo`. The input already
has field classes and correct local indices. There is no new proof of
class inference or name resolution in these counts. The number of locals
and the nesting depth are parameters to one proof, so adding a local
requires no new theorem. The hard new parts were relating the two incoming
states, expressing cleanup on just one edge and showing that changing the
slot of an obligation preserves its count.

[Scale.lean](Scale.lean) varies locals and consecutive two-way branches
with a shared continuation. With 128 of each there are 2^128 possible
routes. The proof quantifies over them. The timing harness runs two
concrete routes and checks their entire cleanup traces. On this shared
machine the first instruction checker took 7.14 seconds on that input.
It repeatedly evaluated previous occupancy masks. Materializing the mask
at each join took 0.45–0.60 seconds over three subsequent runs, with
0.18–0.22 seconds for the source checker. `saved_eq` proves that looking
up the saved mask gives the same function. These interpreted Lean timings
are sensitive to machine load. The merge
still scans every local. It need not enumerate paths.

### What would make a stage authoritative?

Separate the following questions in any progress report.

1. **Rule coverage.** Which clauses of each English rule have an
   independently reviewable formal statement? One rule may have several
   statements across stages. Conversely a single invariant may depend on
   several rules. The index records selected claims, not whole rules.
2. **Derivation coverage.** Does every constructor of the formal relation
   have a justification? Can a derivation drop a subtree or finish with
   an unresolved obligation? For example, all individual moves in a
   program that leaks a linear value can be legal. The final-state rule
   and conservation theorem are separate obligations.
3. **Implementation coverage.** On a declared input domain, prove that
   every result or rejection is justified and every required case is
   handled. Show that each stage produces inputs the next one supports.
   Prove any adapter preserves the relevant meaning. A proof checker
   and a proof searcher have different completeness obligations.
4. **Independent checks.** Run decided litmus cases against the formal
   semantics and compare the executable implementations. This can catch
   a poor translation of English. Agreement on examples leaves untested
   inputs open. The Lean proofs here say nothing directly about Rust.

A complete formal semantics could itself define the language if adopted
as normative. A proof that an algorithm realizes it is an additional
result. Counting a link for every English rule establishes neither. The
English spec remains normative. This experiment is outside the production
coverage inventory and uses the existing reference functions where stated.

## A successful proof exposed an incomplete specification in Lean

`constant` proves both directions between the actual `constTy` function and
`ConstOk` for an integer operand. `crosses` connects these to the source
checker for a positive width and legal sign. The sign premise is essential.
An unsigned `-0` must fail before it becomes indistinguishable from zero.

Neither Core definition receives the target. Test a parameterless function
returning 0 with the same annotation on its literal and return type on a
64-bit target. Both implementations accept an integer tagged as target-sized
but carrying width 32. Lean also accepts width 7. Rust rejects width 7 later
during IR validation. Both reject 256 as a `u8` during Core checking.

`targetWidth` proves an alternative against a separate width relation and
`ConstOk`. The new check rejects both malformed types. The fix is tracked separately in the
[Core admission issue](https://github.com/nikhilgarg28/proverb/blob/ed31ca2a4e34e986b31fed2a53452afcee72774f/issues/core-integer-annotation-admission.md).
This concerns direct Core admission. It establishes no failure of source
elaboration.

## Cost and recommendation

In the initial experiment the existing-function proofs took 440 Lean lines. The new ownership
model and stage contract took 508, of which the executable lowering
(`lower`, `finish`, `check`) occupies about 22. Interfaces, executable tests
and the width experiment add 330. These are physical lines including comments.
The expensive reasoning was about prefixes, terminal obligations and which
facts could be forgotten. Finite Boolean case splits were cheap. The one-local
fragment is too small to estimate the cost of a whole borrow checker.

Start production work with a narrow typed boundary and an independently
reviewable relation. For each observable decision link the exact claim,
make the success and error domains explicit, prove both directions where
appropriate, and test that changing the implementation invalidates the proof.
Keep Rust differential tests. The next risk is refining the branch model into real
Core instructions with logical parameters and places. Test that boundary
before requiring proofs everywhere. Borrowed places, partial moves, loops,
early exits and divergence remain outside this experiment.

## Reproduce

From this directory, with Python 3.10+, Lake and the repository Lean toolchain
available, run

```sh
python3 check.py
python3 check.py --scale --mutations --rust /path/to/proverb
```

The second command adds a scaling run, ten deliberate changes in temporary copies and five
direct Core comparisons. The Rust probes report current behavior, so repairing
the two defects will change the report. The Lean controls enforce the expected
answers of the new check. No test requires retaining the defects.

The runner builds Lean dependencies, checks all 15 local modules with
warnings treated as errors, runs 62 guards and the interpreter comparison,
and inspects the axioms of 85 named declarations.
It allows Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
It checks the review index against the English text and theorem statements.
After reviewing a changed rule, run `python3 check.py --write-index` and
inspect the diff. Fingerprints are change detectors. They do not check the
meaning of English, following links or changes inside a cited definition.
This is local tooling for the spike, outside the repository's CI contract.
