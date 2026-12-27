# Can local rules justify a compiler stage?

**Yes for total decisions on a defined input domain.** The hardest part was
specifying which information survives a stage boundary. The most instructive
failure was a proof that succeeded. Lean's checker and judgment agreed about
an integer literal. Both omitted a condition required by the English rule.

This is a throwaway experiment against `6537054ed`. Nothing in the compiler,
model or CI depends on it. The [earlier verified-stages spike](../verified-stages/README.md)
tested implementing lookup in Proverb and exporting it. Here we use Lean
directly to ask how to state, compose and audit the rules.

## What was tried

[The review index](Rules.md) links **51 different English rules** to 51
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

The first 35 exercise existing functions. Some are small boundary claims,
such as the choice between two method candidates. Others cover arbitrary
inputs of a recursive type. The last 16 concern new code in this directory.
The 51 IDs measure breadth. They are neither a count of fully implemented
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
`ConstOk`. The new check rejects both malformed types. The production checkers
are unchanged. See the [issue](../../issues/core-integer-annotation-admission.md).
This concerns direct Core admission. It establishes no failure of source
elaboration.

## Cost and recommendation

The existing-function experiments took 440 Lean lines. The new ownership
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
Keep Rust differential tests. Next try two interacting locals and a branch
join with different initialization states. That tests whether the state
relation and the proof of cleanup remain local. Delay a universal proof
requirement until that experiment has run.

## Reproduce

From this directory, with Python 3.10+, Lake and the repository Lean toolchain
available, run

```sh
python3 check.py
python3 check.py --mutations --rust /path/to/proverb
```

The second command adds six deliberate changes in temporary copies and five
direct Core comparisons. The Rust probes report current behavior, so repairing
the two defects will change the report. The Lean controls enforce the expected
answers of the new check. No test requires retaining the defects.

The runner builds Lean dependencies, checks all eight local modules with
warnings treated as errors, runs 35 guards and the interpreter comparison,
and inspects the axioms of 63 named theorems.
It allows Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
It checks the review index against the English text and theorem statements.
After reviewing a changed rule, run `python3 check.py --write-index` and
inspect the diff. Fingerprints are change detectors. They do not check the
meaning of English, following links or changes inside a cited definition.
This is local tooling for the spike, outside the repository's CI contract.
