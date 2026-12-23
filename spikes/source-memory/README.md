# Can safe Proverb tolerate dependency folding and still protect every access?

**Yes for the fragment tested here.** This Lean spike separates the proof that a program may touch memory from the proof of which values it may observe. The separation matters because an optimizer can remove a dependency, and an invalid access might never appear in any completed execution graph. A safety proof must still cover that access.

## What a safe call requires

The proposed language rule is that only checked code starting with a balanced allocation of Shares can run through the safe interface. A pointer supplies an allocation identity and a byte offset. It supplies no rights. The Heap Corp uses the existing Proverb Charter laws for a single cell. A wallet records the Share at each identity. Two matching halves combine to one full Share. Overlapping full ownership or disagreeing halves invalidate the balance.

[Gate.lean](Gate.lean) defines an erased execution rule and a separate local proof rule. For one naturally aligned 32-bit word per block the only valid offset is zero. The proof rule consumes the caller's wallet and returns the result and new wallet. Its successful cases include the following.

| Operation | Required Share | Returned value and Share |
|---|---|---|
| Allocate reserved identity | Full fresh | Full vacant |
| Initialize | Full vacant | Full plain with value, or full initialized atomic |
| Plain load | Half or full plain | Recorded value and unchanged Share |
| Plain store | Full plain | Full plain with new value, even for an equal-value store |
| Atomic load or store | Half or full atomic | Same Share, load observes a word |
| Swap, wrapping fetch-add, strong compare-exchange | Half or full atomic, legal orders | Old word and same Share. An update needs a paired read and write in the graph |
| Take | Full initialized cell of matching kind | Old value and full vacant |
| Free | Full vacant | Full dead, never reusable |
| Fence | Legal fence order | Same wallet. No ownership is created |

Read, write, update and fence orders have separate types. Compare-exchange uses a conservative failure-order rule and returns the observed word. An equal comparison succeeds. [Events.lean](Events.lean) describes the labels, read-modify-write pairing, success and failure cases. Allocation and free are lifecycle steps outside IMM. A fence affects ordering only. The gate tracks the initialized kind of an atomic cell, while its modification history belongs to the graph.

**Why these checks are mandatory in the model.** [Safety.lean](Safety.lean) defines the code, proof judgment and scheduler. A safe derivation must cover every possible atomic response, including responses that a later graph check may rule out. A fork splits the wallet, and a join can use only what the children return. No rule types a fault. The erased scheduler can execute an invalid program and actually fault. It never reads the wallet.

* `Safe.sound` proves that a successful local check works in any balanced memory and preserves every other holder's Share.
* `Safe.safety` quantifies over every finite scheduler prefix, including nested forks. No fault is active, no conflicting pair is enabled, and the state can step or has returned with the promised postcondition and balance.
* [Examples.lean](Examples.lean) proves the ordinary allocate-through-free program returns five and that two concurrent increments can safely split and rejoin their Shares before reclamation. The latter proof makes no claim about the final counter. Missing rights, invalid addresses, use after free, uninitialized reads, mode mismatch, invalid compare-exchange and premature reclamation are rejected.
* [Controls.lean](Controls.lean) proves that checking only one favorable reply permits an out-of-bounds fault in the erased safety machine. Checking only state equality would permit a same-value store concurrent with a plain read.

## Which values can be observed?

[Meaning.lean](Meaning.lean) changes the data relation of the [original IMM graph model](../imm/IMM.lean). It keeps the other relations and consistency rules. On a fixed path, a store depends on a read if changing just that read **can** change the stored word in some input environment. The input coordinates are event identities. Test all possible inputs, including ones different from the values observed in the current graph.

```text
initially x = y = 0
worker A                         worker B
r = relaxed_load(x)              s = relaxed_load(y)
relaxed_store(y, f(r))           relaxed_store(x, f(s))
```

If `f(r) = (r | 1) & 1`, the store always writes one. The source contract already allows both loads to return one. If `f(r) = r`, both loads returning one would require an unsupported cycle and is forbidden.

* `Source.invariant` proves source admission unchanged under arbitrary pointwise-equivalent rewrites of the pure word expressions.
* `Source.refine` proves a target IMM graph is admitted when the optimized expression table is equivalent, the target actually produces its stores, and its data edges cover uses of the optimized expressions. The proof derives inclusion of the necessary dependencies and replays IMM legality. `Source.publish` retains release/acquire publication.
* `Safe.justifiedRead` derives a unique supplying write at the same location with exactly the observed value for each matched read in an admitted graph. `Safe.distinctUpdates` excludes two read-modify-write operations in different threads consuming the same write.
* [Replay.lean](Replay.lean) links the two-worker family to checked code with two initialized atomics. `allPrefixes` proves access safety independently of graph completion. `replay` reconstructs the stores from the load labels, derives source admission under the refinement hypotheses, and gives a scheduler execution with those results. `witness` and `noCopy` establish both sides of the example.

## A safe program can still be wrong

[Lost.lean](Lost.lean) checks two workers that each do a sequentially consistent atomic load followed by a sequentially consistent store of the old value plus one. Lean constructs a legal schedule with reads of zero and two stores of one. The last write is one. No access violates the gate. Changing each operation to a single atomic fetch-add rules out both consuming that same initial write. A guarantee like “the counter increased by two” belongs in a method contract and needs a proof of the whole operation.

## Scope and open obligations

This is a candidate rule for pure data rewrites on a fixed event skeleton. It does not justify arbitrary LLVM optimization, including transformations of control flow, addresses, read elimination, speculation, mixed sizes, poison or undefined values. No general theorem excludes every form of out-of-thin-air behavior. The formal result concerns the stated graph model. GenMC checks particular LLVM programs independently.

The safety machine overapproximates atomic replies. This is conservative and can reject useful programs. A release/acquire message alone cannot transfer a Share in this prototype. A verified synchronization protocol that hands out ownership upon a justified read is still needed. Event matching is local outside the worked examples. A full implementation needs a program-wide correspondence proof covering all events, initialization, reuse, fences and thread start/join ordering. The code model has structured finite forks, two-way equal sharing, reserved identities, no reuse and no arbitrary byte ranges. It makes no claim of fairness or general deadlock freedom.

The Lean proof judgment describes what a production checker must enforce. No changes were made to the production compiler, library, accepted semantics or trust policy. A production implementation must close every bypass, including FFI and lowering, and prove or explicitly trust those boundaries.

## Reproduction

From `spikes/source-memory` with Lean 4.36.0 run `lean -DwarningAsError=true --run Check.lean`. The runner compiles the ledger and the required IMM and source modules in a temporary directory, audits theorem dependencies, and reruns the rejection examples after weakening individual rules. The required sibling modules and [upstream license](../imm/IMM-LICENSE.md) are in `spikes/imm`.

For the external checks run `lean -DwarningAsError=true --run Check.lean /tmp/source-validation` with LLVM 19.1.7 tools and GenMC 0.20.0 on PATH. [Validate.lean](Validate.lean) generates IR harnesses, runs opt with verification after every pass, emits x86-64 and AArch64 assembly with llc, and queries GenMC in IMM mode. A reachable assertion is the requested witness. The tools do not discharge any Lean proof obligation.

| Query | Before O2 | After O2 |
|---|---|---|
| Relaxed constant expression, both read one | Forbidden | Reachable |
| Sequentially consistent constant expression, both read one | Forbidden | Forbidden |
| Relaxed genuine copy, both read one | Forbidden | Forbidden |
| Separate sequentially consistent loads and stores, both read zero | Reachable | Reachable |
| Sequentially consistent fetch-add, both read zero | Forbidden | Forbidden |
