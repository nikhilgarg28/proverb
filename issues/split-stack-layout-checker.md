# The record layout checker for split stacks

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of all four recommendations on 2026-12-08, recorded below
- **Blocks:** the RFC for split stacks; the record layout checker in the compiler

## Question

The Lean model of the layout checker is `lean/Proverb/SplitStack.lean`. Its
theorem `sound` says that for a checked function every trace of the layout
semantics, whatever a call destroys, is a trace of the reference semantics.
Writing it raised four questions. The model takes the recommended answer to
each, so that it could be finished; none is decided.

**Q1. Is L2 a rule about calls or about writes?** L2 in
[design/async.md](../design/async.md), as pull request 108 amends it, says two slots live across a common
call get disjoint bytes. That is not enough. Take two slots, each live
across one call and neither across both, that are both live between the
two calls. L2 lets them share bytes, and a store to one then destroys the
other (`between` in `lean/SplitStackTests.lean`).

- **Recommendation:** L2 becomes two conditions, which is what the model
  checks. A slot written by a store shares no byte with another slot live
  after the store. A slot a callee may write (a lent one) shares no byte
  with another slot live across the call.
- **The other option:** keep L2 as written and require that record slots
  are written only immediately before a call and read only immediately
  after one. That rules out a buffer that lives in the record.

**Q2. Does the checker compute liveness, or check it?** The plan was a
backward analysis inside the checker. The model instead takes a
certificate from the compiler (the registers and slots live before each
instruction, and the slots that may be lent) and tests local conditions on
it.

- **Recommendation:** check a certificate. The checker is one pass with no
  fixed point, and the compiler's analysis stays out of what is trusted.
- **The other option:** compute it in the checker and prove the analysis.

**Q3. What ends a loan?** C15 says a slot whose address is taken is live
at every later call in its scope. The model has an instruction `scope s`
that starts or ends a scope of `s`: its contents become undefined and it
stops being lent. This assumes (A4) that nothing writes a slot through an
address taken in an earlier scope.

- **Recommendation:** yes, with A4 taken from the rule that a reference
  does not outlive what it refers to. The RFC must say which rule that is.

**Q4. Which calling convention discharges A1 to A3?** The theorem assumes:

- **A1.** The machine code carries no value in a register or a
  native-stack slot across a call (B1, B3).
- **A2.** After a call the function finds its record at the same address
  (B2).
- **A3.** A callee, and a park inside it, writes only registers, the
  native stack other than the links, record bytes at or past the call's
  extent, and lent slots.

The file's header states them in full, with A5: an address is not a value a
program computes with.

- **Recommendation:** on Cranelift and LLVM, a convention under which such
  calls clobber every register, plus a check after register allocation
  that no spill slot is live across them. A1 to A3 enter
  [the trust model](../design/TRUST.md) through the RFC.

## What the model does not show

- That a lent slot must lie below the call's extent. The checker requires
  it. The theorem does not need it, because the model's callee may rewrite
  a lent slot arbitrarily in both semantics.
- Anything about the layout algorithm, by design (C14).
- Anything about slots partly initialized: liveness is per slot, and a
  store defines a whole slot only when the slot is one cell. A larger slot
  needs `scope` before its first store.

## Log

### 2026-12-08, the Lean model

Raised while writing the model. The owner adopted split stacks (C11) the
same day and asked for the model before the RFC.

### 2026-12-08, decided

The owner accepted the recommendation on each question:

- **Q1.** L2 is two conditions: one at a store, one at a call.
- **Q2.** The checker validates a liveness certificate and computes none.
- **Q3.** `scope` starts or ends a slot's scope and ends a loan, with A4.
- **Q4.** Calls that may suspend clobber every register, and a check after
  register allocation finds no spill slot live across them.

The RFC for split stacks states these as rules and brings A1 to A3 into
the trust model.
