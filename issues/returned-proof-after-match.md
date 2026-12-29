# Recover the proposition of an applied call guarantee inside a match

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #974
- **Blocks:** using decoder evidence without restating its full type
- **Rules:** `fn.contract.return`, `logic.match.refine`, `logic.capture`

## Reproducer

In the [LZ4 decoder client](https://github.com/nikhilgarg28/proverb/blob/b21f5a35f/crucible/lz4/DIARY.md#where-the-language-helped-and-got-in-the-way),
bind the quantified guarantee with `#`, match the option and use the
application as an inferred proof inside a proof expression. The observed
P0300 was “a proof of a fact a call returned here”. Giving the guarantee
a typed local before the match worked. Simply binding the proof or
applying a result-independent bound inside an arm passed in isolation.

The following reduction fails without a match or a buffer.

```proverb-loose
fn give() gives(@(forall |i: Nat| i === i)) {}

fn use_it() {
    let () # (h) = give();
    prove!(0 === 0) by std::logical::sym(h(0));
}
```

The error points to `h(0)`. All three of these alternatives check.

- Supply `h(0)` directly as the proof.
- Bind `let named: @(forall |i: Nat| i === i) = h;` and pass `named(0)` to `sym`.
- Bind `let at_zero: @(0 === 0) = h(0);` and pass `at_zero` to `sym`.

## Done when

Recover the result proposition when the next lemma needs it. Check
the reduced case and retain an option-dependent regression as well.
Preserve original snapshots and the option arm.
Test that the wrong arm and a later mutated buffer cannot supply the fact.
If the exact pattern already works, keep a positive regression and record
which reduction removed the failure.

## Log

### 2026-12-28, PR #952

Found while writing the [five examples](https://github.com/nikhilgarg28/proverb/pull/952) with the driver from `6537054ed`.

### 2026-12-28, PR #961

The `sym` example gives P0300 on `6537054ed` both with and without a
preceding option match. Changing the goal to `0 === 1` in the typed
control gives P0200. In `from_typed/logic.rs`, `apply_proof` can defer
the result proposition of an open proof until filling. The
`ApplyProof` case of `proof_type` requests that proposition earlier.
The reduction isolates that timing problem. Simply removing the
typed proof binding from today's `unpack` gave P0200 instead, so the
full decoder also needs checking after the smaller case works.

### 2026-12-29, PR #974

The reduced client now checks. Calling `sym(h(1))` to prove
`0 === 0` gives P0200. A [separate client](../compiler/crates/driver/tests/proof_arguments.prvb)
checks a conditional prefix after matching `Some(size)` and binding the
quantified claim explicitly. The test rejects a claim in the other arm
and rejects a write to the output between the call and the claim.

Two changes still expose a gap.

- Name the second guarantee directly with `let result # (_, copied) =
  emit(byte, &mut out, enabled);`, match `result` and remove the typed
  binding of `copied`. Now the guarantee's outer form is a match.
  `sym(copied(0, _, _))` gives P0300. Spelling out `Nat` still leaves
  P0312 at the preceding direct application.
- In the decoder, take the right conjunct of the stated successful
  guarantee as `let copy = right(all);`. The call
  `sym(copy(j, h, _, _))` inside `Payload::Literals` gives P0300.
  Specifying `sym<Nat>` gets as far as the constructor, then P0312.

Keep the issue open. Recovering the type of an unconditional binder
does not extract the selected arm of a conditional or the proposition
behind an unannotated alias.

### 2026-12-29, recovering a conjunct

The decoder exposed a hidden premise. A right operand that needs
bounds checks is lowered under the left operand (`logic.facts.flow`).
So `p && q` in the caller had become `And p (p -> q)`, whereas the lemma
`right<p: Prop, q: Prop>(h: @(p && q)) -> @q` got a plain conjunction.
The extra argument belonged to the lowering, not to the source. After
capturing the runtime reads, `copy(_, j, h, _, _)` worked.

The draft supplies that premise from the same named proof and checks
the rebuilt conjunction in Core. It records the inferred proposition
over the values captured where the proof was bound. In the decoder,
`sym(copy(j, h, _, _))` now checks. In the reduced client, changing the
byte or mutating the buffer before the read fails with P0200. An
explicit implication in the source retains its premise.

Keep the issue open for the guarantee named directly with `#`.

### 2026-12-29, applying the returned proof

A named `#` guarantee whose outer statement is a match now applies in
the corresponding result arm. For example, the [driver
client](../compiler/crates/driver/tests/proof_arguments.prvb) calls
`sym(prefix(0, _, _))` without restating the type of `prefix`. The
elaborator selects one constructor equation about that same scrutinee
and transports the named proof along it. Core checks the transport and
the applications. If the statement already takes arguments, use it
unchanged. No unrelated goal or library implementation is consulted.

Both arms of the LZ4 decoder now accept `read(room)` from the same
`let decoded # (_, read, _) = decode(&input, &mut out);`. Taking the
third guarantee instead fails. In the smaller client the wrong arm,
a reassigned result, swapping guarantees, a different byte and an
intervening write all fail. An unrelated match cannot determine a type
argument that is missing from the applied proof.

There is a [separate follow-up](proof-argument-through-inferred-conjunction.md)
for omitting the intermediate conjunction's annotation too.
