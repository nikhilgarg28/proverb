# Exclusive scope holds and proof obligations

- **Kind:** decision
- **Status:** open
- **Blocks:** reconciling explicit mutable lending with the general entry rule and the older positive examples
- **Rules:** `life.lend`, `life.lend.final`, `ops.using`, `core.check.enter`, `core.check.enter.pinned`, `elab.receiver.exit`

## Question

Should the mode of a scope's entry and matching exit follow the mode of
the accessor? [Chapter 32](../spec/32-proposed-using-blocks.md) says
the hold is shared. [Chapter 13](../spec/13-core.md) requires a shared
hold at entry. [RFC 0092](../design/rfcs/0092-receiver-lending.md)
requires an exclusive loan to restore the final value and invalidate
stale facts. The implementation already uses an exclusive hold for this.

I recommend requiring a matching mode for the hold, entry and exit.
Keep a shared hold for shared accessors. An alternative is to specify
a separate exclusive outer hold and a shared hold on a distinct scope
object, with an explicit contract transferring the final value back.
That requires accounting for both holds on every exit.

## Log

### 2026-12-20, independent review

The following decided programs raise separate questions about the
contracts they rely on. Keep them unchanged until the owner decides.

* In `life-lend/mutable-scopes-restore-referent.accept`, the helper's
  signature promises no bound on its result or the restored value.
  Equality of two unknown integers does not prove that adding two fits.
  Recommend giving a bound or guarding the addition. Inferring a
  postcondition from the helper body would change modular checking.
* In `life-lend/using-lend-mut.accept`, the handle is immutable and
  `*r += 1` needs mutable dereferencing and an arithmetic proof.
  Recommend the explicit mutable binding and accessor of RFC 0092
  with a checked bound or wrapping arithmetic. Specify how the caller
  proves the final equality or grant the assertion its abort permission.
  An alternative requires rules for writes through an immutable handle.
* The `ops-for/for-lend.accept` and `ops-for/for-consume.accept` sums
  require a vector API and a bound on the sum of arbitrary u32 values.
  Decide whether to constrain the input or specify overflow behavior.
  Neither extending lookup nor automatically entering a scope would
  supply that bound.
