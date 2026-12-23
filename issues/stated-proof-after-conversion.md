# May a proof be given a statement that differs only in a `Nat` conversion?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's decision of 2026-12-23, option 1
- **Rules:** `logic.fn.lemma`, `logic.prop`

## Question

```proverb
#[decreases(m)]
logic fn zero(m: Nat) -> @(0 <= m) {
    if decide!(m === 0) {
        _
    } else {
        let before: @(0 <= m - 1) = zero(m - 1);
        _
    }
}
```

`m - 1` is an `Int`, and `zero` takes a `Nat`, so the argument is the
converted `to_nat(m - 1)` and the call proves `0 <= to_nat(m - 1)`. The
stated `0 <= m - 1` follows from that, and is another proposition. Is the
`let` accepted?

## Options

1. **No, as now.** A written proof has exactly the stated proposition. The
   error is at the call and says what to write: leave the statement out, or
   state it as a second step with `_`. Costs nothing.
2. **Yes, by reading the conversions away.** Where the two differ only in
   such conversions, elaboration proves the stated one from the given one.
   One more step at every written proof that does not match as it is.
3. **Yes, by the whole search of `_`.** Also accepts statements that follow
   for other reasons, so a wrong statement is found later or not at all, and
   costs a search.

Recommended: 1.

## What it blocks

Nothing: this is accepted, with the same facts at the last `_`.

```proverb
let before = zero(m - 1);
let stated: @(0 <= m - 1) = _;
```

## Log

### 2026-12-23, the correction of lemmas by a measure

Two reported programs had such a `let`. They were refused for another
reason first, which is corrected.

### 2026-12-23, thread "Fix proofs by recursion"

The owner chose option 1: the `let` stays refused. This is what the
compiler does, and the error points at the call. Recorded as
[written-proof-has-exactly-its-stated-proposition](../design/decisions/written-proof-has-exactly-its-stated-proposition.md).
