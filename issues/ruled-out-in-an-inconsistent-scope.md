# Ruling out a disjunct independently of an unrelated contradiction

- **Kind:** decision
- **Status:** closed
- **Closed by:** Nikhil chose option 2 on 2 January 2027. He accepted RFC 0255 at 04:33 UTC.
- **Blocks:** nothing
- **Rules:** `logic.hole.ruled-out`, `logic.hole.fact`

## Question

May a hole use a disjunction and a denial of one side when the surrounding
scope also proves `False` for an independent reason?

```proverb
logic fn f(p: Prop, q: Prop, r: Prop, h: @(p), n: @(!p), o: @(q || r), m: @(!q)) -> @(r) {
    _
}
```

The compiler accepts this program. The proof uses only `o` and `m`. Deleting
`h` and `n` leaves that proof available. Deleting `m` would leave only an
unrelated contradiction, which cannot establish `r` under RFC 0202.

## Options

1. Keep the text in #1039. Refuse to rule out any side whenever the other
   facts already prove `False`. The example would be rejected.
2. Permit a proof that independently rules out a side using its denial.
   Keep the example accepted and clarify the rule to say which facts
   count when testing whether the contradiction was already present.

## Log

### 2026-12-30, PR #1079

[Review of the compiler change](https://github.com/nikhilgarg28/proverb/pull/1079#issuecomment-8229629819)
reported the difference. The compiler keeps the existing verdict pending
the owner's decision.

### 2027-01-02, RFC 0255

[Nikhil’s decision as reported on PR #1357](https://github.com/nikhilgarg28/proverb/pull/1357#issuecomment-8297873292) settles the question at 03:07 UTC.
Nikhil chose option 2. The given disjunction and the denial suffice
without either fact about `p`. Building the disjunction from a side
and then using that side’s denial would use the contradiction itself.
See [the decision record](../design/decisions/independent-disjunction.md).
