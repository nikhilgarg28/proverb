# What should the second Reader call test?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [owner decision to cover both cases](../design/decisions/charter-spare-examples.md)
- **Blocks:** reconciling the inherent charter contract examples with written argument inference
- **Rules:** `perm.charter`, `fn.contract`, `fn.contract.determined`

## Question

At the time of review the [acceptance](../litmus/perm-charter/inherent-charter-contract.accept.prvb)
calls `Reader<Piece>::inspect(&held)` twice. The
[rejection](https://github.com/nikhilgarg28/proverb/blob/80af3056ab5216deeb3f263de4e4bbdb69de2ed3/litmus/perm-charter/inherent-charter-contract-variant-3.reject.prvb)
adds only this statement between those calls.

```proverb-loose
let (different, spare) = Share::create(Piece::empty(), Piece::valid_empty());
```

It expects P0200 at the unchanged second call. The method borrows
`&Share<R, key, e>`. It requires a proof of `e === R::empty()`. The
argument still determines the original indices. Creating a second asset
does not move the original share or change its stake. Which behavior
should the second program demonstrate?

## Options

1. Retain a negative test. Require the second call to use `different`
   explicitly while still passing `&held`. The operand belongs to the
   first asset. I recommend this option to exercise a genuine index
   disagreement. Check the appropriate diagnostic for that disagreement.
2. Make this a positive test for independence from other shares in scope.
   Keep the spare asset and both calls as written and expect 42.

Neither option changes the member signatures or the inference rule.
The old verdict is an example discrepancy. It does not establish that
any particular checker issues this diagnostic.

## Log

### 2026-12-28, PR #951

During the review of `perm.charter`, the Lean model on #933 showed that
two successive creations leave the first share valid. An explicit request
for the second key fails on the first share. The owner decision is open.

### 2026-12-28, PR #951, owner decision

Keep both tests. The [new acceptance](../litmus/perm-charter/inherent-charter-spare.accept.prvb)
retains the unchanged call after creating the spare share. The
[rejection](../litmus/perm-charter/inherent-charter-contract-variant-3.reject.prvb)
now names the spare key while borrowing the original share. Its expected
P0200 is unchanged. No language rule changes.
