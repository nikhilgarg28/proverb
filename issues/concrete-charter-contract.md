# A concrete charter argument in an erased method contract

- **Kind:** task
- **Status:** closed
- **Closed by:** PR #864, which substitutes trait argument evidence in both kernels
- **Rules:** `gen.trait.contract.restate`, `core.check.trait`, `perm.charter`

## Goal

Check an implementation's contract after substituting the concrete charter
for the trait parameter. A matching contract must pass, and changing the
required equality to disequality must still give P0200.

## Reproduction

Start with [charter-relay](../litmus/perm-charter/charter-relay.accept.prvb).
Replace the implementation with the following one and change the call to
`certify<Piece, bool, key, e>(&share)`.

```proverb
impl CertifyDeed<Piece> for bool {
    #[attr(Erase)] fn observe<key: Asset<Piece>, e: Piece>(
        share: &Share<Piece, key, e>
    ) -> @(Piece::valid(Piece::empty())) needs(h: @(e === Piece::empty())) {
        let found = Share::validate(&share);
        prove!(_) by |g: Goal| g.search(names!())
    }
}
```

## Log

### 2026-12-26, PR 864

The owner reported this while testing the relay. On the pre-review compiler,
`proverb typecheck` accepts this implementation and `proverb check` gives
P0200 on `observe` when comparing contracts. Replacing `===` with `!==`
in the implementation's requirement gives P0200 at source type checking.
The matching implementation also fails with P0200 in the review follow-up
through `proverb_testkit::litmus::report`. The generic implementation for
`By<R>` runs and returns 42.

Check how the trait parameter's bounds and evidence reach the comparison.
In Rust, `lead_at` gives the parameters after `Self` empty bounds, while
`type_terms` uses those bounds to substitute dictionaries. Check the same
case in the Lean model before changing the representation.

### PR #864

Both kernels now carry the evidence for bounds on the trait arguments
through contract substitution. The regression test
`concrete_charter_contract_uses_argument_evidence` accepts the matching
`CertifyDeed<Piece> for bool` implementation and checks that changing
the requirement to disequality still gives P0200.
