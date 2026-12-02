# Hidden-key confinement probes

These are open design probes for [scoped retirement](../../issues/threading-scope-exit-condition.md),
not registered or decided corpus expectations. They test a key stored in an
earlier field of an otherwise unindexed package. Each file is a separate
package. Read the distinctions below before treating any result as a
confinement verdict.

The programs use the existing Scope interface. Share wraps Inside in a
linear value; it does not invent a share-minting primitive or split Alive.
The pinned Scope token stays separate, except in the explicit negative
control. A concrete Inside may be an inert reference: hiding that reference
would not itself grant access after its lender ends. A counted liveness
share needs its own sound mint/return and lifetime interpretation before
this can become a complete storage-safety test.

The source spelling Share<S>(key) applies a logical index. The key is a
field of Packed<S>; it is not a logical parameter of Packed. This is the
hidden-field case, unlike Stash<k> in the existing pinned-token fixture.

## Cases and intended boundaries

| File | Question | Intended interpretation |
|---|---|---|
| [owned-roundtrip.open.prvb](owned-roundtrip.open.prvb) | Pack and unpack an already-owned linear wrapper using a key field | Ordinary dependent packaging should preserve the value; no scope is ended |
| [hidden-share-return.open.prvb](hidden-share-return.open.prvb) | Return Packed<S> from using while its key is hidden in a field | Open: the pinned token is left for exit, so its pinning rule alone does not answer this case |
| [hidden-token-return.open.prvb](hidden-token-return.open.prvb) | Put the pinned token itself into the same kind of hidden-key package | Must reject for the existing token rule; this is a control, not a new ownership policy |

All use .open because these design probes have no registered semantic
verdict. The intended pinned-token rejection comes from
core.check.enter.token; the decided corpus fixture remains unchanged.
If hidden-share-return is eventually accepted, that alone demonstrates
neither a use-after-free nor a working liveness-share scheme: the capabilities
available through Inside and the ability to retire its owner still matter.

## Reproduction

From compiler/, build the CLI and run each file as its own package:

```sh
cargo build -p proverb-driver
for probe in ../design/threading-confinement/*.prvb; do
    target/debug/proverb parse "$probe"
    target/debug/proverb typecheck "$probe"
    target/debug/proverb check "$probe"
done
```

## Observed result

Run on 2026-12-02 against compiler/model revision
9c54b96dbab7b0ed57ba05b4a04411ccd00df971, with rustc 1.100.1:

| Probe | Parse | Name/type-only check | Full check |
|---|---|---|---|
| Owned round trip | Pass | Pass | P0300: generic structs/functions unsupported in elaboration |
| Hidden share return | Pass | Pass | P0300: generic structs/functions unsupported in elaboration |
| Hidden pinned-token return | Pass | Pass | P0300: generic structs/functions unsupported in elaboration |

The negative control also passes type-only checking. Thus these results
establish neither the desired rejection nor key nonescape; all full checks
stop before the relevant ownership reasoning. No runtime or Lean proof was
run. Core generic support and the using/lifetime interpretation must advance
before these probes can produce the requested semantic verdict.

## Next boundary

Instantiate this packaging pattern with the selected liveness-share API,
then test dependent-field escape, restoration inside the hold, invariant
storage, and leak wrappers. Do not invent a trusted share-minting operation
just to make that example compile. A count-based restoration protocol or a
closure returning complete ownership may establish safety without proving
a universal ban on hidden-key packages.

As with the [ledger probes](../threading-ledger/README.md), corpus registration
is separate until the [design/corpus tooling gap](../../issues/design-litmus-registration.md)
is resolved. These files do not alter any decided example or expectation.
