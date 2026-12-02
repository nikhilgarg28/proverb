# Hidden-key confinement probes

These source probes distinguish hidden-key packaging from moving the pinned
Scope token. They accompany [scoped retirement](../../issues/threading-scope-exit-condition.md).
Each file is a separate package. They are not registered corpus expectations.

## Paper reading of the written rules

Hidden-key packaging is permitted. types.struct.dependent allows a later
field's type to name an earlier key field. Packed<S> itself does not mention
the fresh key, so ops.using.key's visible-type restriction does not reject
its return. The linear Share wrapper can be moved into that package without
moving the pinned Scope token. A callee can perform the packaging too.

For the ordinary lifetime scope, this does not permit access after exit:
exit consumes Alive, and an escaped Ref has no authority to dereference its
target. In contrast, core.check.enter.token forbids packing the pinned token
itself, regardless of whether its key is visible in the outer type.

This is a reading of the current rules, not a compiler-checked or newly
accepted litmus verdict. The question left for design is whether stronger
confinement is wanted. Bare key branding plus !Discard cannot establish that
all shares return; it needs extra escape restrictions or an independent
retirement/lifetime argument. The thread study uses closure completion or
counted exit as its current alternatives instead.

## Cases and controls

| File | Purpose | Paper outcome |
|---|---|---|
| [owned-roundtrip.open.prvb](owned-roundtrip.open.prvb) | Pack/unpack an owned wrapper with its key in a field | Permitted; no scope ends |
| [hidden-share-return.open.prvb](hidden-share-return.open.prvb) | Return Packed<S> containing Share<S>(key) | Permitted by the written rules; pinned token remains for exit |
| [hidden-reference-return.open.prvb](hidden-reference-return.open.prvb) | Same pattern with concrete Lifetime and Ref, no generic declaration | Permitted; reference is inert after Alive ends |
| [hidden-token-return.open.prvb](hidden-token-return.open.prvb) | Put the pinned token into the hidden-key package | Rejected by the existing pinned-token rule |
| [using-key-escapes.reject.prvb](../../litmus/ops-using/using-key-escapes.reject.prvb) | Existing decided visible-key escape rejection | Rejected; unchanged control |
| [token-hidden-in-struct.reject.prvb](../../litmus/ops-using/token-hidden-in-struct.reject.prvb) | Existing decided pinned-token packing rejection | Rejected; unchanged control |

The generic programs use Scope's existing Inside type, wrapped in a linear
Share; no share-minting primitive or fractional Alive is invented. Inside
may itself be an inert reference, so the program is not a demonstrated
use-after-free or a complete liveness-share implementation. The new .open
files keep that status until registration/intent is settled; the existing
.accept/.reject corpus is unchanged.

## Reproduction

From compiler/, build the CLI and process each source independently:

```sh
cargo build -p proverb-driver
for probe in ../design/threading-confinement/*.prvb \
    ../litmus/ops-using/using-key-escapes.reject.prvb \
    ../litmus/ops-using/token-hidden-in-struct.reject.prvb; do
    target/debug/proverb parse "$probe"
    target/debug/proverb typecheck "$probe"
    target/debug/proverb check "$probe"
done
```

## Observed source-pipeline coverage

Rerun on 2026-12-02 against compiler/model revision
9c54b96dbab7b0ed57ba05b4a04411ccd00df971, with rustc 1.100.1:

| Cases | Parse / typecheck exit codes | Full check | Ownership verdict exercised? |
|---|---|---|---|
| Three generic probes | 0 / 0 | P0300, generic structs/functions not elaborated | No |
| Nongeneric hidden-reference probe | 0 / 0 | P0300, logical fields and library types not elaborated | No |
| Existing visible-key rejection | 0 / 0 | P0300, unsupported library parameter type | No |
| Existing pinned-token rejection | 0 / 0 | P0300, generic struct and library types not elaborated | No |

The zero exits carry no evidence of scope-rule acceptance: the decided
rejections receive the same frontend result. Removing generics does not
remove the limitation. Source elaboration does not yet cover the relevant
using/lifetime/permission programs, so none reaches a checked core program.
See the unsupported logical/using cases in
[elaboration](../../compiler/crates/elab/src/lower.rs).

It would be too broad to say no compiler stage enforces token pinning:
the [core checker](../../compiler/crates/core/src/check.rs) checks pinned
permission calls and stores. These source tests cannot reach those checks.
This revision reads that implementation; it does not rerun its core tests.
No runtime behavior or Lean theorem was tested.

## Next work

Test the selected closure-completion or counted-exit contract, including
hidden packages, invariant storage, and leak wrappers. Do not treat the
absence of source coverage as an unresolved paper argument for bare brands.
A future stronger nonescape rule would be a separate language decision.
As with the [ledger probes](../threading-ledger/README.md), corpus registration
also needs the [design/corpus tooling gap](../../issues/design-litmus-registration.md)
resolved. These probes change no decided expectation.
