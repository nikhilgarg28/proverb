# May a caller discard a proof returned by an erased Share helper?

- **Kind:** decision
- **Status:** closed
- **Closed by:** [Owner decision](../design/decisions/charter-discarded-proof.md)
- **Rules:** `perm.deed`, `fn.contract.return`, `fn.erase`, `ops.statement.result`, `types.class.copy.param`

## Question

Should the example that originally expected P0300 instead accept
a second call of `read_proof` after the first result is discarded?

## Evidence

The [accepting example](../litmus/perm-deed/deed-calls-logical-results.accept.prvb)
and [its variant](../litmus/perm-deed/deed-calls-logical-results-variant-2.accept.prvb)
differ in the body of `relay` only by adding this statement before the
existing binding.

```proverb
read_proof<R>(asset, value, &share, valid);
let proof = read_proof<R>(asset, value, &share, valid);
```

The helper returns the ordinary proof `@(R::valid(value))` that it was
passed. It reborrows the share and returns no permission. The discarded
result has no destructor, and no proof inferred from it is used later.
[Chapter 146](../spec/146-proposed-ignored-values.md) revises chapter 6.
It expressly permits an expression returning a proof as a statement. [Chapter 162](../spec/162-proposed-copy-for-generic-types.md)
separates the copyable proof from the permission. Both caller and callee
carry the mark required by [chapter 80](../spec/80-proposed-permissions-as-structs.md).

[P0300](../diagnostics/P0300.md) records a compiler limitation. It does
not decide whether a program is valid. The other
[forwarding example](../litmus/perm-deed/deed-helpers-borrow-forward-variant-2.reject.prvb)
with that code has an independent language error, a call from an erased
body to an unmarked function. That reason does not apply here.

## Options

- Make the additional call an accepting example. I recommend this
  reading. Keep the existing [negative linear result](../litmus/type-numeric/statement-linear.reject.prvb)
  to test the restriction on semicolons. Record any remaining compiler
  limitation separately.
- Require an explicit binding even for a discardable proof returned by
  an erased helper. Specify the exception to the ordinary statement rule
  and give it a language diagnostic.

This blocks reconciling the decided verdict for `perm.deed` and
`fn.contract.return`. It does not block the general statement judgment.

## Log

### 2026-12-29, checking relay examples for PR #933

Lean checks the call graph both ways. Reading the same held share twice
with a discarded proof in between gives exactly the result of one read.
This is a projection of the changed statements. The decided verdict has
not changed.

### 2026-12-29, owner decision in the grounding thread

The owner accepted the additional call. [RFC 0146](../design/rfcs/0146-a-statement-ignores-no-value.md)
expressly permits proof statements. The previous rejection is now an
[accepting case](../litmus/perm-deed/deed-calls-logical-results-variant-2.accept.prvb).
The compiler limitation is [tracked separately](charter-proof-translation.md).
