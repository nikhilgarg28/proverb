# Which programs should test tuple keys and missing permissions after RFC 0145?

- **Kind:** decision
- **Status:** open
- **Blocks:** reconciling two decided package examples with one lifetime per block
- **Rules:** `ops.using.key`, `ops.using.period.key`, `ops.using.deed`, `core.check.enter.tuple`

## Question

Should the two older programs use ordinary scopes with independent keys so
they still test tuple binding and the loss of just one permission?

[The accepted decision](../design/decisions/rfc-0145-accepted.md) gives
one lifetime to all the places lent by one head. The [amendment](../spec/145-proposed-block-lifetimes.md)
still gives a separate key to each ordinary `Scope` or `ScopeMut` component.
This leaves the language choice settled. Changing decided programs needs
the owner's instruction.

- [tuple-keys-named](../litmus-packages/ops-using/tuple-keys-named.accept.json)
  expects `using<(j, k)> (xs.lend(), ys.lend())` to bind two lifetime
  names. [a-name-for-each](../litmus-packages/using-period/a-name-for-each.reject.json)
  requires rejection of this shape. Both heads have one `Period` type.
  The different element types do not affect the count.
- [component-token-ended](../litmus-packages/ops-using/component-token-ended.reject.json)
  uses the same two names to test a missing permission at the end of a
  block. The binder already fails. Changing only the binder would
  also leave a call to `end` to review under `ops.using.period.only`.

## Options

1. Use two ordinary scopes with separate keys in both packages. Keep the
   accepted case naming and using both. In the rejection consume just
   the second permission by a permitted call that does not return it.
   This preserves the [RFC 0109](../design/decisions/rfc-0109-accepted.md)
   question of which permission is available at exit. I recommend this
   option because the newer examples already cover sharing one lifetime.
2. Migrate the acceptance to one key, both arguments indexed by that
   key and one shared `Alive` requirement. Use an ordinary pair of scopes
   for the rejecting case as above. This would shift the older acceptance
   away from tuple binding.

## Log

### 2026-12-28, checking alias and key scopes on PR #933

[PR #827](https://github.com/nikhilgarg28/proverb/pull/827) at
`e4d2e9f57` already changes the separate
[deed-of-one-component](../litmus/ops-using/deed-of-one-component.accept.prvb)
example to a single key. Both packages above still use two names at
that revision. No decided examples were changed here.
