# When a written hole has inconsistent facts

- **Kind:** decision
- **Status:** open
- **Blocks:** proof search changes for RFC 0202
- **Rules:** `logic.hole.fact`, `logic.hole.ruled-out`, `elab.hole`

## Question

What may a hole prove using facts in scope that contradict each other?
The owner directed that an inconsistency proves `False` and that the
programmer explicitly writes `unreachable(_)` to supply a different
result. [Issue #1028](https://github.com/nikhilgarg28/proverb/issues/1028) ·
[Owner direction](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8210366259)

## Options

Apply the rule in [draft RFC 0202](../design/rfcs/0202-inconsistent-facts-prove-false.md),
including implicit obligations and a direct `False` fact. Keep existing
case discharge when the hole supplies the case assumption. Alternatively,
continue allowing proof search to use a contradiction directly at other
goal types.

## Log

### 2026-12-30, milestone 4

The draft records the rule, its interaction with RFC 0201, and the pending
audit of decided examples. The compiler change waits for the owner's
acceptance. [Implementation order](https://github.com/nikhilgarg28/proverb/pull/1004#issuecomment-8211220047)
