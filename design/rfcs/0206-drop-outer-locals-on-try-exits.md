# RFC 0206: Drop outer locals on try exits

- **Status:** accepted
- **Issue:** issues/try-outer-drop-join.md
- **Supersedes:** none

## Summary

A reaching `try` exit may drop a whole outer local that another exit
already consumed. This is the ordinary join rule for `if`, `match` and
loops. The drop must be valid at that exit. [Nikhil's decision](https://github.com/nikhilgarg28/proverb/pull/1030#issuecomment-8212730120)

## Motivation

The former rejecting litmus disagreed with the ordinary join semantics
specified for `try` by RFC 0002.

## Design

In `try { input?; consume(t); () }`, the residual exit retains `t` and
the success exit consumes it. The residual exit may drop `t` where the
ordinary join allows cleanup of its whole place. The drop follows
`values.drop.discard` and `values.drop.call`, including access to the
destructor's required permissions. A drop the exit cannot perform
rejects the join. A path's result tag never restores a consumed local.

## Rules

| Rule | Examples |
|---|---|
| `ops.try.join` | `litmus-packages/try-blocks/outer-state-mismatch.accept.json`, `litmus-packages/try-blocks/outer-linear.accept.json` |

## Interactions

The former rejecting example from RFC 0002 is now accepting. This
design PR lands before [the implementation](https://github.com/nikhilgarg28/proverb/pull/1030).
The example fails on main until the implementation follows.

## Alternatives

Requiring the same state on every reaching `try` exit would reject the
example even when the residual exit can perform the ordinary cleanup.

## Prior art

This applies Proverb's existing conditional cleanup at ordinary joins
to the local continuation of a `try` expression.

## Unresolved questions

None for this rule.
