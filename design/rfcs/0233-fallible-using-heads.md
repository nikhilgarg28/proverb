# RFC 0233: Fallible `using` heads

- **Status:** proposed
- **Issue:** issues/fallible-using-heads.md
- **Supersedes:** none

## Summary

Nikhil chose one meaning for `?` on 2026-12-31. In `using conn.receive()? as data { ... }` it propagates failure from `receive()` before entry. The example is already in accepted [RFC 0151](0151-runtimes-io-and-simulation.md), but the compiler rejects the head with P0220. A failure in the second head runs no `exit` for that block.

## Motivation

The concurrency thread also proposed accepting owned calls and parenthesized struct literals as heads, with storage through scope exit. That wider proposal needs separate acceptance. The `?` decision needs part of it. When success yields an owned scope, as with `receive()?`, something must own it through `exit`. The minimum is storage for the success payload. Calls and struct literals without `?` can be decided separately.

## Design

Apply the existing `?` operation to the written operand. On success, enter its payload as a scope. If `enter` itself yields a `Result` or `Option`, bind it and say where to propagate, as in `using s as t { let x = t?; ... }`. A diagnostic for `s?` in that case points at `?`, says the result comes from entering `s`, and shows that spelling. Other invalid operands keep the ordinary `?` diagnostic.

For an owned scope, the proposed meaning is `{ let s = HEAD; using s as PAT { body } }` with a fresh, unnamed local, mutable if the usual scope selection requires an exclusive hold. The initializer is evaluated once. Existing place and reference heads still enter the place they designate. The unpacked result of a head such as `(make()?, other)` is a component, and the outer parentheses still group the head parts.

| Area | Effect |
|---|---|
| Several heads | Evaluate each component, choose its permissions, and hold its place and `Holds` before the next. If a head fails, release the earlier holds and skip every entry. |
| Obligations and cleanup | Ordinary linear obligations apply on both head and body exits. Drop owned heads after the holds have been released. |
| Proofs | The compiler uses the usual initializer, branch and entry facts. Source proofs that need a name for the owner can bind it explicitly. |
| References | Head borrows follow [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192), including uses in `enter`, `exit` and `Drop`. An unnamed owner lives through cleanup, and references into it cannot outlive it. |
| Core and trust | **The recommended rewrite needs no new core rule or trust.** It uses ordinary locals, matches, scope holds and cleanup. |

## Rules

The [proposed chapter](../../spec/233-proposed-fallible-using-heads.md) lists the patches to existing rules.

| Rule | Examples |
|---|---|
| `ops.using.head.try` | `litmus/ops-using/fallible-head.accept.prvb`, `litmus/ops-using/fallible-entry.reject.prvb` |
| `ops.using.head.owned` | `litmus/ops-using/owned-head.accept.prvb`, `litmus/ops-using/owned-block-head.reject.prvb`, `litmus/ops-using/linear-owned-head.reject.prvb`, `litmus/ops-using/linear-owned-call.reject.prvb`, `litmus/ops-using/linear-fallible-head.reject.prvb` |
| `ops.using.order.holds` | `litmus/ops-using/suspend-head-before-lock.accept.prvb`, `litmus/ops-using/suspend-head-after-lock.reject.prvb` |
| `ops.using.head.permissions` | `litmus/ops-using/choose-permission-after-call.accept.prvb`, `litmus/ops-using/choose-permission-before-call.reject.prvb`, `litmus/ops-using/use-chosen-head-permission.reject.prvb` |

## Interactions

A later head can borrow a permission that an earlier head names in `Needs`
or `NeedsMut` while that permission is available. A permission listed in
`Holds` is already held. The same chosen bindings are used at entry and exit.

## Alternatives

Keep requiring `let s = receive()?;` at every call site, or allow only the success payload of `?` as an owned head. The latter needs the same storage and cleanup for that payload, with fewer legal head forms. Applying `?` to the result of `enter` was the other meaning Nikhil considered. An explicit binding in the body already expresses it.

## Prior art

Rust's postfix `?` propagates from its operand. Tuple evaluation also makes
an earlier borrow available for conflict checking while evaluating the
next component, as in `(&mut a, f(&mut a)?)`.

## Unresolved questions

There are [two open choices for Nikhil](../../issues/fallible-using-heads.md). The recommendation is yes to owned calls and parenthesized struct literals, and yes to early holds and permission selection. A lock that holds `Suspend` can prevent a later head from borrowing it.

The [compiler trial](https://github.com/nikhilgarg28/proverb/pull/1231) follows PR 1195 and tests that recommendation while the decision stays open. It ran on C, Cranelift and LLVM in dev and release without changing Core.
