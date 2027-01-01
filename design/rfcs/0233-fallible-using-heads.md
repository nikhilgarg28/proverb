# RFC 0233: Fallible `using` heads

- **Status:** draft
- **Issue:** issues/fallible-using-heads.md
- **Supersedes:** none

## Summary

Nikhil chose one meaning for `?` on 2026-12-31. In `using conn.receive()? as data { ... }` it propagates failure from `receive()` before entry. The example is already in accepted [RFC 0151](0151-runtimes-io-and-simulation.md), but the compiler rejects the head with P0220. A failure in the second head runs no `exit` for that block.

The concurrency thread also proposed accepting owned calls and parenthesized struct literals as heads, with storage through scope exit. That wider proposal needs separate acceptance. The `?` decision needs part of it. When success yields an owned scope, as with `receive()?`, something must own it through `exit`. The minimum is storage for the success payload. Calls and struct literals without `?` can be decided separately.

## Design

Apply the existing `?` operation to the written operand. On success, enter its payload as a scope. If `enter` itself yields a `Result` or `Option`, bind it and say where to propagate, as in `using s as t { let x = t?; ... }`. A diagnostic for `s?` in that case points at `?`, says the result comes from entering `s`, and shows that spelling. Other invalid operands keep the ordinary `?` diagnostic.

For an owned scope, the proposed meaning is `{ let s = HEAD; using s as PAT { body } }` with a fresh, unnamed local, mutable if the usual scope selection requires an exclusive hold. The initializer is evaluated once. Existing place and reference heads still enter the place they designate. The unpacked result of a head such as `(make()?, other)` is a component, and the outer parentheses still group the head parts.

| Area | Effect |
|---|---|
| Several heads | Evaluate and hold each component from left to right, then enter them all. If a head fails, release the earlier holds and skip every entry. |
| Obligations and cleanup | Ordinary linear obligations apply on both head and body exits. Drop owned heads after the holds have been released. |
| Proofs | The compiler uses the usual initializer, branch and entry facts. Source proofs that need a name for the owner can bind it explicitly. |
| References | Head borrows follow [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192), including uses in `enter`, `exit` and `Drop`. An unnamed owner lives through cleanup, and references into it cannot outlive it. |
| Core and trust | **The recommended rewrite needs no new core rule or trust.** It uses ordinary locals, matches, scope holds and cleanup. |

## Rules

The [proposed chapter](../../spec/233-proposed-fallible-using-heads.md) lists the patches to existing rules.

| Rule | Examples |
|---|---|
| `ops.using.head.try` | `litmus/ops-using/fallible-head.accept.prvb`, `litmus/ops-using/fallible-entry.reject.prvb` |
| `ops.using.head.owned` | `litmus/ops-using/owned-head.accept.prvb`, `litmus/ops-using/owned-block-head.reject.prvb`, `litmus/ops-using/linear-owned-head.reject.prvb` |

## Alternatives and prior art

Keep requiring `let s = receive()?;` at every call site, or allow only the success payload of `?` as an owned head. The latter needs the same storage and cleanup for that payload, with fewer legal head forms. Applying `?` to the result of `enter` was the other meaning Nikhil considered. An explicit binding in the body already expresses it. Propagation has the same placement as Rust's postfix `?` on the operand.

## Unresolved questions

Ask Nikhil separately to accept owned calls and parenthesized struct literals, and to decide when each head is held. The [decision issue](../../issues/fallible-using-heads.md) recommends preserving early holds. A later head can then conflict with an earlier hold, as in a Rust tuple expression such as `(&mut a, f(&mut a)?)`.

The [compiler trial](https://github.com/nikhilgarg28/proverb/pull/1231) follows PR 1195 and tests that recommendation while the decision stays open. It ran on C, Cranelift and LLVM in dev and release without changing Core.
