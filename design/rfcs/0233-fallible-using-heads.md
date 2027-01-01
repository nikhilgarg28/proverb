# RFC 0233: Fallible `using` heads

- **Status:** draft
- **Issue:** issues/fallible-using-heads.md
- **Supersedes:** none

## Summary

Nikhil chose one meaning for `?` on 2026-12-31. In `using conn.receive()? as data { ... }` it propagates failure from `receive()` before entry. The example is already in accepted [RFC 0151](0151-runtimes-io-and-simulation.md), but the compiler rejects the head with P0220.

The concurrency thread also proposed accepting owned calls and parenthesized struct literals as heads, with storage through scope exit. That wider proposal needs separate acceptance. The `?` decision needs part of it. When success yields an owned scope, as with `receive()?`, something must own it through `exit`. The minimum is storage for the success payload. Calls and struct literals without `?` can be decided separately.

## Design

Apply the existing `?` operation to the written operand. On success, enter its payload as a scope. If `enter` itself yields a `Result` or `Option`, bind it and say where to propagate, as in `using s as t { let x = t?; ... }`. A diagnostic for `s?` in that case points at `?`, says the result comes from entering `s`, and shows that spelling. Other invalid operands keep the ordinary `?` diagnostic.

For an owned scope, the proposed meaning is `{ let s = HEAD; using s as PAT { body } }` with a fresh, unnamed local, mutable if the usual scope selection requires an exclusive hold. The initializer is evaluated once. Existing place and reference heads still enter the place they designate. The unpacked result of a head such as `(make()?, other)` is a component, and the outer parentheses still group the head parts.

| Area | Effect |
|---|---|
| Several heads | Evaluate components left to right, then enter only after every component is ready and held. A failure in the first component skips the rest. A failure in the second skips entry, the body and all of this block's exits. An earlier owned scope is cleaned up as an ordinary initialized local. The timing of protection for an earlier *existing place* is open below. |
| Obligations and cleanup | On either head failure, ordinary `ops.try.linear` checks apply to every scope left. A prior owned head cannot be abandoned just because a later head produces a residual. A named outer value can remain live if its scope is retained. After entry, the exit path cleans up the body, ends periods, exits scopes and releases holds as required today. The owned heads then drop in reverse initialization order. This holds on fallthrough, `return`, `break`, `continue` and a body `?` leaving the block. Abort follows `ops.abort`. `Kept` from RFC 0215 belongs to a successful entry and goes to that entry's exit. |
| Proofs | The compiler can use the initializer's checked facts, the branch fact about the captured operand and success payload, and the usual `entered` fact about the entry snapshot and `PAT`. It checks proofs through named values and any ordinary consequences of those facts, such as an `entered` contract giving a bound on `PAT`. The source gains no name for the owner or its snapshot. A proof that needs such a name can use the explicit binding. Exclusive writes obey the ordinary rules for snapshots. This preserves the decisions on [what entering gives](../design/decisions/scope-states-what-was-entered.md) and [what branching proves](../design/decisions/each-type-states-what-try-proves.md). |
| References | Under [RFC 0227](https://github.com/nikhilgarg28/proverb/pull/1192), scope storage is an owned local of the generated block. A borrow of a computed expression in a head keeps the extent that RFC 0227 gives it in the source. The generated local does not give the borrow the extension reserved for a written `let`. Implicit uses in `enter`, `exit` and `Drop` count under `refs.end` and `refs.use`, including `Ends`. A reference into the owned head cannot outlive it. A head failure only cleans up initialized values and ends the borrows whose extents it leaves. |
| Core and trust | **The owned-head rewrite needs no new core rule or trust.** This is a derivation from existing core locals and matches for `?`, scope holds and entry/exit, and normal cleanup. The source grammar already parses these expressions. The current front end rejects computed owned roots in type checking, and its scope elaboration interleaves place selection and holding. The derivation covers owned locals and ordinary stable place heads. Whether all mixed-head place selections can use it depends on the open choice below. No compiler or backend trial has run. |

## Rules

The [proposed chapter](../../spec/233-proposed-fallible-using-heads.md) lists the patches to existing rules.

| Rule | Examples |
|---|---|
| `ops.using.head.try` | `litmus/ops-using/fallible-head.accept.prvb`, `litmus/ops-using/fallible-entry.reject.prvb` |
| `ops.using.head.owned` | `litmus/ops-using/owned-head.accept.prvb`, `litmus/ops-using/owned-block-head.reject.prvb`, `litmus/ops-using/linear-owned-head.reject.prvb` |

## Alternatives and prior art

Keep requiring `let s = receive()?;` at every call site, or allow only the success payload of `?` as an owned head. The latter needs the same storage and cleanup for that payload, with fewer legal head forms. Applying `?` to the result of `enter` was the other meaning Nikhil considered. An explicit binding in the body already expresses it. Propagation has the same placement as Rust's postfix `?` on the operand.

## Unresolved questions

Ask Nikhil separately to accept owned calls and parenthesized struct literals. Also decide whether evaluating a later head may invalidate a place selected earlier, and what counts as protecting that place before entry. [The decision issue](../../issues/fallible-using-heads.md) gives a distinguishing program and the choices. This blocks the trial of multi-head evaluation order.

Once resolved, the trial on [PR 1195](https://github.com/nikhilgarg28/proverb/pull/1195) should compare with explicit bindings, inspect checked Core, and run both carrier outcomes, cleanup, linearity and diagnostic tests on C, Cranelift and LLVM in dev and release. Mutations that enter too early or bypass cleanup or a rejection should fail the tests.
