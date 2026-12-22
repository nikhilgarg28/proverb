# How should an accessor explicitly prove a fact about the value left in a returned place?

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner, 2026-12-21, choosing explicit release proofs
- **Blocks:** removing the two Core read-after-write lemmas from #358
- **Rules:** `fn.contract.scope`, `fn.contract.return`, `core.check.accessor.pass`, `logic.prop.forall`

## Question

What evidence can an accessor author supply at a return to reason about
the snapshot a caller will eventually leave in a loan?

In `at_mut`, the returned place is `s[i]`. Its result name `e` is in scope
in the guarantees. The author can write a postcondition about
`final!(e)`, but cannot pass `snap!(final!(e))` to a proof in the body.
The caller can write any valid value there, including one unrelated to
the original value. A proof of a statement about the initial cell alone
would be insufficient.

## Options

1. Allow explicit proof closures at an accessor return, with a binder
   for the future snapshot of each mutable result. Check the proof for
   arbitrary snapshots in the same context Core uses at `RetPlaces`.
   Scope the binders to the proof. Keep source results out of the
   runtime body. This keeps std proof choices explicit.
2. Change [D36](../design/decisions/std-lemmas-for-users-not-search.md)
   to allow automatic use of specific checked std laws. This couples
   elaboration to declarations in the library. Decide how to check
   callers when those declarations are unavailable or being built.
3. Keep both rules and the current Core lemmas for automatic discharge.

With the first option, code relying on automatic proofs of raw writes
also needs an explicit migration path. The standard library can supply
the evidence for callers of its checked accessors.

## Log

### 2026-12-21

An explicit proof on a returned place now survives elaboration. In an
isolated build without the read lemmas, the read-after-write search
rule or the slice module, explicit calls to `written` and `kept` checked a
generic assignment using `snapshots`. Leaving out either proof failed
at the corresponding assertion. Naming the result of the loan inside
the return evidence still reports an out-of-scope name.

### 2026-12-21 — resolution

The owner chose option 1 and mandatory preservation on element
`IndexMut`. See [RFC 0089](../design/rfcs/0089-accessor-release-proofs.md).
The two Core read lemmas and their search rule are removed. A caller
with a raw assignment can use `written` and `kept` explicitly, or borrow
through `at_mut` to receive the guarantees directly.
