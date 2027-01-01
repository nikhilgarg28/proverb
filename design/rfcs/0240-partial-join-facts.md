# RFC 0240: Keep unchanged field terms at partial joins

- **Status:** draft
- **Issue:** issues/partial-join-facts.md
- **Supersedes:** none

## Summary

When control paths leave an owned product partly moved in the same shape,
keep a whole field's original logical term if every path supplies that
term and its chosen type matches its original type. Apply the same test to
loop exits. This revises the fresh variable requirement in chapter 13. The
path-end drops of RFC 0237 and the rules for listing fields stay in force.

## Motivation

Moving one field can make the checker forget the value of another.
Here G has a destructor and take consumes its argument.

```proverb
struct S { a: G, n: u32 }
fn f(c: bool) {
    let mut v = S { a: G { n: 1u32 }, n: 3u32 };
    if c { take(v.a); }
    let n = v.n;
    prove!(n === 3u32);
}
```

One branch takes a and the other drops it before the join. Neither
writes n. A fresh variable of type u32 loses the fact that n equals 3.
[RFC 0125](0125-joins-list-written-fields.md) preserves unwritten
fields of whole structs. This proposal extends that promise to
partly moved structs, including at loop exits.

The refill in [#1284](https://github.com/nikhilgarg28/proverb/issues/1284)
needs less. When a proof field p describes n, the separate
[checker repair](https://github.com/nikhilgarg28/proverb/pull/1298)
can give p a type about the fresh n. That suffices to pack the record
after restoring a once the elaborator allows the refill. It does not
establish that n still equals 3.

## Design

Use the state at the join statement as the common point of comparison. In
the example, if v holds term d there, the candidate for n is d.n. No
candidate for a enters the continuation because a is missing. The test
works recursively for w.d.n and for a product already open at the
statement. At a loop exit compare with the state before the loop. A
loop-head variable introduced for a written place is distinct from the
original term. A single break must pass the same test.

| Incoming contents for n | Result |
|---|---|
| Both supply the original d.n | Keep d.n and its existing facts if its type still matches. |
| One supplies a different term | Freshen n. A proof tied to d.n cannot justify a claim about the new n. |
| Both supply the same new term | Freshen n even if both paths prove it equals d.n. |
| No base term exists | Freshen n. A name local to a branch cannot escape. |
| The statement already finds v partly moved | Compare with the terms of its surviving fields there. In `if c { take(v.a); } if d { take(v.b); }`, the second join starts from the first join’s result. |
| One path returns | Compare only the paths reaching this join. |

Choose each field's type and term together in declaration order.
Use the resulting terms of earlier siblings when choosing the type.
Keep the original term only if every arrival supplies it and its type
at the statement is structurally identical to the chosen type.
Otherwise give the whole component a fresh variable of the chosen
type. Compare variable identities. Reordering jumps changes nothing.

For example, both paths can supply d.p while one supplies d.n and
the other supplies 3, equal to d.n by computation. The terms differ,
so n gets a fresh variable n′. If the resulting type of p is a proof
that n′ is below 10, d.p cannot be kept. Its type says that d.n is
below 10. Give p a fresh variable too.

### Existing type checks

These cases describe the checker repair in #1298. They apply even
when all terms are fresh and are independent of Nikhil's decision.

1. When the siblings named by the declaration are whole, compare each
   incoming type with the declaration at that jump's sibling terms.
   If all match structurally, use the declaration at the resulting terms.
2. Otherwise keep the actual type if it is structurally identical on
   every path and names only what is in scope at the statement.
3. Otherwise mark a logical field moved-out, with no term. Reject the
   merge for any other field. A permission is a struct and cannot vanish.

A fresh variable in the first case is justified by the value each jump
supplies at its own contents. A retained term satisfies the first or
second case. The second case preserves evidence about an earlier value
without treating it as evidence about a replacement. The last case also
covers logical data, such as a function from a proposition to Bool.
Incoming shapes, holds and obligations must still agree.

### Boundary programs

The two proposed acceptances prove that n still equals 3 after a
conditional move or after two breaks that leave n untouched. A branch
or break writing 4 to n defeats that proof. Reading a before restoring
it still fails. These five design fixtures await Nikhil's decision.

## Rules

| Rule | Examples |
|---|---|
| `core.check.join` | `litmus-packages/partial-join-facts/unchanged.accept.json`, `litmus-packages/partial-join-facts/break-unchanged.accept.json`, `litmus-packages/partial-join-facts/changed.reject.json`, `litmus-packages/partial-join-facts/break-write.reject.json`, `litmus-packages/partial-join-facts/missing.reject.json` |
| `core.check.loop` | `litmus-packages/partial-join-facts/break-unchanged.accept.json`, `litmus-packages/partial-join-facts/break-write.reject.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | Check dependent field types in declaration order. No signature changes. |
| Contracts, logic and proofs | Existing facts about retained terms remain usable. No branch-local hypotheses escape. |
| Ownership and permissions | No changes to drops, listing restrictions, borrows, loop heads or back edges. |
| Erasure and runtime behavior | No additional run-time state or checks. |
| Modules, compilation and caching | The checker compares existing terms without proof search. |
| C interoperability | No ABI change. |
| Diagnostics | Reject stale evidence or unavailable fields at checking time. |
| Trust model and Lean model | No new trusted assumption. Both checkers need the same test before this can ship. |

## Alternatives

Keeping every variable fresh is simpler but forgets the value of an
untouched field. Taking a term from the first jump can let a branch-local
name escape. Asking the prover to find equalities on every edge would
make ordinary ownership checking depend on proof search.

## Prior art

[Chapter 13](../../spec/13-core.md) already compares unlisted siblings
with their original contents when a field is listed. RFC 0237 establishes
the surviving shape before this proposal compares those contents.
[Common facts at joins](../decisions/join-facts-by-structural-equality.md)
explains why the proposal introduces no conditional equation.

## Unresolved questions

[Nikhil's decision](../../issues/partial-join-facts.md) is whether to
keep the original terms under the structural comparison above.
I recommend adoption if both checkers can validate the five examples
independently of jump order and reject stale evidence in hand-written
Core. Until then the existing rules govern.

After acceptance, specify retention in Lean's Arrives and Enters, prove
the executable check, then implement the Rust checker and elaboration. Add
the Core case above where d.p must be freshened. Test both jump orders, a
single break, repeated joins, shadowed names, a changed dependency and a
missing obligation. Compare both checkers on those Core programs before
lifting the source restriction.
