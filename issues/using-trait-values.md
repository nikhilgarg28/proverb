# Opening a borrowed trait value in a using block

- **Kind:** decision
- **Status:** open
- **Blocks:** optional shorthand for a borrowed trait value
- **Rules:** `ops.using`, `ops.using.head`, `gen.any.no-impl`, `gen.any.destructure`, `gen.any.destructure.fresh`, `gen.any.scope`, `core.any.open`, `core.any.close`, `core.any.exit`

## Question

Should a single borrowed trait value admit this spelling?

```
using &v as Any::<T>(h) { read(&h) }
using &mut v as Any::<T>(h) { update(&mut h) }
```

## Recommendation for review

Implement borrowed patterns first. If we add the spelling, give it exactly
the meaning of a one-arm match, including the result of the arm.

```
match &v { Any::<T>(h) => read(&h) }
match &mut v { Any::<T>(h) => update(&mut h) }
```

Select the form by the resolved head type and the irrefutable pattern,
including an alias. A user scope returning an Any from enter must keep its
ordinary meaning. Require explicit borrowing, one place and no key pattern
for the shorthand. Keep owned moves, tuples of mixed scopes, nested
patterns and guarded alternatives with the existing constructs. An inner
match on a scope's value remains available. No change to Some.

Each opening binds fresh names, even on a second shared borrow of the
same place. The payload is an alias with the access of the borrow. A
mutable opening can replace the payload at the same hidden type. It cannot
change the witness. Close after local drops and before releasing the
outer hold, including on return, break, continue and propagation by ?.
Read access preserves the old snapshot. Exclusive access produces a fresh
one. A returned accessor borrow independent of the fresh names defers
closing until its caller releases it. Reject escaping hidden names in
results, captures, facts, inferred types and permissions.

## Alternatives and existing decisions

1. Keep only patterns as in [RFC 0012](../design/rfcs/0012-trait-values.md)
   and [RFC 0057](../design/rfcs/0057-trait-value-syntax.md). This already
   handles all three access modes. Share cleanup code with using where it
   preserves the ordering above. This is the baseline for the build.
2. Add the shorthand above in a separate RFC amending the head rules of
   [RFC 0087](../design/decisions/rfc-0087-accepted.md). It gives the
   programmer an explicit scope without another runtime protocol. It
   gives using a second meaning, so compare real examples before adoption.
3. Generalize Scope to bind fresh types. This would revisit
   `gen.any.no-impl` and require a new contract for Inside and deferred
   exit. A logical key indexes a type already specified by the scope.
   It does not introduce a fresh unknown type with trait evidence.
   [RFC 0145](../design/decisions/rfc-0145-accepted.md) shares a period
   between components. Sharing a witness this way would violate freshness.

## Log

### 2026-12-26, recovery review

The owner raised using for Any. The original design considered three
named modes and chose patterns. On 03ba24e69 both the match and using
spellings parsed and resolved. With a generic read taking a borrowed
Holder, only the match inferred its type argument. The using form gave
P0334. Neither produced a typed tree. No new syntax is approved here.
