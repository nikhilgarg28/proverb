# How does an implementation spell a method's conditions?

- **Kind:** decision
- **Status:** closed
- **Closed by:** Owner decision in RFC 0183 on 2026-12-28
- **Blocks:** Matching implementations of conditional methods, including the singleton tuple borrowing laws
- **Rules:** `gen.trait.contract`, `core.check.impl`, `gen.trait.laws`

## Question

For a required method with `where Self: Eq, Q: Eq`, an implementation
of `Borrow<T> for (T,)` has that method precisely under those same
conditions, with the receiver and query substituted. Should the author
repeat them? The exact contract rule in RFC 0007 does not say whether
those conditions can be inherited when absent from the written method.

1. Inherit the declared conditions. Permit an exact restatement and
   reject additional requirements. Check the body under the resulting
   conditions. This keeps the conditions in one place.
2. Require the author to repeat the conditions even when concrete or
   already implied by the implementation. This makes the local syntax
   self-contained but duplicates the public declaration.

Both choices leave the implementation itself available without the
method conditions. Neither can give an unguarded caller extra evidence.

## Log

### 2026-12-28, PR #920

The owner requested replacing the separate obligations in RFCs 0173 and
0178 with required methods using method-level `where`. Preserve ordinary
compiler-checked supertraits. The earlier explicit-bounds decision applied
to the headers of separate implementations that this change retires.

### 2026-12-28, PR #920, decision

The owner chose option 2, “Require every impl to repeat the conditions”.
