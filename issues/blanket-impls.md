# Blanket implementations by header

- **Kind:** decision
- **Status:** closed
- **Closed by:** [RFC 0244, accepted 2027-01-01](../design/decisions/rfc-0244-accepted.md)
- **Blocks:** Acceptance of RFC 0244
- **Rules:** `gen.impl.no-blanket`, `gen.impl.coherence`, `mod.coherence`, `core.check.impl.founded`, `core.check.evidence`, `core.check.trait`, `core.ty.assoc`, `gen.any.no-impl`

## Question

Does Nikhil accept [RFC 0244](../design/rfcs/0244-blanket-impls.md)
as a whole?

## Choices Nikhil settled on 2027-01-01

Keep a blanket in the declaring module for now (S21). The module spec
can show the header, at the cost of Rust’s freedom to use any module
of the crate. Keep refusing `impl<T,U> Into<U> for T where U: From<T>`
for now. A receiver swap can complete a loop with an ordinary impl
that shrinks the receiver and grows its arguments. RFC 0234’s concrete
Rust instances remain available.

## Consequences

A blanket applies uniformly to an abstract parameter or associated type.
Core checks named evidence for `T: B` from `T: A` and
`impl<T: A> B for T {}`. This revises RFC 0089 G6 while keeping
selection in elaboration. At `T: A + B` prefer the bound and require
agreement under closing substitution.

A packed `Any` can itself satisfy a blanket just as any other generic
argument can. This extends the RFC 0012 exception to preserve substitution.
RFC 0053 still prevents repacking an opened witness with a new bound.

## Log

### 2027-01-01, project thread via Claude

Nikhil requested the header-only overlap rule without a keyword.
Acceptance of the draft and the choices above remains with Nikhil.

### 2027-01-01, review of b40fb3a6a4 via Claude

Nikhil answered “Okay with 2 yes” on deferring receiver swaps and,
after hearing the rationale for S21, “Okay let's keep the restriction for now”.
The draft as a whole remains open.

### 2027-01-01, project chat via Claude

Nikhil accepted the whole RFC, “Yep I accept blanket impl rfc”.
Plain trait bounds on a blanket implementation may only be on the
implemented parameter. Even if `A` has no requirements, the bound
`X: A` in `impl<T: A, X: A> B<X> for T {}` is refused.
