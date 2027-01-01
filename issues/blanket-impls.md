# Blanket implementations by header

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0244, the Lean and compiler changes, and moving Lend and LendMut
- **Rules:** `gen.impl.no-blanket`, `gen.impl.coherence`, `mod.coherence`, `core.check.impl.founded`, `core.check.evidence`, `core.check.trait`, `core.ty.assoc`, `gen.any.no-impl`

## Question

Does Nikhil accept [RFC 0244](../design/rfcs/0244-blanket-impls.md)
with the following choices? The first option in each pair is recommended.

1. **Placement.** For `mod a { pub trait B {} } impl<T> a::B for T {}`,
   reject outside `a`, extending RFC 0051 S21 so a module spec can show
   the blanket header. This gives up Rust’s freedom to put the impl
   in any module of the crate. Alternatively allow any module in the trait's
   crate under the orphan rule alone, relaxing S21 for the replacement
   of a derived trait. This blocks module checking.
2. **Receiver swaps.** For now reject
   `impl<T,U> Into<U> for T where U: From<T> {}`. Alternatively allow
   swaps between ordered groups after checking every return path,
   including decreases in ordinary implementations. The RFC shows why
   counting swaps alone loops. This blocks the scope of the search rule.
   RFC 0234’s concrete Rust instances stay available either way.

## Consequences of the proposal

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
