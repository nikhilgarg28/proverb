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
   the blanket header. Alternatively allow any module in the trait's
   crate under the orphan rule alone, relaxing S21 for the replacement
   of a derived trait. This blocks module checking.
2. **Search.** Allow `impl<T: A> B for T {}` on an acyclic edge when
   the whole goal cannot grow. Keep rejecting
   `impl<T,U> Into<U> for T where U: From<T> {}`. Alternatively allow
   a change of receiver across ordered trait groups, checking every
   return path including ordinary impls. That changes RFC 0044 more
   broadly and requires a wider dependency graph. Keep RFC 0234's
   concrete Rust instances either way. This blocks the termination check.
3. **Abstract evidence.** Given `impl<T: A> B for T { type Out = u32; }`,
   allow `fn f<T: A>(x: <T as B>::Out) -> u32 { x }` by checked named
   evidence, also when the receiver is itself an abstract projection.
   Revise RFC 0089 G6 to require agreement under closing substitution.
   At `T: A + B`, prefer the bound without equating open dictionaries.
   Alternatively keep RFC 0089's restriction for projected receivers
   and require explicit bounds there. That loses uniform application.
   Both preserve Nikhil's decision that Core never selects an impl.
   This blocks projection checking and dictionary substitution.
4. **Trait values.** With `impl<T: ?Discard + ?Send> Tag for T {}`,
   let a packed `Any` itself satisfy `Tag` by the ordinary rule, preserving
   substitution when a generic argument is a package. Alternatively
   reserve the RFC 0012 exception for all-type traits such as lending,
   which would also require restricting generic instantiation. Keep
   RFC 0053's ban on repacking an opened witness with a new bound.
   This blocks trait value checking.

## Log

### 2027-01-01, project thread via Claude

Nikhil requested the header-only overlap rule without a keyword.
Acceptance of the draft and the choices above remains with Nikhil.
