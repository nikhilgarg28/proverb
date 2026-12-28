# How should Clone express the Copy snapshot guarantee?

- **Kind:** decision
- **Status:** open
- **Blocks:** checking the snapshot guarantee on every Clone implementation and call
- **Rules:** `gen.std`, `gen.trait.contract`, `types.class.copy`, `gen.whenever.guard`, `gen.whenever.use`

## Question

The [owner chose the guarantee](../design/decisions/clone-preserves-copy-snapshots.md).
Every clone must preserve the model. A clone of a Copy value must also
preserve the snapshot. How should the signature express that implication?

1. [RFC 0177](../design/rfcs/0177-clone-copy-snapshots.md) proposes
   `std::marker::is_copy<T>()`, an erased proposition about the existing
   class. Ordinary implications express the guarantee in signatures.
   This also works for an explicit proof result and the free `clone_from`
   helper. The checker must justify every positive and negative class fact.
2. Add syntax for proof results guarded by a class bound. This can hide
   the predicate from other propositions but requires new syntax and
   equivalent treatment of explicit results under RFC 0135.
3. Give Clone alone a compiler rule. Every dispatch path must recognize the
   designated trait and explain a guarantee absent from its source signature.

Recommend option 1. RFC 0173 guards exclude classes and require explicit
conditional bounds. Adding Copy to the guard grammar alone would still
leave the contract of the original call unchanged. No separate ExactClone
trait is requested.

## Log

### 2026-12-28, standard library borrow thread

The current checker accepts a Copy clone that resets a field hidden by
its model. A generic caller with both bounds cannot prove snapshot equality.
