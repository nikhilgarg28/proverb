# Drops of arrays, tuples in generic code, closures and trait values

- **Kind:** task
- **Status:** open
- **Blocks:** 12 of the examples of RFC 0049
- **Rules:** `values.drop.discard`, `values.drop.derive`, `values.drop.call`, `mem.containers.drop`

## Question

The compiler drops structs, enums, tuples held by a local, `Vec` and `Box` as
[RFC 0049](../design/rfcs/0049-drop-contracts.md) says. What is left?

- **An array whose elements have a `drop` of their own or a derived one** is
  P0300, "dropping a value of this type". It was so before the RFC. It takes a
  loop over the elements in erasure and a rule in Core for the permissions that
  each round borrows.
- **A tuple in generic code.** `let p: (Entry, u32)` is dropped part by part,
  but no implementation of `Drop` for a tuple stands behind the bound
  `T: Drop`. So `Vec<(Vec<u8, Malloc>, u32), Malloc>` is linear, and
  `std::mem::drop` refuses the pair. An implementation for each arity in
  foundation would meet the evidence that Core supplies for a `Discard` tuple,
  whose three types are `()`, so Core has to say which of the two holds.
- **A closure** that holds such a value waits for `needs` on closures.
- **A trait value** waits for trait values themselves.
- **Types that contain each other** wait for RFC 0127: the witness of one
  `drop` names the other's.

A struct with the same fields and `#[derive(Drop)]` works in place of a tuple.

## Two messages to improve

- A type in "no local of type `Share<key, stake, R>`" lists its logical
  arguments first, also where its declaration has a type parameter first. The
  typed tree keeps the two lists apart and not their order.
- A parameter that only the `gives` or a `drop` of its function uses is
  reported as never used (W0002).

## Log

### 2026-12-26, build of RFC 0049

Found by running the examples of the RFC: 100 of 112 give the verdict and the
text they state.
