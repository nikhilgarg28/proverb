# Each type states what `?` proves of it (RFC 0098, accepted, being built)

2026-12-23

- `std::ops::Try` declares `took(s, b)` and `made(b, r)` in place of `view`.
  `branch` gives `took(self, b)`; `from_output` and `from_residual` give
  `made` of what they build (`ops.try.trait`, `ops.try.laws`).
- After `let x = e?;` on an `Option`, `before === Some(x)` is known with no
  lemma, and `try_view` is not added (`ops.try.fact`, `ops.try.standard`).
- An error code or a type with two kinds of success can implement `Try`.
  Code generic over every `Try` type loses the law that wrapping a value and
  then applying `?` gives it back. A returned failure proves the function's
  guarantee from what the type states.
