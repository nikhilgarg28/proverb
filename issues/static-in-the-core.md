# Accept RFC 0161, `Static<T>` in the core and the order of `x += e`?

- **Kind:** decision
- **Status:** open
- **Blocks:** none
- **Rules:** `core.check.static-addr`, `core.syntax.types`, `core.syntax.places`, `core.syntax.decls`, `core.dyn.static`, `ops.assign.order`, `elab.element`

## Question

[RFC 0161](../design/rfcs/0161-static-in-the-core-and-assignment-order.md) writes down two things that builds of
accepted RFCs need. Does the text say what was meant?

1. How the core forms and reads the `Static<T>` of RFC 0052. A handle is formed by naming a place in a static, and not
   from an address with a `StaticAt` fact.
2. That a handle and its value are two types in proofs, so `model!(h) === 42` and not `h === 42`. RFC 0052 says that
   they are one, and then a proof that memory holds a number is a proof that it holds a handle.
3. The answer to "Should `x += e` run `e` before it reads `x`?", which was "Yes, the right side runs first".

The recommendation is to accept.

## Log

### 2026-12-26
Opened with the RFC.
