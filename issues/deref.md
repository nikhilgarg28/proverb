# What does `&x` lend when `x` leads to a value?

- **Kind:** decision
- **Status:** open
- **Blocks:** `*x` and `b.x` on `Box`, `Ref`, `RefMut`, `Vec` and `Static`; `greet(&NAME)` for a text constant
- **Rules:** `ops.deref`, `ops.deref.trait`, `ops.deref.std`, `ops.deref.logic`, `ops.deref.dot`, `ops.deref.chain`, `ops.deref.argument`, `values.modes.call-site`, `life.rules`

## Question

Should Proverb accept [RFC 0148](../design/rfcs/0148-deref.md)? It declares the traits
`Deref` and `DerefMut`, which chapter 6 names and `std` does not have, and lets an argument
`&x` lend the value that `x` leads to.

## Log

### 2026-12-25, asked for

RFC 0138 had proposed that a `Static<T>` be passed with no mark where a `&T` is expected. The owner
asked what the equivalent is for other types (21:57 UTC). There is none, so that rule was
dropped. He then asked what `*` and a pointer are in Proverb, and what it takes to allow
`&X` (22:00 UTC). The answer was the trait, `*x` with the dot, and one rule at an argument
for every type that implements the trait. Asked "Shall I write it as its own small RFC, and use
`greet(&NAME)` in RFC 0138?", he said "Yep let's do it please" (22:04 UTC).
