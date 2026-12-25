# How does a program follow a type to the value it leads to?

- **Kind:** decision
- **Status:** open
- **Blocks:** following a `Box`, `Ref`, `RefMut`, `Vec` or `Static` with one spelling; `greet(&NAME.*)` for a text constant
- **Rules:** `ops.deref`, `ops.deref.trait`, `ops.deref.std`, `ops.deref.explicit`, `ops.deref.logic`, `ops.deref.dot`, `ops.deref.index`, `ops.precedence`, `syntax.expr`, `syntax.lex.tokens`, `life.rules`

## Question

Should Proverb accept [RFC 0148](../design/rfcs/0148-deref.md)? It declares the traits
`Deref` and `DerefMut`, which chapter 6 names and `std` does not have, and writes the step `x.*`, as
Zig does.

## Log

### 2026-12-25, asked for

RFC 0138 had proposed that a `Static<T>` be passed with no mark where a `&T` is expected. The owner
asked what the equivalent is for other types (21:57 UTC). There is none, so that rule was
dropped. Asked what it takes to allow `&X` (22:00 UTC), the answer was the trait, `*x` with the dot, and
one rule at an argument for every type that implements the trait. The owner agreed to an RFC for that (22:04 UTC).

### 2026-12-25, explicit instead

A review of that version found no way to prove something false. It found that the rule at an
argument needs an order of arguments, and rules for types that are not known yet. The owner then asked: "our thesis is that typing a
few more chars is fine, being explicit is better. If so, shouldn't we adopt explicit deref, or maybe
even Zig style deref (x.*)?" (22:33 UTC), and decided: "Yes let's follow exactly what Zig does" (22:37 UTC).
The rule at an argument is gone, the step is a postfix, and a dot and an index follow one type.

### 2026-12-25, found on the way

`b.get_mut()[1] = 7` for a `Box` of an array, and the same through a `RefMut`, stops with P0907, rule
`core.check.clear`: "the compiler produced a program its own checker rejects". `b.*[1] = 7` has the same
meaning, so the build has to support assigning to a part of a place that an accessor yields.
