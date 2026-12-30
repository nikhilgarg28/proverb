# How does a program follow a type to the value it leads to?

- **Kind:** decision
- **Status:** open
- **Blocks:** following a `Box`, `Ref`, `RefMut`, `Vec` or `Static` with one spelling; `greet(&NAME.*)` for a text constant
- **Rules:** `gen.trait.contract.restate`, `ops.deref`, `ops.deref.trait`, `ops.deref.std`, `ops.deref.explicit`, `ops.deref.logic`, `ops.deref.dot`, `ops.deref.index`, `ops.precedence`, `syntax.expr`, `syntax.lex.tokens`, `life.rules`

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

`b.get_mut() = Point { x: b.get().y, y: b.get().x }` is rejected with P0307, since the place is taken before
the right side is evaluated. `ops.deref` evaluates the right side and the indices first.

### 2026-12-25, second review

A fresh review of the version that follows Zig found no way to prove something false or to use a place twice. It found gaps in
the rules: private members of a handle, the order of an index and a step, steps from a constant or from a computed value, and
bounds through a `RefMut`. All are fixed in the chapter. The fixes were checked by their author only.

### 2026-12-25, accepted

The owner accepted RFC 0138 and RFC 0148 together (23:31 UTC, [decision](../design/decisions/rfc-0148-accepted.md)).
`x.*` is built first, and the rest of the constants after it. The issue stays open until it is built.

### 2026-12-25, one rule added

A trial build of the trait showed that `argument-fact.accept` needs more than `gen.trait.contract.restate`
allows: `deref_mut` has to write out `shows`, which is a member of the implementation of `Deref`. The owner
agreed that an implementation may write out the logic fns of its supertraits too (23:33 UTC). No fresh
reviewer has read this addition.
