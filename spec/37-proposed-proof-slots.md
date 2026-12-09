# 37. Proposed: a proof slot on every proved operation (RFC 0036)

**Every rule in this chapter is proposed by
[RFC 0036](../design/rfcs/0036-proof-slots.md). None is accepted and
none is implemented.** If the RFC is accepted, these rules move to
chapter 6 after `ops.no-test`
([18-proposed-fungible-contracts](18-proposed-fungible-contracts.md)), and
`ops.precedence` gains the row given in `ops.by.group`. `ops.split`'s
phrases for indexing and slicing are stated exactly by `ops.by.prop`.

## The form

r[ops.by]
An operation that has an obligation takes its proof after `by`:
`e by p`, where `e` is the operation and `p` is a proof expression
(`logic.prove`), a block whose value is a proof, or one of the procedure
names `compute` and `linear`. Without `by`, the obligation is a hole
(`logic.hole`), as today. `by _` means the same as no `by`. The proof
after `by` is one operand of the tightest kind: a name, a path, a call,
`_`, a procedure name, or an expression in parentheses or braces. So
`a + b by h > c` gives `h` to the `+` and then compares, and a proof
built with operators is written in parentheses. In the head of an `if`,
`while`, `for` or `match`, a proof block is written in parentheses, as a
struct literal is there. `prove!(P) by e` is not this form: `prove!` is
not an operation, and `logic.prove` gives that `by` its meaning.

```
fn sum(a: u32, b: u32, fits: @(a + b < pow2(32))) -> u32 {
    a + b by fits                       // the proof is `fits`; nothing is searched
}

fn half(n: u32, d: u32) -> u32 needs(@(d != 0)) {
    n / d                               // a hole, found from `needs`
}

fn mid(lo: u32, hi: u32) -> u32 needs(@(lo <= hi)) {
    lo + (hi - lo) / 2 by linear        // one named procedure, for the `+`
}
```

r[ops.by.ops]
`by` is the proof slot of the built-in operations on built-in types, the
operations that are primitives of the core. They are:

| Operation | Obligation |
|---|---|
| `a + b`, `a - b`, `a * b`, `-a`, `a << n` on integers | The result is a value of the type (`ops.no-test`) |
| `a / b`, `a % b` on integers | `b != 0`; on a signed type also that the result is a value of the type |
| `x as T`, where `T` does not hold every value of the source type | `x` is a value of `T` (`ops.as.value`) |
| The compound assignments `+=`, `-=`, `*=`, `/=`, `%=`, `<<=` on integers | Those of the operation they assign |
| `v[i]` and `v[a..b]` where `v` is an array `[T; N]` or a slice `[T]`, or a reference to one | The index or range is in bounds |

Every other operation with an obligation is a call of an interface or
library member whose `needs` states it: indexing any other type
(`ops.index`), slicing a `str`, and an operator on a type that is not
built in. Its operator form searches for the proof, and its proof is given
explicitly by writing the method call with `#`
(`fn.contract.explicit`), as `v.index(i) # (h)`, the `Index` member of RFC 0037. `by` after such an
operation is an error, P0323, whose help gives the method form. `by`
after an operation with no obligation is the same error: a comparison,
`&`, `|`, `^`, `>>`, `!`, logical arithmetic, a call, a field access, a
literal, a place.

r[ops.by.prop]
The obligation of a built-in operation on an integer type `T` of width
`W` is exactly the proposition in this table, where `a` and `b` stand for
the operands' meanings (`ops.by.operands`) and all arithmetic is on `Int`.
`by p` is accepted when the type of `p` is that proposition, up to
evaluation, as for an explicit `needs` entry (`fn.contract.explicit`).

| Operation | Unsigned `T` | Signed `T` |
|---|---|---|
| `a + b` | `a + b < pow2(W)` | `-pow2(W - 1) <= a + b && a + b < pow2(W - 1)` |
| `a - b` | `b <= a` | `-pow2(W - 1) <= a - b && a - b < pow2(W - 1)` |
| `a * b` | `a * b < pow2(W)` | `-pow2(W - 1) <= a * b && a * b < pow2(W - 1)` |
| `-a` | not defined | `a != -pow2(W - 1)` |
| `a << n` | `a * pow2(n) < pow2(W)` | `-pow2(W - 1) <= a * pow2(n) && a * pow2(n) < pow2(W - 1)` |
| `a / b` | `b != 0` | `b != 0 && !(a === -pow2(W - 1) && b === -1)` |
| `a % b` | `b != 0` | `b != 0 && !(a === -pow2(W - 1) && b === -1)` |
| `x as T`, narrowing | `x < pow2(W)` | `-pow2(W - 1) <= x && x < pow2(W - 1)` |

For a narrowing `as` from a signed type to an unsigned one the
proposition is `0 <= x && x < pow2(W)`. `W` of `usize` and `isize` is
the target's width, written `usize::BITS`. For an array or slice `v`:

| Operation | Obligation |
|---|---|
| `v[i]` | `i < v.len()` |
| `v[a..b]` | `a <= b && b <= v.len()` |

where `v.len()` of an array `[T; N]` is `N`.

r[ops.by.operands]
The proposition names each operand by its meaning in logic. A place,
a literal and a constant mean their model (`logic.capture`). An operand
that is itself a built-in operation means its exact result in logic:
`a + b` as an operand means the `Int` sum `a + b`, which is what the
inner operation gives (`ops.result-facts`). So the obligation of the
outer `+` in `a + b + c` is `a + b + c < pow2(32)`, on `u32`. Any other
operand, such as a call or a block, has no name in logic, and an explicit
proof for an operation on it is an error, P0324, that suggests binding it
to a local first; a named procedure is allowed there.

```
fn total(a: u32, b: u32, c: u32, h: @(a + b + c < pow2(32))) -> u32 {
    a + b + c by h                       // the inner `+` is a hole: `linear` finds a + b < pow2(32) from h
}
```

r[ops.by.group]
`by` binds more loosely than every operator except the assignments, and
applies to the outermost operation of the expression on its left. An
inner operation takes its own `by` inside parentheses. In `x = e by p`
and `let x = e by p;`, `p` is the proof of `e`'s outermost operation.
A compound assignment is the one exception: a `by` that ends it belongs
to it, so in `x += e by p`, `p` is the proof of the `+=`, and an
operation inside `e` takes its own `by` in parentheses. The common case
is `i += 1 by h`, where `1` has no obligation of its own.

| Operators | Grouping |
|---|---|
| `by` | Left, after `..` and before `=` in `ops.precedence` |

```
a + b + c by h               // h proves (a + b) + c fits; a + b is a hole
(a + b by h1) + c by h2      // h1 for the inner +, h2 for the outer
x += e by h                  // h for the +=; operations inside e are holes
x += (a * b by h1) by h2     // h1 for the *, h2 for the +=
lo <= (i + 1 by h) < n       // in a comparison chain, `by` goes in parentheses
```

r[ops.by.result]
An operation given its proof by `by` gives the same facts as one whose
obligation was found (`ops.result-facts`), and the proof enters no
scope. The proof is logical: it is not evaluated at run time and compiles
to nothing.

r[ops.by.search]
When an obligation without `by` is not found, the error, P0312, gives the
proposition and its help names the three ways to meet it: a proof with
`by`, a fact from `needs` or `assert`, or the form that takes an
assurance (`a.add<Asserted>(b)`).
