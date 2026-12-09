# 43. Proposed: the power operator (RFC 0043)

**Every rule in this chapter is from
[RFC 0043](../design/rfcs/0043-power-operator.md), which is proposed. None
is implemented yet.** When it is accepted and built, `logic.ops.pow` moves
to chapter 5 after `logic.ops.total`, and `ops.precedence`,
`syntax.lex.marks` and the shift paragraph of `core.check.prim` are
revised as given at the end of this chapter.

r[logic.ops.pow]
`a ** b` is `a` raised to the power `b`. It is an operator of the logic:
both operands are `Nat`, and so is the result. `a ** 0` is `1` for every
`a`, `0 ** 0` included, and `a ** (n + 1)` is `a ** n * a`. Like the other
logical operators it is total, and no runtime width bounds it. It is not
defined on `Int`, on signed runtime integers or on floats: a left operand
that is not a `Nat` is P0206, and a right operand is checked against
`Nat` (P0200). It is not an operator of runtime code (P0213); runtime
code has no power operator. A negated literal operand is an `Int`, not
fixed to `Nat` by the operator, and the difference of two naturals is an
`Int`, so `-2 ** 2`, `2 ** -1` and `2 ** (n - 1)` are refused.

```
logic fn pow2(n: Nat) -> Nat { 2 ** n }
prove!(2 ** 10 === 1024);        // accept
prove!(2 ** 3 ** 2 === 512);     // accept: 2 ** (3 ** 2)
logic fn square(a: Int) -> Int { a ** 2 }   // reject: `**` is not defined for `Int`
fn square(a: u32) -> u32 { a ** 2 }          // reject: an operator of the logic
```

## Revised rules

`ops.precedence` gains one row, between `as` and `*` `/` `%`, and one
example:

| Operators | Grouping |
|---|---|
| Method calls, field access, calls, indexing, `?` | Left |
| Prefix `-`, `!`, `*`, `&`, `&mut` | Right |
| `as` | Left |
| `**` | Right |
| `*` `/` `%` | Left |
| (the rest of the table as it stands) | |

```
2 * 3 ** 2 === 18        // 2 * (3 ** 2)
2 ** 3 ** 2 === 512      // 2 ** (3 ** 2)
-2 ** 2                  // (-2) ** 2
```

`syntax.lex.marks` reads:

> `<`, `>`, `&` and `|` are always tokens of one character. Two that
> touch, with no space between, are read as one operator (`<<`, `>=`,
> `&&`, `||`, `<==>`) where an operator can stand, so that
> `Option<Option<u32>>` closes two lists. Two `*` that touch are read as
> one operator `**` in the same way, directly after a complete operand
> inside an expression. Marks separated by white space are separate
> marks. Where an operand is expected, including at the start of a
> statement, each `*` is a prefix operator of its own: `**r`
> dereferences twice.

So `a * *b` multiplies `a` by what `b` points to, and `a**b` is a power.

The shift paragraph of `core.check.prim` reads "A shift's amount `n` is
unsigned, and `2^n` is the kernel's `Nat.pow 2 n`: an unsigned `a << n`
owes `Nat.mul a (Nat.pow 2 n) < 2^W` and a signed one owes that
`Int.mul a (Int.ofNat (Nat.pow 2 n))` fits." `Nat.pow` is a kernel
primitive beside `Nat.add` and `Nat.mul`: it computes on numerals, and
otherwise unfolds by `Nat.pow m 0 = 1` and
`Nat.pow m (n + 1) = Nat.mul (Nat.pow m n) m`, as
Lean's kernel does.
