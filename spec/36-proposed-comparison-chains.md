# 36. Proposed: comparison chains (RFC 0035)

**Every rule in this chapter is from
[RFC 0035](../design/rfcs/0035-comparison-chains.md), which the owner
accepted on 2026-12-09. None is implemented yet.** When it is built, `ops.compare.chain`
and `ops.compare.chain.eval` move to chapter 6 after
`ops.precedence.chain`, which is revised as given at the end of this
chapter.

r[ops.compare.chain]
Comparisons chain in one direction. A chain `e0 op1 e1 op2 e2 .. opn en`,
with two or more operators and no parentheses around any part of it,
means `e0 op1 e1 && e1 op2 e2 && .. && e(n-1) opn en`, when its operators
are all from one of these sets:

| Chain | Operators |
|---|---|
| Ascending | `<`, `<=`, `==`, `===` |
| Descending | `>`, `>=`, `==`, `===` |

So `0 <= i < n`, `a == b == c` and `hi >= x > lo` are chains. A chain
that mixes `<` or `<=` with `>` or `>=` is an error, as is a chain
holding `!=` or `!==`: neither says what its reader expects, and the
error suggests `&&`. Each link is checked as the comparison it is alone:
its operands must be comparable by its operator, and `===` is allowed
only where it is alone, in logical code (`logic.eq`). The links are
joined as `&&` joins them where the chain is written, so in logical code
a chain may join `==` and `===` links. A link whose operands do not
compare is one error, at the first such link. A parenthesized comparison
is an operand like any other: `(a == b) == c` compares the `bool` result
with `c`.

```
if 0 <= i < v.len() { v[i] } else { 0 }   // accept: the then branch knows i < v.len()
if a == b == c { prove!(a == c); }        // accept
if lo < x > hi { }                        // reject: `<` and `>` in one chain
if a != b != c { }                        // reject: `!=` does not chain
```

r[ops.compare.chain.eval]
A chain is evaluated left to right, each operand at most once, and stops
at the first link that is false, as `&&` does: an operand is evaluated,
and a link checked, knowing that the links before it hold. A middle
operand that is a place (`values.place`) is evaluated to its place once
and is borrowed shared from then until its second link is compared, as
each lone comparison borrows its operands (`values.modes.operators`); an
operand after it that needs the place exclusively, or moves it, is
rejected. Any other middle operand is evaluated once into a temporary,
which is dropped when the chain ends, in the reverse order of creation,
whether or not evaluation stopped early; a temporary that may not be
dropped (`types.class.discard`) is rejected, as it is for a lone
comparison. What a chain makes known is what its `&&` reading makes
known (`logic.facts.flow`): its links where it is true, the negation of
their conjunction where it is false. In logical code (contracts, logic
functions, `prove!`, quantifier bodies), where nothing is evaluated, a
chain is the conjunction of its links, and each link is well formed
knowing the links before it.

```
if 0 < next(&mut c) <= 9 { .. }   // next is called once
i < v.len() <= v[i]               // v[i] is checked knowing i < v.len()
lo < x < f(&mut x)                // reject: x is borrowed by its links
```

## Revised rules

`ops.precedence.chain`, revised: "A comparison is not an operand of
another comparison without parentheses, except in a chain
(`ops.compare.chain`): `a < b < c` means `a < b && b < c`, and
`a < b > c` is an error. A range is not an operand of a range." The
precedence table's comparison row reads "Chain (`ops.compare.chain`)" in
place of "None".
