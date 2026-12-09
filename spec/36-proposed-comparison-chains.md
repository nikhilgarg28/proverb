# 36. Proposed: comparison chains (RFC 0035)

**Every rule in this chapter is proposed by
[RFC 0035](../design/rfcs/0035-comparison-chains.md). None is accepted
and none is implemented.** If the RFC is accepted, `ops.compare.chain`
and `ops.compare.chain.eval` move to chapter 6 after
`ops.precedence.chain`, which is revised as given at the end of this
chapter.

r[ops.compare.chain]
Comparisons chain in one direction. A chain `e0 op1 e1 op2 e2 .. opn en`,
with two or more operators, means `e0 op1 e1 && e1 op2 e2 && .. &&
e(n-1) opn en`, when its operators are all from one of these sets:

| Chain | Operators |
|---|---|
| Ascending | `<`, `<=`, `==`, `===` |
| Descending | `>`, `>=`, `==`, `===` |

So `0 <= i < n`, `a == b == c` and `hi >= x > lo` are chains. A chain
that mixes `<` or `<=` with `>` or `>=` is an error, as is a chain
holding `!=` or `!==`: neither says what its reader expects, and the
error suggests `&&`. Each link is checked as the comparison it is alone,
so `a < b < c` with `b` a `bool` and `a`, `c` integers is a type error at
both links. A parenthesized comparison is an operand like any other:
`(a == b) == c` compares the `bool` result with `c`.

```
if 0 <= i < v.len() { v[i] }          // accept: the then branch knows i < v.len()
if a == b == c { prove!(a == c); }    // accept
if lo < x > hi { }                    // reject: `<` and `>` in one chain
if a != b != c { }                    // reject: `!=` does not chain
```

r[ops.compare.chain.eval]
A chain is evaluated left to right, each operand at most once, and stops
at the first link that is false, as `&&` does. A middle operand that is
a place is evaluated to its place once, and both of its links compare
that place, by reference as a lone comparison does. Any other middle
operand is evaluated once into a temporary, which is dropped when the
chain ends. What a chain makes known is what its `&&` reading makes
known (`logic.facts.flow`). In a contract or proposition, where nothing
is evaluated, a chain is the conjunction of its links.

```
if 0 < next(&mut c) <= 9 { .. }   // next is called once
```

## Revised rules

`ops.precedence.chain`, revised: "A comparison is not an operand of
another comparison without parentheses, except in a chain
(`ops.compare.chain`): `a < b < c` means `a < b && b < c`, and
`a < b > c` is an error. A range is not an operand of a range." The
precedence table's comparison row reads "Chain (`ops.compare.chain`)" in
place of "None".
