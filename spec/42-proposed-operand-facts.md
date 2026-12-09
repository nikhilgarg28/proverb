# 42. Proposed: facts of left operands, and their names (RFC 0042)

**Every rule in this chapter is from
[RFC 0042](../design/rfcs/0042-operand-facts.md), proposed. None is
accepted or implemented.** When accepted, the revised
`logic.facts.flow` replaces the rule in chapter 5, and
`logic.facts.flow.named` follows it there.

`logic.facts.flow`, revised, to read: A condition gives its fact to the branch it guards. In a chain of one
operator, `&&`, `||` or `==>`, read without regard to associativity,
every operand is checked knowing the operands before it: that they are
true for `&&` and `==>`, false for `||`. A parenthesized operand is a
chain of its own. The links of an `if` or `while` condition are a chain
of `&&`.

r[logic.facts.flow.named]
An operand of a chain other than its last, or a test link of an `if` or
`while` condition other than its last, may be named: `(h: c) && d`. The
parentheses are required and `h` is one identifier. `h` is a proof of
`c` in every later operand of a chain of `&&` or `==>`, and of `!c` in
every later operand of a chain of `||`, everything inside them
included. It is in scope nowhere else: not after the chain, and not in
the branch or body of the `if` or `while` whose condition contains it.
The name changes neither the value, the evaluation nor the proposition
of the expression. Under `||`, `c` must be decided: a run-time `bool`,
a comparison, or a proposition the logic decides. A name on a condition
anywhere else is an error.

```
fn f(v: &[u32], i: usize) -> bool {
    (h: i < v.len()) && pick(v, i)#(h) > 0       // accept: h is @(i < v.len())
}
fn g(x: u32) -> bool {
    (h: x == 0) || inverse(x)#(h) > 1             // accept: h is @(!(x == 0))
}
fn k(x: u32) -> bool {
    x > 0 && (h: x < 9)                           // reject: logic.facts.flow.named (the last operand)
}
```
