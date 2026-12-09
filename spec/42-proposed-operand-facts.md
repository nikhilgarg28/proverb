# 42. Proposed: naming the fact of a left operand (RFC 0042)

**Every rule in this chapter is from
[RFC 0042](../design/rfcs/0042-operand-facts.md), a draft. None is
accepted or implemented.** When accepted, `logic.facts.flow.named` moves
to chapter 5 after `logic.facts.flow`.

r[logic.facts.flow.named]
A condition may be named where it is the first operand of a chain of
`&&` or of `||`, or the left operand of `==>`: `(h: c) && d`. The
parentheses are required. `h` is a proof of `c` in every later operand
of a `&&` chain and in the right operand of `==>`, and a proof of `!c` in
every later operand of a `||` chain. It is not in scope across another
operator, after the expression, or in the branch of an `if` whose
condition contains it. The name is erased; the value and evaluation of
the expression are those without it. A name on a condition anywhere
else is an error.

```
fn f(v: &[u32], i: usize) -> bool {
    (h: i < v.len()) && pick(v, i)#(h) > 0       // accept: h is @(i < v.len())
}
fn g(x: u32) -> bool {
    (h: x == 0) || inverse(x)#(h) > 1             // accept: h is @(!(x == 0))
}
fn k(x: u32) -> bool {
    x > 0 && (h: x < 9)                           // reject: logic.facts.flow.named (a right operand)
}
```
