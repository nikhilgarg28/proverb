# 42. Proposed: facts of left operands, and their names (RFC 0042)

**Every rule in this chapter is from
[RFC 0042](../design/rfcs/0042-operand-facts.md), which the owner accepted on
2026-12-09. None is implemented yet.** When it is built, the revised
`logic.facts.flow` replaces the rule in chapter 5, and
`logic.facts.flow.named` follows it there.

`logic.facts.flow`, revised: its last sentence (as RFC 0028 revised
the rule, "The right operand of `&&` is checked knowing the left is true;
the right operand of `||`, knowing it is false.") is replaced by: "In a
chain of one operator, `&&`, `||` or `==>`, read without regard to
associativity, every operand is checked knowing the operands before it:
that they are true for `&&` and `==>`, false for `||`. A parenthesized
operand is a chain of its own. The links of an `if` or `while` condition
and of a match guard are a chain of `&&`."

r[logic.facts.flow.named]
An operand of a chain other than its last may be named: `(h: c) && d`.
The parentheses are required and `h` is one identifier. `h` is a proof
of `c` in every later operand of a chain of `&&` or `==>`, and of `!c`
in every later operand of a chain of `||`, everything inside them
included. It is in scope nowhere else: not after the chain, and not in
the branch, loop body or arm of a condition or guard it is a link of.
There, `if g: c` names the whole condition, and a part of it is named
with `prove!`: every link is a fact in the then branch. One condition
binds a name once. The name changes neither the value nor the
evaluation. Where `d` depends on the proof, the proposition is
`c && (c ==> d)`, or `c || (!c ==> d)` for `||`; otherwise it is
`c && d` or `c || d`. A name on a condition anywhere else is an error.

```
fn f(v: &[u32], i: usize) -> u32 {
    if g: (h: i < v.len()) && pick(&v, i)#(h) > 0 {   // accept: h is @(i < v.len()), in the later link
        let a = prove!(i < v.len());              // a part of g, named in the branch
        pick(&v, i)#(a) + both(&v, i)#(g)           // h is not in scope here
    } else {
        0
    }
}
fn g(x: u32) -> bool {
    (h: x == 0) || inverse(x)#(h) > 1             // accept: h is @(!(x == 0))
}
fn k(x: u32) -> bool {
    x > 0 && (h: x < 9)                           // reject: logic.facts.flow.named (the last operand)
}
```
