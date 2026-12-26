# 164. Proposed: operators are declared functions (RFC 0164)

**This chapter is from
[RFC 0164](../design/rfcs/0164-declared-operators.md), a proposal that is not
accepted and not built.** It revises `ops.result-facts` (chapter 6) and
`core.check.prim` (chapter 13), as listed at its end.

r[ops.declared]
Every built-in operator on integers, `bool` and `char` is a function that
`foundation::prim` declares, one for each operator and combination of operand
types (for `as`, source and target): `+`, `-`, `*`, `/`,
`%`, `<<`, `>>`, `&`, `|`, `^`, `!`, unary `-`, the comparisons, and `as`. A
language item binds each to its operation of the core. `a + b` on `u32` is the
call `add_u32(a, b)`. It owes what the declaration `needs`, for which `by` gives
the proof (`ops.by`), and it gives what the declaration `gives`. Compound
assignments and literal patterns use the same declarations. A program may also
call one by name. What `as` owes from or to `usize` and `isize` depends on the
target's pointer width, so the module is made for each width.

```
#[attr(Lang { item: "intrinsic.add.proved.u32" })]
pub fn add_u32(a: u32, b: u32) -> (r: u32)
    needs(@(a + b < pow2(32)))
    gives(@(r === a + b));

#[attr(Lang { item: "intrinsic.div.proved.u32" })]
pub fn div_u32(a: u32, b: u32) -> (r: u32)
    needs(@(b != 0))
    gives(@(r === a / b), @(r <= a))
{
    let r = a / b;
    r # (_, div_le(a, b))
}

#[attr(Lang { item: "intrinsic.lt.u32" })]
pub fn lt_u32(a: u32, b: u32) -> (r: bool)
    gives(@(r <==> a < b));
```

The methods of `std::prim` whose operation has a value in `core.check.prim`, such
as `wrapping_add` and `overflowing_add`, are declared in the same way, and the
rules of this chapter hold for them too. Operations on floats are not covered.

r[ops.declared.value]
The first `gives` entry says what the result is: `r === e`, or `r <==> p` for a
result of type `bool`, over the operands. An overflowing operation returns a pair
`(r, o)`, and its entry states both, joined by `&&`. The core defines the result as this
value (`core.check.prim`). So the entry holds wherever the result is in scope,
also after a join. An operator does not put it in scope as a fact, and it takes
no place among the facts that a proof search considers. A call by name gives it
like any other entry: elaboration passes the entry's proof, applied to the
arguments and to the call's own proof.

r[ops.declared.proof]
Each entry is proved once, where the function is declared, from the value of the
result. None is trusted: the declaration has no trust reason, and its body no
assumption. If `_` proves them all, the declaration needs no body. If not, it
has a body that first runs the operator on the parameters, in their
order, then may bind proofs with `let`, and then returns the result with a proof
of each entry. In this body the operator is the core's operation itself. A body
that does anything else is an error, which elaboration reports.

r[ops.declared.scope]
Every entry after the first is a fact in scope after each use of the operator, as
after any call. The one exception is `/`, `%` and `>>` by a numeral, which put none
in scope: `linear` reads these facts and stronger ones off the quotient itself
(`logic.hole.linear.facts`). These entries exist, for unsigned types:

| Operator | Entry after the first |
|---|---|
| `r = a / b` | `r <= a` |
| `r = a % b` | `r < b` |
| `r = a >> n` | `r <= a` |
| `r = a & b` | `r <= a && r <= b`, one entry |

No other operator has one, and none on a signed type, `bool` or `char`.

## Revised rules

`ops.result-facts` (chapter 6) becomes: "Built-in operators give the facts that
their declarations state (`ops.declared.scope`). For unsigned operands: for
`r = x % y`, `r < y`; for `r = x / y`, `r <= x`; for `r = x >> n`, `r <= x`; and
for `r = x & y`, the one fact `r <= x && r <= y`. After `r = x >> n` by a numeral,
`linear` also knows `r * 2^n <= x < (r + 1) * 2^n` (`logic.hole.linear.facts`).
The result of `x << n` is
the product `x * 2^n` (`logic.runtime-arith`)." The rule stated the bounds of `/`
for signed operands too, where they are false for a negative `x`, those of `>>`
for every `n`, which nothing gave for a variable, and facts of `min` and `max`,
which std doesn't have for integers.

The float chapter ([chapter 60](60-proposed-floats.md)) revises the same sentence
of `core.check.prim`. A float primitive goes on having no `gives` and no body.

`core.check.prim` (chapter 13): the sentences "A primitive operation's
declaration has no `gives`: what it gives is this value." become:

r[core.check.prim.gives]
This rule is for the operations whose value `core.check.prim` states. A memory
operation keeps its own contract, without a body (`mach.model`). A declaration
may have `gives`. These are the entries of its source but for the first, which
elaboration proves as a separate theorem (`ops.declared.value`). It then has no
trust reason, and a body without assumptions, of exactly this form, which is checked as any
body is and so proves them:

```
r := op(x1, .., xn; h); let k1 : @P1 = t1; ..; return r; p1, .., pm
```

Here `op` is the same operation without `gives`, `x1, .., xn` are all the
parameters in their order, and `h` is the parameter for its proof, if it has one.
Only definitions of logical names stand between the operation and the return. The
declaration without its `gives` is the operation's own signature. A call of the
declaration runs the operation and not the body. Its result is defined as the
value stated in `core.check.prim`, and it gives its `gives` as any call does. A
declaration with no `gives` has no body.
