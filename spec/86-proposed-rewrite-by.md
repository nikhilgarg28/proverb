# 86. Proposed: a rewrite takes its proof after `by` (RFC 0086)

**Every rule in this chapter is from
[RFC 0086](../design/rfcs/0086-rewrite-by.md), proposed. None is
accepted or implemented.** On acceptance `logic.rewrite.by` joins chapter
5 after `logic.rewrite`, and the amended rules below replace their
current text.

r[logic.rewrite.by]
A rewrite's proof follows `by`, after its right side: `rewrite t => u by p;`.
`p` is a proof of the form `ops.by` allows: a postfix expression whose
value is a proof, `_`, `compute` or `linear`; `by _` means the same as no
`by`. `prove!(P)`, `prove(P)` and `unfold!(t)` are postfix proofs, as
calls are. A `by` after `u`, outside any bracket, is the rewrite's: never
the proof of `u`'s outermost operation, and never taken by a construct
that ends `u` with an open expression (a `prove!`'s proof slot, the body
of a quantifier or a closure, the end of a range). An operation in `t` or
`u` that takes its own proof is in parentheses with its `by`. After `p` comes `;`. `using` after the right
side of a rewrite is an error, P0024, whose fix-it writes `by`.

```
rewrite free0.push(idx).len() => n + 1 by Seq::push_len(free0, idx);
rewrite c => a + b by h;                    // h proves c === a + b
rewrite p => forall |i: Nat| q(i) by h;     // h proves p <==> forall ..
rewrite a + b => b + a by linear;           // one named procedure
rewrite t => u by (prove!(t === u) by h);   // the inner `by` is prove!'s
rewrite t => u using h;                     // error P0024: write `by h`
```

## Amended rules

`logic.rewrite`: its last two sentences, "The proof follows `using` and is
any proof expression; without `using` it is a hole.", become "The proof
follows `by` (`logic.rewrite.by`); without `by` it is a hole." Its
examples write `by` for `using`.

`syntax.stmt` (RFC 0028): the production
``| `rewrite` expr `=>` expr (`using` expr)? `;` `` becomes
``| `rewrite` expr `=>` expr (`by` proof)? `;` ``, where `proof` is the
proof of `ops.by`.

`syntax.lex.contextual` (RFC 0028, as amended by RFC 0036): "`by` after an
expression in the positions of `ops.by.where`" becomes "`by` after an
expression in the positions of `ops.by.where`, or after the right side of
a rewrite".
