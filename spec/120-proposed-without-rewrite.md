# 120. Proposed: the language without `rewrite` (RFC 0120)

**Every rule in this chapter is from
[RFC 0120](../design/rfcs/0120-remove-rewrite.md), which the owner accepted on
2026-12-24. None is implemented yet.** When they are, these rules join chapters 5
and 30, and the amendments at the end are made. The choices behind them are on
[retire-rewrite](../issues/retire-rewrite.md).

r[logic.eq.replace]
Where `a === b` is known, `b` is put for `a` by asking for it, at the proof or the
value that needs it:

- **In what is to be proved**, by a step of a strategy (`logic.strategy.steps`):
  `g.substitute()` along the facts that are equations, `g.swap(e)` along one equation,
  and `g.open(names!(f))` along the definition `f`, or along the lemma `f` when its
  result is an equation.
- **In a fact**, by a step that adds what comes out as another fact: `g.learn(names!(f))`
  along definitions and lemmas, and `g.have(f.with(e))` along one equation.
  `g.substitute()` leaves the facts as they are. `g.search(names!(..))` does both.
- **In the type of a value**, by `t by h` (`logic.transport`).
- **In a proof written out**, by a lemma such as `trans` or `subst` (`logic.eq.use`).

What a hole does with an equation by itself is in `logic.hole.goal` and
`logic.hole.fact`, and what a call does when it infers an argument is in
`logic.call.infer.agree`. No statement replaces equals from its place to the end of its
block. What several proofs need is proved once and kept as a fact.

Only `===` is replaced along. A fact `p <==> q` is used by its two halves, `p ==> q`
and `q ==> p`.

```proverb
logic fn double(n: Nat) -> Nat { n + n }
logic fn within(i: Nat) -> Prop { i < 4 }

logic fn is_even(n: Nat) -> @(double(n) % 2 === 0) {
    prove!(_) by |g: Goal| g.open(names!(double)).check()
}

logic fn moved(p: Nat -> Prop, a: Nat, b: Nat, e: @(a === b), h: @(p(b))) -> @(p(a)) {
    prove!(_) by |g: Goal| g.substitute().check()
}

logic fn carried(p: Nat -> Prop, a: Nat, b: Nat, e: @(a === b), h: @(p(a))) -> @(p(b)) {
    subst(e, p, h)                                 // or `g.search(names!())`: `a` is in the fact `h`
}

fn smaller(xs: [u32; 4], ys: [u32; 4], i: usize) -> u32 needs(@(within(i))) {
    let ok: @(i < 4) = prove!(_) by |g: Goal| g.learn(names!(within)).check();
    if xs[i] < ys[i] { xs[i] } else { ys[i] }      // `ok` proves all four bounds
}

fn renamed<n: Nat, m: Nat>(t: Turn<n>, h: @(n === m)) -> Turn<m> { t by h }
```

r[syntax.lex.rewrite]
`rewrite` is a reserved word, as `import` is: it is not a name, and no statement
starts with it. `rewrite t => u;`, with or without `by p`, is error P0017, at the
word. The error says that the statement is gone and names a step that does its work:
`g.open(names!(f))` where `u` or `p` has an `unfold!` of a call of `f`, and
`g.substitute()` otherwise. Its help adds that `g.learn` and `g.search` reach the facts.

```proverb
logic fn is_even(n: Nat) -> @(double(n) % 2 === 0) {
    rewrite double(n) => unfold!(double(n));       // error P0017
    _
}
```

## Amended rules

These start from the text that RFCs 0101 and 0104 leave. `logic.rewrite`,
`logic.rewrite.by`, `logic.rewrite.compare` and `logic.rewrite.limits` are removed, and
so is what RFC 0101 says of `logic.rewrite.by`.

`logic.eq`: "it is the only relation that permits substitution: `rewrite` takes
`===` or `<==>` and nothing else" becomes "it is the only relation that permits
substitution (`logic.eq.replace`)".

`logic.eq.use`: the last sentence, "Rewriting is asked for with `rewrite`
(logic.rewrite)", becomes "Replacing equals anywhere else is asked for
(`logic.eq.replace`)".

`logic.transport`: "`h` proves `a == b`" becomes "`h` proves `a === b`". At a type
whose `==` is not sameness, the compiler refuses such a proof already.

`syntax.lex.names`: `rewrite` leaves the list of keywords and joins `export`,
`import` and `interface`. "is told the word Proverb uses instead" becomes "is told
what Proverb uses instead".

`syntax.lex.contextual`: "and after a rewrite's right side" goes.

`syntax.stmt`: the line of `rewrite` goes, and so does the paragraph that says what
`proof` stands for, since no other line uses it.

`logic.prove.strategy`: "after `prove!`, after an operation (`ops.by`) and after a
rewrite (`logic.rewrite.by`). In the last two a closure is in parentheses" becomes
"after `prove!` and after an operation (`ops.by`). After an operation a closure is in
parentheses".

`logic.prove.due`: ", after each active `rewrite`" goes.

`logic.strategy.goal`: "An active `rewrite` changes the proposition and not the
facts" goes.

`logic.hole.goal`: "needs a `rewrite` or `g.substitute()`" becomes "needs
`g.substitute()`", and "`x === y` does not, and `rewrite` and the steps of
`logic.strategy.steps` do" becomes "`x === y` does not, and the steps of
`logic.strategy.steps` do".

`logic.fn.opaque`: "using that proof follows the existing explicit equality and
rewrite rules" becomes "using that proof follows `logic.eq.replace`".

`logic.unfold.scope`: "a signature, or a `rewrite f(args) => unfold!(f(args));`
whose proof is a hole; `logic.rewrite.limits` applies to `u` after expansion" becomes
"or a signature".

`logic.call.infer.proposition`: "no `rewrite` in force applies," goes, and so does the
`rewrite` of its example. The call `widen(p)` stays rejected there; what checks is
`widen(prove!(0 < x) by |g: Goal| g.learn(names!(pos)).check())`.

`gen.std.exact-equiv.helper`: "names the conversion, for `rewrite .. by` and for
arguments. `rewrite` itself still needs `===` or `<==>` (`logic.rewrite`)" becomes
"names the conversion, for a fact that a strategy replaces along and for arguments".

`core.check.impl`: "under the existing equality and explicit-rewrite rules" becomes
"under the existing equality rules". `core.ty.assoc`: "Equality obeys the existing
logical rewrite rules" becomes "Equality is that of `logic.eq`".

`logic.matches.use`: "the proof is `rewrite m => Some(x) by h;` followed by the
hole" becomes "the proof is `prove!(_) by |g: Goal| g.substitute().check()`".

The examples in chapters 70, 84 and 113 that write `rewrite` are written with a
strategy.
