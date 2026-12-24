# 120. Proposed: the language without `rewrite` (RFC 0120)

**Every rule in this chapter is proposed by
[RFC 0120](../design/rfcs/0120-remove-rewrite.md). None is accepted and none is
implemented.** Once they are, these rules join chapters 5 and 30, and the
amendments at the end are made. The choices behind them are on
[retire-rewrite](../issues/retire-rewrite.md).

r[logic.eq.replace]
A fact `a === b` lets `b` stand for `a` in three ways. Each is written where it is
used and says which proof it rests on:

- **In what is to be proved, and in a fact**, by a step of a strategy
  (`logic.strategy.steps`). `g.substitute()` replaces along the equations among the
  facts, `g.open(names!(f))` along the definition of `f`, and `g.learn(names!(f))`
  does the same to the facts. A step works on the goal it is given, and nothing of
  it is left once the goal is proved.
- **In the type of a value**, by `t by h` (`logic.transport`).
- **In a proof written out**, by a lemma such as `trans` or `subst` (`logic.eq.use`).

No statement replaces equals from its place on. Which propositions and types a place
compares, and how, depends on the facts there, on what a pattern or a `let` says a
name is, and on the `unfold!`s written there (`logic.unfold.open`). A conclusion that
several proofs need is stated once, as a fact.

Only `===` replaces. A fact `p <==> q` is used by its two halves, `p ==> q` and
`q ==> p`.

```proverb
logic fn double(n: Nat) -> Nat { n + n }
logic fn within(i: Nat) -> Prop { i < 4 }

logic fn is_even(n: Nat) -> @(double(n) % 2 === 0) {
    prove!(_) by |g: Goal| g.open(names!(double)).check()
}

logic fn moved(p: Nat -> Prop, a: Nat, b: Nat, e: @(a === b), h: @(p(b))) -> @(p(a)) {
    prove!(_) by |g: Goal| g.substitute().check()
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
word. The error says that the statement is gone, and names what does its work:
`g.open(names!(f))` where `u` is an `unfold!` of a call of `f`, and
`g.substitute()` otherwise.

```proverb
logic fn is_even(n: Nat) -> @(double(n) % 2 === 0) {
    rewrite double(n) => unfold!(double(n));      // error P0017
    _
}
```

## Amended rules

`logic.rewrite`, `logic.rewrite.by`, `logic.rewrite.compare` and
`logic.rewrite.limits` are removed.

`logic.eq`: "it is the only relation that permits substitution: `rewrite` takes
`===` or `<==>` and nothing else" becomes "it is the only relation that permits
substitution (`logic.eq.replace`)".

`logic.eq.use`: "Rewriting is asked for with `rewrite`" becomes "Replacing equals is
asked for by a strategy or by `t by h` (`logic.eq.replace`)".

`syntax.lex.names`: `rewrite` leaves the list of keywords and joins `export`,
`import` and `interface`.

`syntax.lex.contextual`: "and after a rewrite's right side" goes.

`syntax.stmt`: the line of `rewrite` goes.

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

`logic.unfold.scope`: "a signature, or a `rewrite f(args) => unfold!(f(args));`
whose proof is a hole; `logic.rewrite.limits` applies to `u` after expansion" becomes
"or a signature".

`logic.call.infer.proposition`: "no `rewrite` in force applies," goes, and so does the
`rewrite` of its example. The call `widen(p)` stays rejected there; what checks is
`widen(prove!(0 < x) by |g: Goal| g.learn(names!(pos)).check())`.

`gen.std.exact-equiv.helper`: "names the conversion, for `rewrite .. by` and for
arguments. `rewrite` itself still needs `===` or `<==>`" becomes "names the
conversion, for a strategy's facts and for arguments".

The revisions of chapter 39: the proof written out as `rewrite m => Some(x) by h;` and
a hole becomes `prove!(_) by |g: Goal| g.substitute().check()`, and "an explicit
`rewrite` remains the way to ask for more" becomes "a strategy is the way to ask
for more".

The examples in chapters 70, 84 and 113 that write `rewrite` are written with a
strategy.
