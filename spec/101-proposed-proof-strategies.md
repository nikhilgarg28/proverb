# 101. Proposed: proof strategies (RFC 0101)

**Every rule in this chapter is from
[RFC 0101](../design/rfcs/0101-proof-strategies.md), which the owner accepted on
2026-12-23. None is implemented yet.** When they are, these rules join chapter 5
after `logic.prove`, and the amendments at the end are made. They follow the options that the owner
chose on [proof-strategies](../issues/proof-strategies.md).

## Asking for a strategy

r[logic.prove.strategy]
What follows `by` is a proof or a **strategy**: a function value from `Goal` to
`Option<Proof>`. Its type alone tells which, since a proof is never a value of
this type. An expression whose type depends on its place, such as
`unreachable(_)` or `prove!(_) by ..`, is a proof. `by s`, for a strategy `s`, runs `s` on the goal due there when the
declaration is checked. When `s` returns `Some(p)`, the compiler builds the
proof that `p` describes, the kernel checks it as it checks any proof, and it is
the proof. When `s` returns `None`, or `p` describes no proof of the goal, the
program is rejected, at `s`. No strategy is trusted.

`s` is an ordinary logical value: a logic fn of that type, or a closure whose
parameter is written `g: Goal`. This holds wherever a proof follows `by`: after
`prove!`, after an operation (`ops.by`) and after a rewrite
(`logic.rewrite.by`). In the last two a closure is in parentheses, since a
postfix expression stands there.

`check`, `compute`, `linear` and `search` are strategies of `std::proof` that the
compiler runs (`logic.strategy.steps`), and the prelude has their names.
`by search` is `by |g: Goal| g.search(names!())`: it uses no definition or lemma. Like any prelude
name, they give way to a declaration of the module, a parameter or a local with
the same name.

A proof that is not written is asked of `check`, the one of std, whatever the
module declares: `_` means `prove!(_) by check`, `prove!(P)` means
`prove!(P) by check`, and an operation or a call without `by` asks `check` for
what it needs. So `logic.hole` says what `check` does, and `_` runs no other
strategy.

```proverb
logic fn max_is_above(a: Nat, b: Nat) -> @(a <= max(a, b)) {
    prove!(a <= max(a, b)) by |g: Goal| g.open(names!(max)).split(|yes| yes.linear(), |no| no.linear())
}

logic fn arithmetic(g: Goal) -> Option<Proof> { g.linear() }
logic fn weaker(a: Nat, b: Nat, h: @(a < b)) -> @(a <= b) { prove!(a <= b) by arithmetic }

let i = a + b by linear;
let j = a + b by arithmetic;
let k = a + b by (|g: Goal| fits(g, names!(bound)));
```

r[logic.prove.due]
`prove!(_) by e` means `prove!(P) by e`, where `@(P)` is the expected type at
the expression, as for `assume!(_)` (`trust.assume.local`). `P` is what a hole
at that place would have to prove, after each active `rewrite`. `e` is a proof or a
strategy. Where the expected type is not that of a proof, or there is none, as in a
statement or a `let` with no type, the error is that no proof is due here.
`prove!(_)` without `by`, and `prove!(_) by _`, ask for nothing more than `_` and
are errors that say to write `_`.

## What a strategy sees

r[logic.strategy.goal]
A `Goal` describes a proposition to prove and the facts for it. The goal a
strategy is given has the facts that a hole at the same place has
(`logic.hole.fact`), each as it is written and not its parts. An active `rewrite`
changes the proposition and not the facts.

`g.want()` is the proposition and `g.facts()` the list of facts, the newest first;
`f.says()` is what a fact `f` states. `Goal`, `Fact`, `Equation`, `Proof`, `Name`
and `Symbol` are logical types of `std::proof` with private fields, so only
`names!` and the steps of `logic.strategy.steps` make a value of one. A `Proof` or a `Fact` describes a proof and is none: it has no type
`@(P)`, and no expression turns one into a proof except `prove!` with `by`.

r[logic.strategy.term]
`g.want()` and `f.says()` are values of the logical enum `std::proof::Term`,
which describes how a proposition or value is written, after evaluation:

| Form | Describes |
|---|---|
| `Term::Local(n)` | A variable or a named fact of the context |
| `Term::Bound(n)` | The variable of the `n`th `Term::Forall` around it, counted outwards from 0. One that stands for `a ==> p` counts too |
| `Term::Number(n)` | A numeral |
| `Term::Name(s)` | A fn, constructor or type, by its `Symbol` |
| `Term::Call(f, a)` | `f` applied to one argument; `f(a, b)` is `Call(Call(f, a), b)` |
| `Term::Same(a, b)` | `a === b` |
| `Term::If(c, a, b)` | `if c { a } else { b }` |
| `Term::Both(p, q)` | `p && q` |
| `Term::Forall(a, p)` | `forall |x: a| p`, and `a ==> p` |

There are forms with no name of their own. A `match` on a `Term` therefore
needs an arm for the rest, `_` or a name, even when it has an arm for each form
above. `same(a, b)` says whether two terms are written alike. Propositions
that are equivalent, and values that are equal, may have different
descriptions. A `Symbol` is not a `Name`: finding a fn in the goal does not
allow a strategy to open it.

r[logic.strategy.names]
`names!(a, b, ..)` is the `List<Name>` of the definitions and lemmas a
strategy may use, in the order written. It is written only inside a closure
that is the strategy after `by`; a strategy that is a logic fn takes its names
as a parameter. Each name is a path to a logic fn. There may be none, and 32 at
most:

- a **lemma** when its result is a proof. Its declaration is used and not its
  body, so it may be named wherever it may be called, a trusted one included;
- a **definition** otherwise. It may be named only where `unfold!` may open a
  call of it: the access rules are those of chapter 22 (`logic.unfold.lookup`,
  `logic.unfold.helpers`, `logic.unfold.defaults`, `logic.unfold.generic` and
  `logic.unfold.checked`), and so is what is recorded
  (`logic.unfold.dependencies`).

Anything else is an error at the name: a runtime fn, a lemma that takes a
permission, a definition without a body. A step passes over a name that gives
it nothing. A name is a use of what it names, as a call is.

A declaration depends on what it calls, opens and names, and on the strategies it
runs. One that depends on itself, where at least one step of the way is a name or
a run, is an error, whether or not a run gets there. Recursion by calls alone is
as before.

r[logic.strategy.equation]
A name gives equations. A definition `f` gives `f(xs) === body` for one opening
of a call, as `unfold!` does. When `f` recurses on a parameter, it gives one
only for a call whose argument there is a known constructor. When `f` recurses
by `#[decreases]`, it gives one for any call, so `g.open` suits it and
`g.simplify` may stop only at its limit. A lemma gives an equation when its
result is one, `l === r`, and every parameter that is not a proof occurs in
`l`. The equation applies to a term that is `l` for some arguments, when
`g.check()` would prove each proposition the lemma needs at them.

## The steps

r[logic.strategy.steps]
`std::proof` has these steps. `Try` stands for `Goal -> Option<Proof>` here.

Steps that finish a goal return a proof of `g`, or `None` where they find none
or do not fit the form of the goal:

| Step | What it does |
|---|---|
| `g.check()` | Proves what a hole proves (`logic.hole`), with the facts of `g` |
| `g.compute()` | Proves a goal that evaluation decides, as `by compute` does today |
| `g.linear()` | Linear arithmetic (`logic.hole.linear`), with the facts of `g` |
| `g.search(names)` | The search of `logic.strategy.search` |
| `g.by_cases(c: Term, yes: Try, no: Try)` | Proves the goal by `yes` where `c`, of type `bool`, holds, and by `no` where it does not. Each gets the goal with that as a new fact, and with every `if` on `c` replaced by the branch it takes |
| `g.split(yes: Try, no: Try)` | `g.by_cases(c, yes, no)`, for the condition `c` of the goal's first `if`. An `if` in the condition of another comes before it; otherwise the first is the outermost, then the leftmost |
| `g.and(first: Try, second: Try)` | Proves a goal `p && q` by a strategy for each half |
| `g.intro(rest: Try)` | Proves `forall |x: A| p` or `a ==> p` by a strategy for `p`, with `x` or the fact `a` in its goal |

Steps that change a goal return one from whose proof a proof of `g` is built.
Where nothing applies, that is `g`:

| Step | What it does |
|---|---|
| `g.open(names)` | For each name in order, rewrites the goal once, by the first equation of that name that applies |
| `g.simplify(names)` | Rewrites the goal by these equations, and takes the branch of an `if` whose condition the facts decide, until nothing applies or 100 rewrites are made |
| `g.learn(names)` | Does the same to each fact, up to 20 rewrites each, and adds what results as a fact |
| `g.substitute()` | Rewrites the goal once, left to right, by each fact that is an equation, the newest first |
| `g.swap(e: Equation)` | Rewrites the goal by `e` |
| `g.have(f: Fact)` | Adds the fact `f` |

The rest are the parts for steps of one's own:

| Part | What it gives |
|---|---|
| `g.equation(name: Name, t: Term)` | The equation of `name` whose left side is `t`, or `None` |
| `g.decided(c: Term)` | `c === true` or `c === false`, where the facts of `g` decide it, or `None` |
| `f.equation()` | The fact `f` as an equation, or `None` |
| `f.with(e: Equation)` | The fact `f` rewritten by `e` |
| `f.specialize(t: Term)` | For a fact `forall |x: A| p`, the fact that `p` holds of `t`; for a fact `a ==> p`, `None`, as for any other form and for a `t` not of type `A` |
| `find(t: Term, f: Term -> Option<Equation>)` | The first equation that `f` gives for a part of `t` |
| `or_else(p: Option<Proof>, q: Option<Proof>)` | `p` where it is a proof, and otherwise `q` |

The first match is the outermost, then the leftmost. A rewrite replaces every
occurrence of the equation's left side.

`std::proof` declares some of these without a body, and the compiler runs them:
they are its **built-in steps**. `check`, `compute`, `linear`, `search`, `open`,
`simplify`, `learn` and `substitute` are built in, and so are the parts that
match, rewrite or decide: `swap`, `equation`, `decided`, `with` and `specialize`. A
step that takes a strategy has a body. `check`, `compute`, `linear` and
`search` are also fns, as in `linear(g)`, so that each can follow `by`;
`search(g)` is `g.search(names!())`.

A built-in step is a logic fn without a body, so nothing can be proved about what
it returns. It is not trusted (`mod.std.trusted`). It has no contract, and its
result type has a value for any arguments, `None` or one of the arguments, so
nothing false follows from declaring it. The kernel checks the proof that a run
ends with.

r[logic.strategy.search]
`g.search(names)` uses the facts of `g`, the equations and lemmas of `names`, and
`linear`. Unlike `check`, it splits the goal on the condition of an `if` and on a
fact `p || q`, and uses a `forall` fact at values it finds in the goal and the
facts. It uses no other definition or lemma and does no induction. The
order in which it tries them is not specified, and may change with the
compiler. It stops after a fixed amount of work.

## Running a strategy

r[logic.strategy.run]
A strategy is run by evaluating it, and each part only when its value is
needed: `or_else(p, q)` does not run `q` where `p` is a proof. It sees its goal
and its names, and nothing else of the program or the machine. Where the next
step depends on a value that is not known when the program is checked, such as
a parameter of the lemma being proved, the program is rejected, at the strategy,
with that value named.

Where a run ends with `None`, the error shows what was left to prove: the goal,
with its facts, of the last of `check`, `compute`, `linear` and `search` that the
run evaluated, or the goal due there if it evaluated none.

A run ends, since logic fns are total (`logic.fn.total`), and does a limited
amount of work. Work is counted in evaluation steps, and each built-in step
counts for the terms it reads and the search it does, so that the count bounds
the time. A run past the limit is an error that says so. The limit is one
number for every strategy of a compiler. The count does not depend on the
machine or its load, so a compiler gives one answer everywhere. A `check` asked
for by a hole, or by leaving `by` out, is no run in this sense: it has the limits
of `logic.hole` only.

r[logic.strategy.crate]
Running a strategy reads the bodies of the logic fns it calls. They are those
of the crate being checked and of std. A run that reaches a logic fn of any
other crate is an error at the strategy, which names that fn and its crate; so is
one that reaches a logic fn without a body, such as a trusted one, unless it is a
built-in step.

A body is read to be run: `unfold!` and `names!` may open no more than before
(`logic.unfold.dependencies`), so the proof found depends on none of these
bodies. They are no part of a signature (`mod.signature`). A declaration that
runs a strategy records the bodies the run read, and is checked again when one of
them changes. Only such a declaration waits for a body.

r[logic.strategy.erase]
Nothing of a strategy is in the declaration that runs it. It holds the proof, a
term that calls no strategy, which may be stored as any found proof is
(`logic.hole.store`). So a strategy may also stand in a signature, which then
holds the proof and needs no name opened by whoever calls it.

## Amended rules

`logic.prove`: "`by compute` and `by linear` name one procedure instead of a
proof" becomes "`by` a strategy, such as `compute` or `linear`, runs it
(`logic.prove.strategy`). `prove!(_) by e` takes the proposition from its place
(`logic.prove.due`)".

`logic.prove.procedure` is replaced by `logic.prove.strategy`. Chapters 5 and 37
say "strategy" where they say "procedure".

`logic.hole.narrow`: "The list of procedures is closed" becomes "A hole runs the
strategy `check` and no other", and "There is no procedure for sequences" becomes
"`check` has no step for sequences".

`ops.by`: the first form of `p` has a value that is "a proof or a strategy", and
the third, "`compute` or `linear`, to name one procedure", goes, since the first
covers it. `logic.rewrite.by` changes in the same way. "No search runs for that
obligation" is said of a proof only; a strategy is run
(`logic.prove.strategy`).

`ops.by.prop`: "`by p` is accepted when the type of `p` is that proposition up to
evaluation" gains "; a strategy is run with that proposition as its goal".

`ops.by.operands`: "a named procedure is allowed there" becomes "a strategy is
allowed there".

`logic.unfold.scope`: "a goal is proved through a body only where
`unfold!` names it" becomes "a goal is proved through a body only where
`unfold!` or `names!` names it". After "stay opaque until separately opened" it
says: "A step may open a definition of its `names!` in what another opening
brought in, within its limits (`logic.strategy.steps`)."

`logic.unfold.open`: "Neither the search nor any other conversion opens or
folds an application that no written `unfold!` names" gains "or `names!`". The
conversion that the rule allows is still for `unfold!` alone: a step opens a
definition by its equation, and the proof it describes has the type of the goal.

`logic.unfold.dependencies`: a definition in `names!` records what an
`unfold!` of it does. After "no opening authorizes importing an external
compilation unit's bodies for checking", it says: "Running a strategy reads
bodies of std and opens none (`logic.strategy.crate`)."

`mod.check`: "Ordinary calls to unchanged signatures remain signature-only"
gains "; a declaration that runs a strategy also depends on the bodies the run
read (`logic.strategy.crate`)".

`mod.prelude`: the table gains the row "`check`, `compute`, `linear`, `search` | `std::proof`".

`logic.hole` gains: "A hole asks for the strategy `check`
(`logic.prove.strategy`)."

`ops.match.exhaustive`: after its list of types, it says: "A `match` on
`std::proof::Term` covers it only with `_` or a binding, since the type has
forms that are not listed (`logic.strategy.term`)."

`builtin.syntax` gains the form `names!(...)`, and the table of
`syntax.expr.builtin` gains the row "`names!` | paths to logic fns, up to 32"
and reads "one proposition, then optionally `by` and a proof or a strategy; or
`_`, then `by` and a proof or a strategy" for `prove!`.

`mod.std.trusted`: after its first sentence, it says: "The built-in steps of
`std::proof` (`logic.strategy.steps`) also have no body, and are not trusted:
nothing is assumed of what they return."

`core.syntax.functions`: "A function with no body is a trusted declaration" gains
", except a built-in step of `std::proof`, which has no contract to assume
(`logic.strategy.steps`)".
