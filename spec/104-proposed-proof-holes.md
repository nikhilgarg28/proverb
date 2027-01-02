# 104. Proposed: what a proof hole may do (RFC 0104)

**Every rule in this chapter is from
[RFC 0104](../design/rfcs/0104-proof-holes.md), which the owner accepted on
2026-12-23. None is implemented yet.** When they are, these rules join chapter 5
after `logic.hole`, and the amendments at the end are made. The choices behind them are on
[proof-holes](../issues/proof-holes.md). A hole `_` asks for the strategy `check`
(`logic.prove.strategy`, [chapter 101](101-proposed-proof-strategies.md)), so what
this chapter says of a hole it says of `check`.

r[logic.hole.principle]
A step of a hole proves its goal from the facts, or leaves other goals to prove.
`_` has only steps for which both of these hold:

- **There is nothing to tell it.** The form of the goal and of the facts in scope
  gives the step. No definition, lemma, value or case is left for the programmer
  to name. Where several facts, or both sides of a `||` goal, fit, each is
  tried, and it does not matter which one succeeds.
- **It proves nothing twice.** The goals it leaves are made of parts of the goal,
  are the goal with a known value put in, or are what a fact's form asks for: its
  premise, or the negation of its conclusion. It never
  leaves one goal to be proved more than once, each time under other facts. The
  only goal proved more than once is `False`, where `logic.hole.ruled-out` asks
  once for each side of a fact whether it is impossible.

A solver counts as one step, whatever cases it makes inside. It is in `_` only if
it needs nothing from the programmer, its work has fixed limits, and operations of
the language ask for what it proves where no proof is written, as `a + b`, `v[i]`
and a call's `needs` do for `linear`.

These are its steps, and any other is asked for by name, as a strategy
(`logic.prove.strategy`):

1. Known facts and the form of the goal, in no order that matters:
   `logic.hole.fact`, `logic.hole.goal`, `logic.hole.equal`, `logic.hole.ruled-out`,
   `logic.hole.length` and `logic.hole.laws`; the first arm of a `match` that no
   fact excludes (`logic.match.rest`); a numeral against a bounded integer
   (`types.logical.snapshot.int`); and two terms that are equal up to written
   unfolding (`logic.unfold.scope`).
2. `compute`, which proves what evaluation alone decides.
3. `linear` (`logic.hole.linear`).
4. Equal arguments (`logic.hole.goal`).

r[logic.hole.goal]
By the form of the goal alone, `_` proves:

| Goal | By proving |
|---|---|
| `p && q` | `p`, and `q` |
| `p \|\| q` | `p`, or else `q` |
| `a ==> p` | `p`, where `a` is a fact |
| `p <==> q` | `p ==> q`, and `q ==> p` |
| `forall \|x: A\| p` | `p` for a new `x` of which nothing is known |
| `!p` | `False`, where `p` is a fact |
| `if c { p } else { q }`, for propositions `p` and `q` | `p` where `c` is a fact, and `q` where `!c` is |
| a `match` on a value whose constructor is known | its arm for that constructor |
| `C(a, ..) === C(b, ..)`, for one constructor or struct `C` | the equation of each field |
| `decide!(p) === true`, or `decide!(p) === false` | `p`, or `!p` |
| `f(a, ..) === f(b, ..)`, for one logic fn, function value or operator `f` | the equation of each argument that differs |

The two goals of an `if` are its parts, so this proves nothing twice. A goal
that only has an `if` inside a value, such as `max(a, b) >= a` opened, is not of
this form, and a `match` on a value whose constructor is not known is left to the
programmer. `f(a) === f(b)` may hold where `a === b` does not, so the last row is
tried after everything else, `linear` included. It opens no definition. An argument
that is a proof is not compared, so `low(i, a) === low(j, b)` asks only for `i === j`
where `a` is a proof about `i` and `b` one about `j`. The row is not tried where the
type of another argument depends on one that differs.

A **known value** is a fact `x === v` where `x` is a variable or a place's model,
and `v` has no variable or is a constructor applied to terms, as RFC 0039 says. The
goal and the facts are also read with `v` in place of `x`. What any other equation
does is said by `logic.hole.equal`.

```
logic fn wider(n: Nat, h: @(n <= 5)) -> @(forall |i: Nat| i < n ==> i < 9) { _ }     // accept
logic fn at(x: Nat, z: Nat, h: @(x === 3)) -> @(x * z <= 3 * z) { _ }                // accept
logic fn same(x: Nat, y: Nat, z: Nat, h: @(x === y)) -> @(x * z === y * z) { _ }     // accept
logic fn along(x: Nat, y: Nat, z: Nat, h: @(x === y)) -> @(x * z <= y * z) { _ }     // accept: logic.hole.equal
```

r[logic.hole.equal]
**From [RFC 0201](../design/rfcs/0201-equal-terms-are-the-same-to-a-hole.md), which Nikhil
accepted on 2026-12-30. Not implemented yet.**
Terms that the facts make equal are the same term to a hole. Two terms are the same
when that follows from these, repeated until there is nothing new:

- A fact `a === b` makes `a` and `b` the same, and so does an equation that another
  rule reads out of a fact.
- Terms with the same head and the same parts are the same: calls of one logic fn or
  function value, one operator, one field, one constructor. Generic arguments are
  parts. A part that is a proof is not compared. Two parts whose models have
  different types, because the type depends on a part that differs, are not the same.
- Two values made by one constructor that are the same have the same fields, except a
  field whose type depends on another field. Values made by two constructors are never
  the same: where the facts make them so, that is a contradiction.
- A field of a constructor's value, a `match` or an `if` on a known constructor or
  `bool`, and an operation on known numbers are the same as their results. A value is
  known where the term is the same as that constructor, `bool` or number. A call of a
  function value that only an equation gives is not evaluated.

A goal is proved by a fact that is the same as it. In a hole, `linear` counts the same
terms as one atom; the named `by linear` reads what is written
(`logic.hole.linear.facts`). A fact and one that denies it contradict each other also
where they are the same only up to such terms, as `p(x)` and `!p(y)` do where
`x === y`.

A contradiction found through equal terms is used by a hole under
the rules of [logic.hole.fact](05-logic.md). [RFC 0202](../design/rfcs/0202-inconsistent-facts-prove-false.md)

Only the terms that occur in the goal, in a fact, or in such a result take part. For
each fact and each goal, a hole stops after two terms that were not the same became so
4,000 times. These things are not done:

- No definition is opened. An equation that has the opened body in it, as
  `p(n) === unfold!(p(n))`, is a fact like any other.
- No `forall` fact is used at a value.
- Nothing under a binder is replaced, except by a known value (`logic.hole.goal`): the
  body of a `forall`, of an `exists` or of a closure, the arms of a `match` and the
  branches of an `if` are compared as they are written. A `forall` goal is taken apart
  first, so its body does take part.
- An equation that only `linear` can prove makes no terms the same.
- `p <==> q` does not make `p` and `q` the same. It is used by its two halves
  (`logic.eq.replace`).

```
fn at(v: &[u32], i: usize, j: usize)
    needs(@(i === j), @(i < v.len()), @(v[i] < 7)) { prove!(v[j] < 7); }                        // accept
logic fn carry(p: Nat -> Prop, x: Nat, y: Nat, h: @(p(x)), e: @(x === y)) -> @(p(y)) { _ }       // accept
logic fn inside(f: Nat -> Nat, y: Nat, z: Nat, e: @(y === z),
                h: @(forall |x: Nat| f(x) <= y)) -> @(forall |x: Nat| f(x) <= z) { _ }           // reject
logic fn numbers(f: Nat -> Nat, x: Nat, y: Nat, h: @(x <= y), k: @(y <= x)) -> @(f(x) <= f(y)) { _ } // reject
```

r[logic.hole.ruled-out]
Where one side of a fact `p || q` contradicts the other facts, the other side is a
fact. Where a fact is `if c { p } else { q }`, and one branch with its condition
contradicts the other facts, the other branch and its condition are facts. This
is repeated with the facts it gives until there is nothing new.
A side is ruled out if adding it makes `False` provable where the
other facts alone did not prove `False`. A denial of a disjunct can
also decide a disjunction by `logic.hole.fact` even when the scope
already proves `False`. The proof of the disjunction must be independent
of the disjunct being denied. The existing contradiction alone never
rules out a side. [RFC 0255](../design/rfcs/0255-independent-facts.md)
A fact with neither side ruled out is not taken
apart: `_` never proves a goal in one case and then in the other.

A `bool` value `b` that is in the goal and in a fact, and that no
fact decides, counts as the fact `b === true || b === false`. A value
already decided both ways opens no case. [RFC 0202](../design/rfcs/0202-inconsistent-facts-prove-false.md)

The programmer takes a fact apart with an `if` on its condition, or with a `match`
on its proof (`logic.prop.match`), for which RFC 0070 makes `p || q` a declared
proposition.

```
logic fn other(p: bool, q: bool, h: @(p || q), n: @(!p)) -> @(q) { _ }          // accept
logic fn either(p: Prop, q: Prop, r: Prop,
                h: @(p || q), hp: @(p ==> r), hq: @(q ==> r)) -> @(r) { _ }     // reject: two cases
logic fn small(x: Nat, h: @(x === 1 || x === 2)) -> @(x <= 2) { _ }             // reject: two cases
logic fn by_hand(x: Nat, h: @(x === 1 || x === 2)) -> @(x <= 2) {               // accept
    if decide!(x === 1) { _ } else { _ }
}
```

A `for` over `0..n` depends on this rule. `Range`'s `step` is an `if` whose
`else` says that the item is `None`. In the body the item is `Some(i)`, so that
branch is ruled out, and `i < n` is a fact.

## Amended rules

These start from the text that RFC 0101 leaves.

The revision of `logic.hole` in chapter 39 goes: `logic.hole.goal` says what a
known value is. "Before the three things of `logic.hole`" in `logic.hole.length`
becomes "Before the steps of `logic.hole`", and "by the three steps of" in
`elab.hole` becomes "by the steps of". "(in the sense of `logic.hole.fact`, in each
case of a split)" in `logic.hole.laws` becomes "(in the sense of
`logic.hole.fact`)".

`logic.hole`: "It tries exactly three things, in order, and nothing else: a fact
already known at that point, up to evaluation; the strategy `compute`; the
strategy `linear`" becomes "It takes the steps of `logic.hole.principle` and no
others".

`logic.hole.fact`: "A fact is known when it follows from the facts in scope by
their logical form" gains ", up to evaluation". "and a goal that holds in each case
of a `||` fact, or in each value of a `bool` atom that a fact mentions, each case
with the facts it decides (a `bool` equation and a `||` goal included)" becomes "and
a side that `logic.hole.ruled-out` leaves". It gains: "A fact on `bool` is read through `!`:
`!b === false` is `b === true`. What a `bool` decides is a fact as well:
`decide!(p) === true` is also the fact `p`, and `decide!(p) === false` the fact `!p`.
A `bool` that an operation on `bool`s gives, such as `a == b`, is read the same way.
A fact `a === b` is also the fact `b === a`. A
goal `a === c` holds when `a === b` and `b === c` are facts for some `b`, through any
number of such facts (`logic.hole.equal`). A proposition and its negation, both facts, prove any
goal." "Each case is searched
like the hole itself" is removed, and so are the examples `either` and `range`,
which need two cases.

`logic.eq.use`: "A hole does not perform general equality rewriting", with its
exceptions, becomes "A hole counts terms that the facts make equal as the same term
(`logic.hole.equal`). It does not replace a term by another that no fact names, open
a definition, or use an equation under a `forall` fact".

`logic.hole.narrow`: after "A hole runs the strategy `check` and no other" it gains
"The list of its steps is closed: a step is added only by a rule, and only if it
meets `logic.hole.principle`".

`logic.hole.linear`: "Two atoms are the same atom when they are written the same once
numerals are evaluated" gains ", and in a hole also when the facts make them the same
(`logic.hole.equal`)".
