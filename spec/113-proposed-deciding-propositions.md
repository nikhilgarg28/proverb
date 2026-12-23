# 113. Proposed: deciding propositions (RFC 0113)

**Every rule in this chapter is proposed by
[RFC 0113](../design/rfcs/0113-deciding-propositions.md). None is accepted or
implemented.** If it is accepted, the `logic` rules join chapter 5 after
`logic.decide`, the `gen` rules join chapter 7, and the amendments at the end are
made. The open choices are on
[deciding-propositions](../issues/deciding-propositions.md).

## Deciders

r[logic.decide.decider]
A **decider** of a proposition `P(xs)` is a logic fn `d(xs) -> bool` with a
proof of `d(xs) === true <==> P(xs)`. `decide!(P)` is the value of `P`'s
decider. Which decider that is depends only on the form of `P`
(`logic.decide.forms`), so a proposition has at most one. It is an ordinary logic
fn whose proof the kernel checked, and `decide!` adds no trust. A proposition
with no decider is rejected, and the error names the part that has none.

```proverb
#[derive(Logical, Copy, DecidableEq)]
enum Color { Red, Green, Blue }
logic fn cost(c: Color) -> Nat { if decide!(c === Color::Red) { 1 } else { 2 } }   // accept

#[derive(Logical, Copy)]
enum Plain { A, B }
logic fn is_a(p: Plain) -> bool { decide!(p === Plain::A) }                        // reject: P0325
```

r[logic.decide.forms]
These propositions have a decider, and no others:

| Proposition | When |
|---|---|
| `true`, `false`, and a `bool` used as a proposition | always |
| `<`, `<=`, `>`, `>=`, `==`, `!=`, `===`, `!==` of numbers (`Nat`, `Int` and the integer models), and chains of them | always |
| `a === b`, `a !== b` at another type `T` | `T: DecidableEq` (`gen.std.decidable-eq`) |
| `a == b`, `a != b` at another type `T` | `T: ExactEquiv + DecidableEq`; otherwise when `T`'s `equiv` is a fn with a decider |
| `P && Q`, `P \|\| Q`, `!P`, `P ==> Q`, `P <==> Q` | `P` and `Q` have one |
| `matches!(e, p)`, `matches!(e, p if G)` | always; `G` has one |
| `if c { P } else { Q }`, `match e { p => P, .. }`, a block ending in `P` | `P` and `Q`, or every arm, have one |
| `f(args)` for a logic fn `f` that returns `Prop` | `f` is marked `#[decidable]` (`logic.decide.fn`) |
| `forall \|i: Nat\| P` | `logic.decide.range` |

Each part is decided where it stands: the right side of `&&` and `==>` may use
the left side, and an arm may use its pattern. A parameter of type `Prop` and a
member called through a bound have no decider.

```proverb
logic fn at(l: List<Nat>, i: Nat) -> bool { decide!(i < len(l) && l[i] === 0) }               // accept
logic fn small(l: List<Nat>) -> bool { decide!(match l { Nil => false, Cons(x, _) => x < 3 }) }  // accept
logic fn any(p: Prop) -> bool { decide!(p) }                                                  // reject: P0325
```

r[logic.decide.range]
`forall |i: Nat| P ==> Q` has a decider when a part of the `&&` parts of `P` is
`i < e` or `i <= e`, `e` does not mention `i`, and the proposition with that part
left out has a decider for an `i` that satisfies it. The decider tries each such
`i`.

```proverb
logic fn all_small(l: List<Nat>) -> bool { decide!(forall |i: Nat| i < len(l) ==> l[i] < 10) }   // accept
logic fn all(p: fn(Nat) -> bool) -> bool { decide!(forall |i: Nat| p(i)) }                       // reject: P0325
```

## A decider of one's own

r[logic.decide.fn]
`#[decidable]` on a logic fn that returns `Prop` gives it a decider. The compiler
writes it from the fn's body, which must have a decider under the fn's own
bounds and `needs`. A call of the fn in its own body is decided by the decider
itself, with the fn's measure. The decider has the fn's parameters and `needs`,
and is `open` exactly when the fn is (RFC 0063).

The attribute is part of the fn's signature: another module may decide `f(args)`
without seeing the body of `f`, and learns nothing about it. On a fn that does
not return `Prop`, the attribute is rejected.

```proverb
#[decidable]
logic fn even(n: Nat) -> Prop { n % 2 === 0 }                      // accept
#[decidable]
logic fn constant(f: fn(Nat) -> Nat) -> Prop { forall |x: Nat| f(x) === f(0) }   // reject: P0325, at the forall
```

r[logic.decide.fn.proof]
`#[decidable(p)]` gives `f` the decider that `p` states. `p` names a logic fn of
the same module, with the parameters and `needs` of `f` in the same order, whose
result is `@(d(xs) === true <==> f(xs))`, where `xs` are the parameters and `d` is
a logic fn. `p` and `d` may have bounds that `f` has not; `f(args)` then has a
decider only where they hold.

```proverb
#[decidable(has_ok)]
logic fn has<T>(l: List<T>, x: T) -> Prop { .. }
logic fn has_ok<T: Copy + DecidableEq>(l: List<T>, x: T) -> @(find(l, x) === true <==> has(l, x)) { .. }
```

## What a condition makes known

r[logic.decide.facts]
Where `decide!(P)` is `true`, `P` is known, and where it is `false`, `!P` is:
in the branches of an `if`, and wherever a fact equates it with `true` or
`false`. This holds for every decider, by its proof, and also where the fact
names the decider `d(xs)` itself. In `if h: decide!(P)`, `h` is a proof of `P` in
the `then` branch and of `!P` in the `else` branch. A fact read this way is not
split (`logic.hole.fact`).

```proverb
logic fn f(n: Nat) -> Nat { if h: decide!(even(n)) { half(n)#(h) } else { 0 } }   // accept: h is @(even(n))
```

## Equality

r[gen.std.decidable-eq]
`std::logical::DecidableEq: Logical` (lang item `logic.decidable_eq`) has two
members, `logic fn same(a: Self, b: Self) -> bool` and
`logic fn decides(a: Self, b: Self) -> @(Self::same(a, b) === true <==> a === b)`. An
implementation defines both, and one whose `decides` does not prove its type is
rejected.

`Nat`, `Int`, `bool`, `()` and `Phantom<T>` implement it. So do tuples of up to 12
components, `List<T>`, `ModelOf<Option<T>>` and `ModelOf<Result<T, E>>` when their
components' types, or the payloads' models, do.

```proverb
logic fn both<T: Copy + DecidableEq>(a: T, b: T, c: T) -> bool { decide!(a === b && b === c) }   // accept
logic fn both<T: Logical + Copy>(a: T, b: T, c: T) -> bool { decide!(a === b && b === c) }                 // reject: P0325
```

r[gen.derive.decidable-eq]
`#[derive(DecidableEq)]` on a logical struct or enum implements it, and
`#[derive(Model(derive(DecidableEq)))]` implements it for a type's structural
model. `same` is `true` for two values of one variant whose fields are the same,
in order. A field whose type is a proof is not compared, since any two proofs of
one proposition are the same (`logic.prop.match.proof`). Every other field's type must be
`DecidableEq`, or the type itself; the implementation of a generic type has that
bound on each type parameter that a compared field mentions. `same` is `open`
unless the type is recursive.

The derive is rejected on a type with a field that has no decider, such as a
`Prop` or a function; with a field whose type mentions an earlier field; and on a
type that occurs inside another type in one of its own fields, such as
`List<Self>`.

## Without a decider

r[logic.classical]
`classical!(P)` is the `bool` that is `true` exactly when `P` holds, for any
proposition `P`. It is written only in logical code. It makes the same facts known
as `decide!` (`logic.decide.facts`). It has no body: evaluation never gives its
value, and a strategy whose run depends on it fails. That it is `true` exactly
when `P` holds is assumed (`assumed.classical`), and is the only thing assumed
of it.

```proverb
logic fn split<T: Logical + Copy>(a: T, b: T) -> @(a === b || !(a === b)) {
    if classical!(a === b) { _ } else { _ }                          // accept
}
logic fn one() -> @(classical!(1 === 1) === true) { prove!(classical!(1 === 1) === true) by compute }   // reject
```

## Amendments

`logic.decide`: the list of propositions, "an order or equality comparison .. that
have deciders", becomes "(`logic.decide.forms`)". "lowers to the prelude's deciders
(`Nat.ble`, `Nat.beq` and the others), so it adds no trust" becomes "lowers to that
decider, so it adds no trust". "A user-defined decider is not provided" goes.

`logic.if`: "the fix is to decide it with `decide!`" gains ", or with `classical!`
where it has no decider". The last sentence gains "; where `c` is `decide!(P)` or
`classical!(P)`, that is `P` and `!P` (`logic.decide.facts`)".

`logic.choice`: "The logic admits the choice principle" gains ". It does not say
whether a proposition holds; `classical!` does (`logic.classical`)".

`logic.fn.total`: `#[decidable]` joins the attributes a logic fn may have.

`builtin.syntax`: the bare forms gain `decide!(...)`, `classical!(...)` and
`matches!(...)`. The first and the last are in use and were left out of the
list.

`gen.derive.model.relations`: the traits that `Model(derive(..))` accepts gain
`DecidableEq`.
