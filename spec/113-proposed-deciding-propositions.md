# 113. Proposed: deciding propositions (RFC 0113)

**Every rule in this chapter is proposed by
[RFC 0113](../design/rfcs/0113-deciding-propositions.md). None is accepted or
implemented.** If it is accepted, the `logic` rules join chapter 5 after
`logic.decide`, the `gen` rules join chapter 7, and the amendments at the end are
made. The owner chose the attribute and `classical!`; the choices are on
[deciding-propositions](../issues/deciding-propositions.md).

## Deciders

r[logic.decide.decider]
A **decider** of a proposition `P(xs)` is a logic fn `d(xs) -> bool` with a
proof of `d(xs) === true <==> P(xs)`. `decide!(P)` is a call of `P`'s decider.
Which decider that is depends only on the form of `P` (`logic.decide.forms`). It is
an ordinary logic fn whose proof the kernel checked, and `decide!` adds no trust. A
proposition with no decider is rejected, and the error names the part that has
none.

```proverb
#[derive(Logical, Copy, DecidableEq)]
enum Color { Red, Green, Blue }
logic fn cost(c: Color) -> Nat { if decide!(c === Color::Red) { 1 } else { 2 } }   // accept

#[derive(Logical, Copy)]
enum Plain { A, B }
logic fn is_a(p: Plain) -> bool { decide!(p === Plain::A) }                        // reject: P0325
```

r[logic.decide.itself]
A decider and its proof are defined without themselves. In the body of `d`, and in
what it opens, `decide!(P(ys))` is a recursive call of `d`, so `logic.fn.total`
applies to it: `ys` is a smaller part of a parameter, or a measure decreases. In the
proof it is a use of the proof being given, under the same rule. Any other use is a
logical definition that depends on itself (P0326). This holds for an
implementation of `DecidableEq` at its own type and for a fn marked `#[decidable]`.

```proverb
impl DecidableEq for Color {
    logic fn same(a: Color, b: Color) -> bool { decide!(a === b) }   // reject: it calls itself
    ..
}
```

r[logic.decide.computes]
A decider computes: its body, and the logic fns it calls, use neither
`classical!` (`logic.classical`) nor `choose` (`logic.choice`). One that does is
rejected where it is declared a decider, and the error names the calls that lead
there. Its proof may use either. Whether a logic fn uses one of them, itself or
through a call, is part of its signature, so the check reads no other body.

r[logic.decide.forms]
These propositions have a decider, and no others:

| Proposition | When |
|---|---|
| `true`, `false`, and a `bool` used as a proposition | always |
| `<`, `<=`, `>`, `>=`, `==`, `!=`, `===`, `!==` of numbers (`Nat`, `Int` and the integer models), and chains of them | always |
| `===`, `!==`, `==`, `!=` of `bool`s | always |
| `a === b`, `a !== b` at another type `T` | `T: DecidableEq` (`gen.std.decidable-eq`) |
| `a == b`, `a != b` at another type `T` | `T: ExactEquiv + DecidableEq` |
| `P && Q`, `P \|\| Q`, `!P`, `P ==> Q`, `P <==> Q` | `P` and `Q` have one |
| `matches!(e, p)`, `matches!(e, p if G)` | always; `G` has one |
| `if c { P } else { Q }`, `match e { p => P, .. }`, a block ending in `P` | `P` and `Q`, or every arm, have one |
| `f(args)` for a logic fn `f` that returns `Prop` | `f` is marked `#[decidable]` (`logic.decide.fn`) |
| `unfold!(f(args))` that is a proposition | the body has one |
| `forall \|i: Nat\| P` | `logic.decide.range` |

Each part is decided where it stands, with the facts it has there: the right side
of `&&` and `==>` knows the left, the right side of `||` knows that the left is
false (`logic.facts.flow`), and an arm knows its pattern. In particular, a
parameter of type `Prop`, a member called through a bound, a declared proposition
(RFC 0070) and an order of a type that is not a number have no decider. A fn marked
`#[decidable(p)]` that states one of them has.

```proverb
logic fn at(l: List<Nat>, i: Nat) -> bool { decide!(i < len(l) && l[i] === 0) }               // accept
logic fn small(l: List<Nat>) -> bool { decide!(match l { Nil => false, Cons(x, _) => x < 3 }) }  // accept
logic fn any(p: Prop) -> bool { decide!(p) }                                                  // reject: P0325
```

r[logic.decide.known]
Evaluation gives `decide!(a === b)` a value where both sides are numerals, `bool`s
or built from constructors: `false` when the constructors differ, and otherwise
that of the equations of the fields, together. It does so for an implementation
that a derive or std wrote. An implementation written by hand is a closed logic fn
like any other. `decide!(f(args))` opens where `f(args)` does, and is then
`decide!` of the body.

```proverb
logic fn known() -> @(cost(Color::Red) === 1) {
    rewrite cost(Color::Red) => unfold!(cost(Color::Red));
    _                                                        // accept: Red === Red is known
}
```

r[logic.decide.range]
`forall |i: Nat| P ==> Q` has a decider when one of the `&&` parts of `P` bounds
`i`: it is `i < e` or `i <= e`, also written `e > i` or `e >= i` or as the end of a
chain `a <= i < e`. The bound used is the first, from the left, whose `e` does not
mention `i` or a later variable and needs no other part of `P` to be well-formed.
The proposition without that part must have a decider for an `i` within the bound.
The decider tries each such `i`. `forall |i: Nat, j: Nat| P ==> Q` is a `forall` over
`i` of one over `j`, so `P` bounds `i` without `j`. A `forall` over another type
has no decider.

```proverb
logic fn all_small(l: List<Nat>) -> bool { decide!(forall |i: Nat| i < len(l) ==> l[i] < 10) }   // accept
logic fn all(p: Nat -> bool) -> bool { decide!(forall |i: Nat| p(i)) }                           // reject: P0325
```

## A decider of one's own

r[logic.decide.fn]
`#[decidable]` on a logic fn that returns `Prop` gives it a decider. The compiler
writes it from the fn's body, which must have a decider under the fn's own
bounds and `needs`. A call of the fn in its own body is a recursive call of the
decider, with the fn's measure (`logic.decide.itself`). The decider has the fn's
parameters and `needs`.

The attribute is part of the fn's signature: another module may decide `f(args)`
without seeing the body of `f`, and learns nothing about it. The attribute stands
on a free fn or an inherent one. It is rejected on a fn that does not return
`Prop`, and on a member of a trait or of its implementation, whose signature the
trait fixes (`gen.trait.contract`).

```proverb
#[decidable]
logic fn even(n: Nat) -> Prop { n % 2 === 0 }                      // accept
#[decidable]
logic fn constant(f: Nat -> Nat) -> Prop { forall |x: Nat| f(x) === f(0) }   // reject: P0325, at the forall
```

r[logic.decide.fn.proof]
`#[decidable(p)]` gives `f` the decider that `p` states. `p` names a logic fn of
the same module, with the parameters and `needs` of `f` in the same order, whose
result is `@(d(xs) === true <==> f(xs))`, where `xs` are the parameters and `d` is
a logic fn. `p` and `d` may be less visible than `f`. They may have bounds that `f`
has not; those are then part of the signature of `f`, and `f(args)` has a decider
only where they hold.

```proverb
#[decidable(has_ok)]
logic fn has<T>(l: List<T>, x: T) -> Prop { .. }
logic fn has_ok<T: Copy + DecidableEq>(l: List<T>, x: T) -> @(find(l, x) === true <==> has(l, x)) { .. }
```

## What a condition makes known

r[logic.decide.facts]
Where `decide!(P)` is `true`, `P` is known, and where it is `false`, `!P` is:
in the branches of an `if`, and wherever a fact equates it with `true` or `false`.
This holds for every decider, by its proof. In `if h: decide!(P)`, `h` is a proof of
`P` in the `then` branch and of `!P` in the `else` branch. A fact read this way is
not split (`logic.hole.fact`).

A call of the fn `d` that `#[decidable(p)]` uses is not `decide!`. From
`d(xs) === true`, `f(xs)` follows by calling `p(xs)`.

```proverb
logic fn f(n: Nat) -> Nat { if h: decide!(even(n)) { half(n)#(h) } else { 0 } }       // accept: h is @(even(n))
logic fn g(n: Nat, h: @(is_even(n) === true)) -> @(even(n)) { _ }                    // reject: P0312
logic fn g(n: Nat, h: @(is_even(n) === true)) -> @(even(n)) { let e = is_even_ok(n); _ }   // accept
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
components' types, or the payloads' models, do. At `Nat`, `Int` and `bool`, `same`
evaluates to the prelude's decider everywhere, so that `decide!(a === b)` means one
thing in generic code and at these types.

```proverb
logic fn both<T: Copy + DecidableEq>(a: T, b: T, c: T) -> bool { decide!(a === b && b === c) }   // accept
logic fn both<T: Logical + Copy>(a: T, b: T, c: T) -> bool { decide!(a === b && b === c) }       // reject: P0325
```

r[gen.derive.decidable-eq]
`#[derive(DecidableEq)]` on a logical struct or enum implements it, and
`#[derive(Model(derive(DecidableEq)))]` implements it for a type's structural
model. `same` is `true` for two values of one variant whose compared fields are the
same. A field that is a proof is not compared: once the compared fields are the
same, the two proofs prove one proposition, and are then the same
(`logic.prop.match.proof`). Every compared field's type must be `DecidableEq`, or the
type itself. The implementation of a generic type has that bound on each type
parameter that a compared field mentions: `T: DecidableEq` for a logical type, and
`ModelOf<T>: DecidableEq` for the model of a run-time type.

The derive is rejected on a type with a compared field that has no decider, such as
a `Prop` or a function; with a compared field whose type mentions an earlier field;
and on a type that occurs inside another type in one of its own fields, such as
`List<Self>`.

## Without a decider

r[logic.classical]
`classical!(P)` is the `bool` that is `true` exactly when `P` holds, for any
proposition `P`. It is written only in logical code. It makes the same facts known
as `decide!` (`logic.decide.facts`). It has no body: evaluation never gives its
value, a strategy whose run depends on it fails, and no decider uses it
(`logic.decide.computes`). That it is `true` exactly when `P` holds is assumed
(`assumed.classical`), and is the only thing assumed of it.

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

`logic.unfold.scope`: "a goal is proved through a body only where `unfold!` names it"
gains ", or through a derived decider at known values (`logic.decide.known`)".

`syntax.attr`: the table gains the row "`#[decidable]`, `#[decidable(p)]` |
`logic.decide.fn`, `logic.decide.fn.proof`".

`builtin.syntax`: the bare forms gain `decide!(...)`, `classical!(...)` and
`matches!(...)`. `syntax.expr.builtin` gains the row "`decide!`, `classical!` | one
proposition". `decide!` and `matches!` are in use and were left out of the list.

`gen.derive.model.relations`: the traits that `Model(derive(..))` accepts gain
`DecidableEq`.

The [trust model](../design/TRUST.md) gains, under Assumptions:
"`assumed.classical` (RFC 0113) | `classical(p) === true <==> p`, for the bodyless
`classical: Prop -> bool` of the kernels' prelude | A proof may split on a
proposition that has no decider | Defining `classical` from `choose`
(`logic.choice`), once that is built".
