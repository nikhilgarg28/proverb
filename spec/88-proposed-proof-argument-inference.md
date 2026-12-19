# 88. Proposed: logic-call parameters found from proof arguments (RFC 0088)

**Every rule in this chapter is from
[RFC 0088](../design/rfcs/0088-proof-argument-inference.md), which is a
draft.** If the RFC is accepted, these rules join chapter 5 after `logic.fn.lemma`.

r[logic.call.infer]
A call of a logic fn may leave out type and logical generic arguments that
its proof arguments determine. Each generic parameter takes, in this order:
the argument written for it; else what the proof arguments find for it
(`logic.call.infer.proposition`); else its default
(`gen.param.default`). A written generic list may stop early, and the
parameters after it are found or take their defaults. A parameter inherited from a qualified path, as `T` in
`T::symm(..)`, is written. The type checker does the finding, so a bound on
a type found this way is resolved and checked like any other bound, and a
found value is passed as if it were written there, with the conversions a
written argument would get. A logical parameter that no source fixes is an
error in a logic body. Elsewhere this rule does not change what happens to
it. Matching does not use the type the call is expected to have.

```
pub logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b) { .. }
logic fn f(x: Nat, y: Nat, h: @(x == y)) -> @(x === y) { exact(h) }   // T = Nat, a = x, b = y
```

r[logic.call.infer.proposition]
A proof argument contributes when it has a *stated proposition*: it is a
local, parameter or field declared `@(Q)`; a fact name, whose proposition is
its condition or the `gives` it names; a call of a logic fn whose result is
`@(R)`, taken at that call's arguments; `prove!(Q)`; or a block whose last
expression is one of these. Any other argument, `_` among them, contributes
nothing, and a `_` argument is searched for only once the parameters are
known. The parameter's proposition and the stated one are matched as
written, after names are resolved: an operator, a call of the same fn, a
constructor, a field access, a literal and a quantifier each match one of
the same kind and name, part by part, and a variable bound by a quantifier
matches the one at the same place. A parameter met in the parameter's
proposition is found as the term at the same place, unless that term
mentions a variable bound inside the proposition. No definition is
unfolded, no `rewrite` in force applies, and nothing is searched. Proof
arguments are matched from left to right.

```
logic fn pos(n: Int) -> Prop { 0 < n }
logic fn widen<a: Int>(h: @(0 < a)) -> @(0 <= a) { _ }
logic fn g(x: Int, p: @(pos(x))) -> @(0 <= x) { widen(p) }   // reject: `a` is not determined
logic fn keep<a: Int>(h: @(pos(a))) -> @(pos(a)) { h }
logic fn k(x: Int, p: @(pos(x))) -> @(pos(x)) { keep(p) }   // `pos(a)` against `pos(x)`: a = x
```

r[logic.call.infer.agree]
Where a parameter is found at more than one place, or is written and also
met in a proof argument's proposition, the first value stands: the written
one, else the one from the leftmost proof argument. That each other place
agrees with it is an obligation at the call, discharged as a hole, as for
the indices of a passed permission ([perm.index-eq](08-permissions.md)).
The proof argument is then checked against its parameter along those
equalities. Where the two propositions differ anywhere but at a parameter's
place, the argument proves the wrong proposition, as today.

```
logic fn chain<a: Int, b: Int, c: Int>(h1: @(a < b), h2: @(b < c)) -> @(a < c) { _ }
logic fn k(w: Int, x: Int, y: Int, z: Int, e: @(x === y), p: @(w < x), q: @(y < z)) -> @(w < z) {
    chain(p, q)   // b = x from p; `y === x` from q is the hole, which e proves
}
```
