# 88. Proposed: logic-call parameters found from proof arguments (RFC 0088)

**Every rule in this chapter is from
[RFC 0088](../design/rfcs/0088-proof-argument-inference.md), which is a
draft.** If the RFC is accepted, these rules join chapter 5 after `logic.fn.lemma`.

r[logic.call.infer]
A call of a logic fn may leave out its type parameters and its logical
parameters. Those not written are found from the arguments: from their
types, as for any generic call, and from each proof argument whose
proposition is known, by matching the parameter's proposition against it
(`logic.call.infer.proposition`). A type parameter is found from the types
of what matched, so a bound on it is checked like any other bound. A
written generic argument is never found again. A logical parameter that
nothing determines is an error in a logic body. In a runtime body it is
left to search where the call stands, as before.

```
pub logic fn exact<T: ExactEquiv, a: T, b: T>(h: @(a == b)) -> @(a === b) { .. }
logic fn f(x: Nat, y: Nat, h: @(x == y)) -> @(x === y) { exact(h) }   // T = Nat, a = x, b = y
```

r[logic.call.infer.proposition]
A proof argument's proposition is known when the argument is a local,
parameter or field declared `@(Q)`, a fact name, a call whose result is
`@(R)` (taken at that call's arguments), `prove!(Q)`, or a block ending in
one of these. A `_` argument contributes nothing. The two propositions are
compared as written, constructor by constructor: an operator, a call of the
same logic fn, a constructor, a field access, a literal or a quantifier
matches one of the same kind and name, argument by argument. No definition
is unfolded, no `rewrite` in force applies, and no search runs. A left-out
parameter met in the parameter's proposition is found as the term at the
same position.

```
logic fn pos(n: Int) -> Prop { 0 < n }
logic fn widen<a: Int>(h: @(0 < a)) -> @(0 <= a) { _ }
logic fn g(x: Int, p: @(pos(x))) -> @(0 <= x) { widen(p) }   // reject: `a` is not determined
```

r[logic.call.infer.agree]
A parameter found from more than one place must be found as the same term
each time, compared as written after names are resolved. Otherwise the call
is rejected, and the error names both terms.

```
logic fn chain<a: Int, b: Int, c: Int>(h1: @(a < b), h2: @(b < c)) -> @(a < c) { _ }
logic fn k(w: Int, x: Int, y: Int, z: Int, p: @(w < x), q: @(y < z)) -> @(w < z) {
    chain(p, q)   // reject: `b` is `x` from `p` and `y` from `q`
}
```
