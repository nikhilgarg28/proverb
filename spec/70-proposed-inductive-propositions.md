# 70. Proposed: declared propositions in the core (RFC 0070)

These rules are proposed by [RFC 0070](../design/rfcs/0070-inductive-propositions.md)
and are not in force until the owner accepts it. On acceptance the
`logic.*` rules move to chapter 5 beside `logic.prop.decl`, and
`core.decl.prop` to chapter 13 beside `core.decl.inductive`
([chapter 33](33-proposed-recursive-logical-types.md)). Decisions D1 to D5
of [inductive-propositions](../issues/inductive-propositions.md) are
written here with the recommended options.

## The parts of an arm's condition

r[logic.prop.decl.parts]
The *parts* of an arm's condition are the operands of the `&&` operators
at the top of the block's final expression, left to right, not counting
an `&&` inside parentheses, brackets or a nested block. A condition with
no such `&&` has one part, itself. `Via(middle: State) => { transition(from,
middle) && Reachable(middle, to) }` has two parts; `{ (a && b) || c }` has
one. A part may use the facts of the parts before it, as the right side of
`&&` may use its left side.

r[logic.prop.build.parts]
In `Name::Arm(witnesses) @ (p1, .., pn)` each `pi` proves the arm's `i`th
part for the witnesses, and `n` is the number of parts. `@ h` or `@ (h)`
with one proof gives the whole condition, whatever its number of parts.
Another number of proofs is P0264, which names the arm and its parts.

```
let r = Reachable::Via(m) @ (step, rest);     // two parts, two proofs
let s = Reachable::Via(m) @ (step);           // one proof: of the whole condition
let t = Reachable::Via(m) @ (step, rest, x);  // P0264: `Via` has 2 parts
```

r[logic.prop.match.parts]
In a match or a `let` on a proof, the proof pattern `Name::Arm(w..) @ (h1,
.., hn)` binds `hi` to a proof of the arm's `i`th part, where `n` is the
number of parts and each `hi` is a name or `_`. `@ h` binds the whole
condition as before ([logic.prop.match](05-logic.md)). Another number of
names is P0264.

```
match r {
    Reachable::Same @ eq => ..,               // eq: @(from === to)
    Reachable::Via(m) @ (step, rest) => ..,   // step: @transition(from, m), rest: @Reachable(m, to)
}
```

## Recursive propositions

r[logic.prop.decl.recursive]
A declared proposition `R` may refer to itself only in a part of an arm's
condition. Each such *self-reference* is the whole part, or the whole part
under a prefix of `forall |x: T, ..|` binders and right sides of `==>`
whose left sides do not mention `R`: `forall |x: Nat| x < n ==> R(x, m)`.
It is nowhere else: never under `!`, `||`, `<==>`, `exists` or the left
side of `==>`; never inside an argument of another proposition, a logic
fn, a comparison or `===`; never in a witness's type, in its own arguments
or in a type. A violation is P0239, which names the arm, the part and the
position.

```
prop Reachable(from: State, to: State) {
    Same => { from === to }
    Via(middle: State) => { transition(from, middle) && Reachable(middle, to) }   // allowed
}

prop Bad(n: Nat) {
    Flip => { Bad(n) ==> n === 0 }       // P0239: on the left of `==>`
}
```

r[logic.prop.decl.uniform]
Every self-reference passes the declaration's type parameters unchanged
and in order. Its value arguments may be any terms that do not mention
the proposition: `Reachable(middle, to)` passes `middle` for `from`. A
self-reference with other type arguments is P0239.

r[logic.prop.decl.mutual]
The declarations the arms of a proposition mention (in witness types and
conditions), and transitively the declarations theirs mention, include the
proposition only through its self-references. Mentioning covers
propositions, logic fns (signatures and bodies), types, logical constants
and implementations. A cycle, such as `Even` and `Odd` declared each in
terms of the other, is P0239 at each of its declarations.

## Induction

r[logic.fn.total.prop]
In [logic.fn.total](05-logic.md), a recursive call of a logic fn that
returns a proof is structural when its argument, at one proof parameter
that is the same for every recursive call, is a name bound by a proof
pattern on that parameter (`logic.prop.match.parts`) to a part that is a
self-reference, or that name applied to arguments when the part is under
`forall` or `==>`. A name bound to the whole condition (`@ h`) is not
structural, nor is a proof derived from a part. Any other recursive call
needs `#[decreases(e)]` over the fn's non-proof parameters, and a call
that is neither is P0312.

```
logic fn trans(a: State, b: State, c: State,
               ab: @Reachable(a, b), bc: @Reachable(b, c)) -> @Reachable(a, c) {
    match ab {
        Reachable::Same @ eq => { rewrite a => b using eq; bc }
        Reachable::Via(m) @ (step, rest) =>
            Reachable::Via(m) @ (step, trans(m, b, c, rest, bc)),   // structural: rest is a self-reference part
    }
}
```

## The core

r[core.decl.prop]
Each declared proposition with arms is an inductive declaration of the
logic in `D`, in `Prop`. Its parameters are the type parameters (and the
interfaces of their bounds, as for a generic logic fn), then the longest
prefix of its value parameters that every self-reference passes unchanged;
its remaining value parameters are indices. It has one constructor per arm,
named after the arm, whose arguments are the parameters, the indices as
the constructor's own variables, the witnesses, then one proof per part
(`logic.prop.decl.parts`) in order, and whose type is the proposition at
those parameters and indices:

```
inductive Reachable : State -> State -> Prop
  | Same : (from to : State) -> from = to -> Reachable from to
  | Via  : (from to : State) -> (middle : State) ->
           transition from middle -> Reachable middle to -> Reachable from to
```

The kernel admits it by Lean 4's rules for an inductive family: uniform
parameters, strict positivity, and index arguments of self-references
that do not mention the family. Its recursor `R.rec` eliminates only into
`Prop`: the motive is `(indices) -> R params indices -> Prop`, whatever
Lean would allow, with one minor premise per arm and one induction
hypothesis per self-reference part, and iota reduction as for
`core.decl.inductive`. The Lean kernel's recursor is used at universe 0
where it has a universe parameter. A `prop` with `;` stays the opaque
definition of `logic.prop.opaque`, and `prop P {}` is a family with no
constructors.
