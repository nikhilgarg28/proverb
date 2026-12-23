# 70. Proposed: declared propositions in the core (RFC 0070)

These rules are proposed by [RFC 0070](../design/rfcs/0070-inductive-propositions.md)
and are not in force until the owner accepts it. On acceptance the
`logic.*` rules move to chapter 5 beside `logic.prop.decl`, and
`core.decl.prop` to chapter 13 beside `core.decl.inductive`
([chapter 33](33-proposed-recursive-logical-types.md)). Decisions D1 to D5
of [inductive-propositions](../issues/inductive-propositions.md), and the
arms of `Or`, are written here with the options the owner chose. The revisions to existing rules are listed at the end.

## `p || q`

r[logic.prop.or]
`p || q` between propositions is the library proposition `Or(p, q)`, with
arms `Left => { p }` and `Right => { q }`. The two spellings are one
proposition, built and matched like any other. A `bool` operand `b` is the
proposition `b === true`; a `||` used as a `bool` value is the operation
on `bool` and has no arms. Where the right side is well formed only knowing
that the left is false (`logic.facts.flow`), the condition of `Right` is
`!p ==> q`. `||` associates to the left, so
`p || q || r` is `Or(Or(p, q), r)`. `_` reads the proposition as
`logic.hole.fact` says for `||`, in either spelling; it never matches a
proof of any other declared proposition.

```
logic fn either(p: Prop, q: Prop, r: Prop,
                h: @(p || q), hp: @(p ==> r), hq: @(q ==> r)) -> @r {
    match h {
        Or::Left @ a => hp(a),     // a: @p
        Or::Right @ b => hq(b),    // b: @q
    }
}

logic fn weaken(p: Prop, q: Prop, a: @p) -> @(p || q) { Or::Left @ a }
```

## The parts of an arm's condition

r[logic.prop.decl.parts]
The *parts* of an arm's condition are the operands of the chain of `&&`
that is the final expression of its block, read without regard to
associativity as in `logic.facts.flow`. A parenthesized operand is one
part, whatever it holds; a named operand `(h: c)` is the part `c`, and `h`
names its proof in the later parts. A comparison chain `0 <= i < n` is one
part. A condition that is not a chain of `&&` has one part, itself.
`Via(middle: State) => { transition(from, middle) && Reachable(middle, to) }`
has two parts; `{ (a && b) || c }` and `{ (a && b) }` have one. Each part is
checked knowing the parts before it (`logic.facts.flow`).

r[logic.prop.build.parts]
In `Name::Arm(witnesses) @ (p1, .., pn)` with two or more proofs, each `pi`
proves the arm's `i`th part for the witnesses and the proofs before it, and
`n` is the number of parts. `@ h` or `@ (h)`, with one proof, proves the
whole condition as `logic.prop.build` says. Two or more proofs for an arm
with another number of parts is P0293, which gives the arm's number of
parts and suggests `@ (..)` with that many proofs or `@ h`.

```
let r = Reachable::Via(m) @ (step, rest);     // two parts, two proofs
let s = Reachable::Via(m) @ (both);           // one proof: of the whole condition
let t = Reachable::Via(m) @ (step, rest, x);  // P0293: `Via` has 2 parts
```

r[logic.prop.match.parts]
In a match or a `let` on a proof, the proof pattern `Name::Arm(w..) @ (h1,
.., hn)` with two or more names binds each `hi` to a proof of the arm's
`i`th part, where `n` is the number of parts and each `hi` is a name or
`_`. `@ h` binds the whole condition, as `logic.prop.match` says; for an arm
with one part that is the part. Two or
more names for an arm with another number of parts is P0293.

```
match r {
    Reachable::Same @ eq => ..,               // eq: @(from === to)
    Reachable::Via(m) @ (step, rest) => ..,   // step: @transition(from, m), rest: @Reachable(m, to)
}
```

## Recursive propositions

r[logic.prop.decl.recursive]
A declared proposition `R` may refer to itself only in a part of an arm's
condition, written in the final expression of the arm's block. Each such
*self-reference* is the whole part, or the whole part under a prefix of
`forall |x: T, ..|` binders and right sides of `==>` whose left sides do
not mention `R`: `forall |x: Nat| x < n ==> R(x, m)`. It is nowhere else:
never under `!`, `||`, `<==>`, `exists`, `if` or `match`, or the left side
of `==>`; never inside a parenthesized part, an argument of another
proposition or of a logic fn, a comparison or `===`; never in a `let` of
the arm's block, a witness's type, its own arguments or a type. A
violation is P0239, which names the arm and the position and says how to
write it instead (another arm for `||`, a witness for `exists`, a part
for a witness).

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
and in order, and its value arguments do not mention the proposition. A
value parameter that some self-reference changes, or that follows one that
does, is an *index* (`core.decl.prop`); the type of an index mentions no
other index. A self-reference with other type arguments, or an index whose
type mentions another index, is P0239.

r[logic.prop.decl.mutual]
The declarations the arms of a proposition mention (in witness types and
conditions), and transitively the declarations theirs mention, include the
proposition only through its self-references. Mentioning covers
propositions, logic fns (signatures and bodies), types and logical
constants. A cycle, such as `Even` and `Odd` declared each in terms of the
other, is P0239 at each of its declarations. Mentioning another
proposition that does not mention this one is allowed.

## Induction

r[logic.fn.total.prop]
In [logic.fn.total](05-logic.md), a recursive call of a logic fn that
returns a proof is structural when its argument at one proof parameter,
the same for every recursive call, is a *smaller name*: a name bound by a
proof pattern to a part that is a self-reference
(`logic.prop.match.parts`; for an arm with one part, `@ h` names that part), where the pattern matches that parameter or another
smaller name; or such a name applied to arguments, when the part is under
`forall` or `==>`. A name bound to a whole condition of several parts is not a
smaller name, nor is a proof computed from one. A recursive call that is
neither structural nor measured by `#[decreases(e)]` over non-proof
parameters is P0312.

```
logic fn trans(a: State, b: State, c: State,
               ab: @Reachable(a, b), bc: @Reachable(b, c)) -> @Reachable(a, c) {
    match ab {
        Reachable::Same @ eq => { rewrite a => b by eq; bc }
        Reachable::Via(m) @ (step, rest) =>
            Reachable::Via(m) @ (step, trans(m, b, c, rest, bc)),   // structural: rest is a smaller name
    }
}
```

## The core

r[core.decl.prop]
Each declared proposition with arms, except `Or`, is an inductive
declaration of the logic in `D`, in `Prop`. `Or` is the prelude's
disjunction (`core.check.bound`), whose elimination rule a match on it uses. Its parameters are the type parameters (and the
interfaces of their bounds, as for a generic logic fn), then the value
parameters before the first index (`logic.prop.decl.uniform`); the rest
are indices. It has one constructor per arm, named after the arm, whose
arguments are the parameters, the indices as the constructor's own
variables, the witnesses, then one proof per part, each part's type under
the proofs of the parts before it; its type is the proposition at those
parameters and indices:

```
// `Reachable`, as the kernel holds it, written as Rust
Inductive {
    name: "Reachable",
    params: [],                          // passed unchanged by every self-reference
    indices: [from: State, to: State],   // new: may change in a self-reference
    sort: Prop,                          // new: until now always `Type`
    ctors: [
        Same { from, to, eq: @(from === to) },
        Via  { from, to, middle: State, step: @transition(from, middle), rest: @Reachable(middle, to) },
    ],                                   // each proves `Reachable(from, to)`
}
```

The kernel admits it by Lean 4's rules for an inductive family with no
nested or mutual occurrences: uniform parameters, strict positivity, and
index arguments of self-references that do not mention the family. A
self-reference in a negative position or a changed parameter is not
admitted. Its recursor, `Reachable::rec` below, eliminates only into
`Prop`, whatever Lean would allow: `goal` is a proposition about the
indices and the proof, with one argument per arm and one `ih` per self-reference part.
A term that applies it with a goal that is a type is not admitted. It
yields a proof, so it has no computation rule: any two proofs of one
proposition are the same. Where Lean's recursor has a universe parameter
the adapter fixes it at 0.

```
// The one way to use a proof of `Reachable`, generated by the kernel
logic fn Reachable::rec(
    goal: |from: State, to: State, h: @Reachable(from, to)| -> Prop,
    same: |from, to, eq: @(from === to)| -> @goal(from, to, Reachable::Same @ eq),
    via:  |from, to, middle, step: @transition(from, middle), rest: @Reachable(middle, to),
           ih: @goal(middle, to, rest)|            // `goal`, already proved for `rest`
          -> @goal(from, to, Reachable::Via(middle) @ (step, rest)),
    a: State, b: State, h: @Reachable(a, b),
) -> @goal(a, b, h)
```

A `prop` with `;` stays the
opaque definition of `logic.prop.opaque` (RFC 0063). `prop P {}` is a
family with no constructors; a proof of it eliminates to `False`.

## Existing rules this chapter would revise

These revisions are not in force. The rules named keep their accepted text
until the owner decides the RFC.

| Rule | Revision |
|---|---|
| `syntax.pattern` | `pattern = pattern1 ("@" (name \| "_" \| "(" list(name \| "_") ")"))?`. After a proposition's constructor, `@ (..)` with two or more names is a proof pattern with parts (`logic.prop.match.parts`); `@ (h)` is the one name `h`. |
| `ops.pat.bind` | "after which comes a name or `_`" becomes "after which comes a name, `_`, or names in parentheses (`logic.prop.match.parts`)". A constructor of a proposition before `@` always makes a proof pattern, so `Arm @ (a, b)` is never the binding `x @ (p \| q)`. |
| `logic.prop.build` | Adds: "With two or more proofs after `@`, they prove the arm's parts ([logic.prop.build.parts](70-proposed-inductive-propositions.md))." |
| `logic.prop.match` | Adds: "or, with a pattern with parts, a proof of each part ([logic.prop.match.parts](70-proposed-inductive-propositions.md))." |
| `logic.prop.match.proof` | The exception becomes: "the empty match on a proof of `False`, or of a declared proposition with no arms, which is `unreachable`". A match on a proof that produces a value, whether or not it is a witness, is P0232. |
| `logic.prop.exists` | The proposition is `prop Exists<T: Logical>(p: T -> Prop) { Witness(x: T) => { p(x) } }`, and `exists \|x: T\| P` is `Exists<T>(\|x: T\| P)`. |
| `logic.prop.forms` | `\|\|` refers to `logic.prop.or`. |
| `mod.prelude` | `Or` and `Exists`, declared in `std::logical`, join the table. |
| `core.check.bound` | `Or` (language item `or`) joins the bound declarations: std's declaration is the twin of the prelude's disjunction. "constructor names and their order must match" becomes "constructor names and their order must match, except that a proposition's arms are the prelude's constructors by position". Adds: "a proposition has the same parameters and, arm by arm, the same witnesses and condition;". |
| `logic.fn.total` | Adds a reference to `logic.fn.total.prop` for recursion on a proof. |
| `core.decl.inductive` | Adds: "A declared proposition with arms is admitted by [core.decl.prop](70-proposed-inductive-propositions.md)." |
| `core.syntax.decls` | "logic functions and logical types" becomes "logic functions, logical types and declared propositions". |
