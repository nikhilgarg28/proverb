# 39. Proposed: `matches!` in logic (RFC 0039)

**Every rule in this chapter is from
[RFC 0039](../design/rfcs/0039-logical-matches.md), which is proposed. None
is accepted or implemented.** When it is built, `logic.matches` moves to
chapter 5 after `logic.forms`, and `ops.match.named`, `ops.match.facts`,
`logic.prop.forms`, `logic.forms`, `builtin.syntax` and
`syntax.expr.builtin` are revised as given at the end of this chapter.

r[logic.matches]
`matches!(e, p)` is the proposition that the value of `e` has the shape
of the pattern `p`. `matches!(e, p if c)` is the proposition that it has
that shape and that `c` holds, `c` a proposition that may name `p`'s
bindings. It is a logical form: it is written only in logical code
(contracts, logic functions, `prove!`, quantifier bodies), where a
run-time place in `e` is read as its model (`logic.capture`). Elsewhere
it is an error that suggests `if let` or `match`.

`p` is checked against the type of `e`'s model. It may use literals,
constructors of logical and structural types (`types.logical.model.structural`),
tuples, `_`, `..` in a constructor or tuple, ranges, alternatives, and
`x @ q`, nested freely. An integer literal is a `Nat` or `Int` at that
type; a `char` literal is its code point, a `Nat`. Slice patterns,
reference patterns, binding modes (`ref`, `mut`), proof patterns
(`V(..) @ h`) and string literals are errors. Names bound by `p` are
fresh: they are in scope in `c` and nowhere else, and they hide outer
names of the same spelling there. Alternatives bind the same names
(`ops.pat.or`), and the guard covers every alternative, as in a `match`
arm. A pattern that cannot fail is an error, as in `if let`
(`ops.pat.refutable`): `matches!(x, k)` with `k` a new name says nothing.

`matches!(e, p if c)` means the logical `match e { p => c, _ => false }`
(`true` for a missing `c`), alternatives tried left to right. A literal or
range part over `Nat` or `Int` means the comparison it states: `e === 3`,
`0 <= e && e <= 9`. A constructor part means the recursor of the type's
inductive (RFC 0031; for a struct or enum, its model's inductive). Over a
known constructor the form evaluates: `matches!(Some(v), Some(_))` is
`true`.

```
fn get(m: Option<u32>) -> u32 needs(@(matches!(m, Some(_)))) { .. }
logic fn small(n: Nat) -> Prop { matches!(n, 0..=9) }
logic fn bad(m: Option<Nat>) -> Prop { matches!(m, Some(x)) && x > 0 }   // reject: x is not in scope
fn f(m: Option<u32>) -> bool { matches!(m, Some(_)) }                   // reject: matches! is logical
```

## Revised rules

`ops.match.named`, revised: the paragraph on a `match` reads "In a `match`
whose scrutinee is a place `s`, whose type is a scalar or has a structural
model, the arm `h: p => e` binds `h` in `e`, and in its guard, to a proof
of the arm's proposition. The arm's proposition is computed from `p` with
its reference patterns and binding modes removed. When that pattern is
made of constructors, literals and bindings only, with no `_`, `..`, `@`,
range or alternatives, the proposition is `s === p`, with `p`'s bindings
standing for the parts of `s` they name. Otherwise it is
`matches!(s, q if x1 === y1 && .. && xn === yn)`, where `q` is the
pattern with each of its bindings `yi` renamed to a fresh `xi` (in
`yi @ r`, too), the conjuncts in the order the bindings are written;
with no bindings it is `matches!(s, q)`. The guard is not part of it, and
the arm gives no name to later arms. A name on an arm whose pattern
cannot fail (`_`, a binding), or on an arm of a `match` whose scrutinee
is not a place or has a model that is not structural, is an error." The
rest of the rule is unchanged. So `h: Some(x)` proves `m === Some(x)`,
`h: Some(_)` proves `matches!(m, Some(_))`, `h: Line(a, _)` proves
`matches!(s, Line(b, _) if b === a)`, and `h: 0..=9` proves
`matches!(n, 0..=9)`. Two propositions that differ only in the names
bound inside a `matches!` are the same proposition; nothing else is
identified, so `matches!(s, Line(_, _))` must be proved from the arm's
fact, not assumed equal to it. P0244's note reads "`h: p =>` names a
proof that the scrutinee has the shape `p`, which needs a place".

`ops.match.facts`, revised: an arm, named or not, knows its proposition
as a fact (with no name), and its guard's fact after the guard. So
`Some(_) => get(m)` proves `matches!(m, Some(_))` from the fact, and a
hole whose goal is that proposition is closed by it.

`logic.prop.forms`, revised: the list gains `matches!(e, p)`.

`logic.forms`, revised: the list of built-in forms gains `matches!(e, p)`,
which reads its places without moving them.

`builtin.syntax`, revised: `matches!(...)` joins the list of bare forms.

`syntax.expr.builtin`, revised: the table gains the row
"`matches!` | one expression, `,`, one pattern, then optionally `if` and
a proposition". The pattern is read as in a `match` arm
(`syntax.pattern`), never as an expression, so `0 | 255` and `0..=9` are
patterns there. The `if` part is read as an arm's guard, after every
alternative.
