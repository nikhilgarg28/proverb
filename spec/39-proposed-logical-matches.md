# 39. Proposed: `matches!` in logic (RFC 0039)

**Every rule in this chapter is from
[RFC 0039](../design/rfcs/0039-logical-matches.md), which the owner
accepted on 2026-12-09, including `ops.match.named.let`; the guard of a named arm awaits his word. None is implemented yet.** When it is built, `logic.matches` and
`logic.matches.use` move to chapter 5 after `logic.forms`,
`ops.matches` moves to chapter 6 after `ops.match.while-let`, and
`logic.match.refine`, `ops.match.named`, `ops.match.facts`,
`logic.prop.forms`, `logic.forms`, `builtin.syntax` and
`syntax.expr.builtin` are revised as given at the end of this chapter.

r[logic.matches]
`matches!(e, p)` is the proposition that the value of `e` has the shape
of the pattern `p`. `matches!(e, p if c)` is the proposition that it has
that shape and that `c` holds, `c` a proposition that may name `p`'s
bindings. In logical code (contracts, logic functions, `prove!`,
quantifier bodies) it is a proposition, and a run-time place in `e` is
read as its model (`logic.capture`). In run-time code it is a `bool`
(`ops.matches`). It is one built-in form with two readings, as a
comparison is a `bool` at run time and a proposition in logic.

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
```

r[logic.matches.use]
A proof of `matches!(e, p if c)` is used through what it means, the
logical `match`; there is no lemma or procedure of its own. Its
proposition evaluates as that match does, so where `e` is known to be a
constructor the proof is a proof of the arm it selects:

- In a match on `e` (logical, or run-time on a place), an arm whose
  pattern `p` excludes has the fact evaluate to `false`, and the arm is
  closed with `unreachable(_)` (`logic.unreachable`).
- In an arm that `p` selects, the fact evaluates to `c` with `p`'s
  bindings replaced by the arm's parts, so the arm knows `c` of them.

- From sameness to shape: where `m === Some(x)` is known, a hole whose
  goal is `matches!(m, Some(_))` is closed: the goal at `Some(x)`
  evaluates to `true` (`logic.hole`, revised below). Written out, the
  proof is `rewrite m => Some(x) using h;` followed by the hole.

The parts themselves are not taken out of a proof: as with any
proposition (`logic.prop.match.proof`), a value is had by matching the
value, not the proof. Both steps rely on `logic.match.refine`, revised
below, which lets the arms of a match on a run-time place see their facts
with the place replaced.

```
fn wrap(m: Option<u32>, x: u32) -> u32 needs(h: @(m === Some(x))) {
    get(m)                            // matches!(m, Some(_)) from h
}
fn get(m: Option<u32>) -> u32 needs(@(matches!(m, Some(_)))) {
    match m {
        Some(x) => x,
        None => unreachable(_),       // the fact evaluates to false here
    }
}
fn first(s: Shape, a: u32) -> u32 needs(@(matches!(s, Shape::Line(b, _) if b === a))) {
    match s {
        Shape::Line(x, _) => { prove!(x === a); x }   // the fact evaluates to x === a
        Shape::Dot => unreachable(_),
    }
}
```

r[ops.matches]
In run-time code, `matches!(e, p)` and `matches!(e, p if g)` are `bool`
expressions meaning `match e { p if g => true, _ => false }`, with `g` a
run-time `bool`. A place `e` is matched where it is and is not moved:
`p`'s bindings bind by shared reference, as in a `match` on `&e`, and are
in scope in `g` only. Any other `e` is evaluated once into a temporary
that is dropped after the test; a temporary that may not be dropped
(`types.class.discard`) is rejected. The patterns allowed are those of a
`match` arm. As a condition (`if`, `while`, `&&`, `||`, `assert!`) the
form makes known what its logical reading states
(`logic.facts.flow`): `matches!(e, p if G)` where it is true and its
negation where it is false, `G` being the proposition `g` states, as for
a named branch (`ops.match.named`). When `g` states no proposition (it
calls a run-time function, say), the true side knows `matches!(e, p)`
and the false side knows nothing. `if h: matches!(e, p) { .. }` names
that fact. Elsewhere, as a stored `bool`, it knows what a `match`
producing a `bool` knows.

```
fn f(m: Option<u32>) -> u32 {
    if h: matches!(m, Some(_)) { get(m)#(h) } else { 0 }
}
let small = matches!(n, 0..=9);   // a bool
```

## What each form makes known

This table gathers what `ops.match.facts`, `ops.match.named`,
`logic.matches.use` and the rules they cite put in scope; it adds no rule.
`s` is the scrutinee, a place, read as its model; "fact" is unnamed, `h`
is the name when the arm is written `h: p =>`. "Later" is every arm after
this one, and the code after the form where the table says so. A
scrutinee that is not a place gives facts about an unnamed value only, and
its arms cannot be named.

| Pattern or form | Arm's fact | `h:` proves | Later arms know |
|---|---|---|---|
| literal `3` | `s === 3` | `s === 3` | `s !== 3` |
| range `a..=b`, `a..b` | `matches!(s, a..=b)`, which is `a <= s && s <= b` (`s < b` for `..`) | `matches!(s, a..=b)` | its negation |
| binding `x` | `x`'s model `=== s` | error (cannot fail) | nothing: no later arm is reached |
| `_` | nothing | error (cannot fail) | nothing: no later arm is reached |
| variant `V(x, y)`, unit `V` | `s === V(x, y)` | `s === V(x, y)` | `!matches!(s, V(_, _))` |
| struct `P { a, b }` | `s === P { a, b }` | `s === P { a, b }` | `!matches!(s, P { a, b })` with the parts fresh |
| tuple `(x, 0)` | `s === (x, 0)` | `s === (x, 0)` | `!matches!(s, (_, 0))` |
| with `_` or `..` inside: `V(x, _)`, `P { a, .. }` | `matches!(s, V(y, _) if y === x)` | the same | `!matches!(s, V(_, _))` |
| `x @ p` | `p`'s fact, and `x`'s model `=== s` | `matches!(s, y @ q if y === x ..)` | as for `p` |
| alternatives `p \| q` | `matches!(s, p \| q)`, with ties for their shared names | the same | its negation |
| slice `[a, .., z]` | the length (`s.len() >= 2`), each named part `=== s[i]` (`ops.pat.slice`) | error: a slice's model is not structural | the length is not that (`s.len() < 2`) |
| through `&` or by-reference bindings | as the pattern without `&`; each binding's model is its part's | the same | the same |
| any arm `p if g` | the arm's fact, then `G` (what `g` states) | the arm's fact `&& G`; an error if `g` states nothing | `!matches!(s, p if G)` |
| arm closed by a known fact | an arm its pattern excludes, given a known `matches!` or `===` fact, has `false`: `unreachable(_)` | — | — |

| Form | First branch or body | `h` | Else, or after |
|---|---|---|---|
| `if let p = e { .. } else { .. }` | the arm `p`'s fact | `if h: let p = e`: the arm's proposition | `!matches!(e, p)`, unnamed |
| `if let` chain `let p = e && c` | `p`'s fact and `C` | `if h: let ..`: their conjunction | the first failed link's negation, the links before it holding (`ops.match.if-let`), unnamed |
| `let p = e else { b };` | after the `let`: the arm `p`'s fact | `h: let p = e else { b };`: the arm's proposition | in `b`: `!matches!(e, p)`, unnamed |
| `while let p = e { .. }` | each iteration: the arm `p`'s fact | `while h: let p = e`: the arm's proposition | after the loop, with `e` a place and no `break`: `!matches!(e, p)`, unnamed |
| `if c { .. }` (`c` a `bool`) | `C` | `if h: c`: `h: @C` | `!C`, also in every later branch of the chain |
| `if matches!(e, p if g)` | `matches!(e, p if G)` | `h: @matches!(e, p if G)` | its negation; nothing if `g` states no proposition |
| a known `h: @matches!(s, p)` used in `match s` | the arm `p` selects knows `p`'s guard of its parts; the arms it excludes have `false` | — | — |
| a known `s === V(x)` | a goal `matches!(s, q)` is taken at `V(x)` and evaluates (`logic.hole`) | — | — |

r[ops.match.named.let]
`if h: let p = e { a } else { b }`, `while h: let p = e { a }` and the
statement `h: let p = e else { b };` name the fact of the `let`:
`h` is a proof of the proposition the arm `h: p =>` of a `match` on `e`
would prove, in `a` (for `let .. else`, in the rest of the block). In a
chain, `if h: let p = e && c`, `h` proves the conjunction of the links'
propositions, each `let` link's as above and each test's `C`. The `else`
of `if` and the block `b` know no name; their facts stay unnamed. The
rules on what can be named follow `ops.match.named`: `e` must be a place,
and `p` must be able to fail.

```
if h: let Some(x) = m { get(m, x)#(h) } else { 0 }       // h: @(m === Some(x))
while h: let Some(_) = cur { step(cur)#(h); }           // h: @matches!(cur, Some(_))
h: let Some(x) = m else { return 0; };                  // h: @(m === Some(x)) from here on
match m { h: Some(x) if x > 0 => pos(x)#(h), _ => 0 }  // h: @(m === Some(x) && x > 0)
```

## Revised rules

`logic.hole`, revised: the first of its three steps reads "a fact already
known at that point, up to evaluation, where the goal may first be taken
at `v` in place of `x` for each known fact `x === v` whose `x` is a
variable or a place's model and whose `v` has no variable or is a
constructor applied to terms". So a known `m === Some(x)` closes
`matches!(m, Some(_))`, and `n === 3` closes `n < 5`. Nothing else is
rewritten: `logic.eq.use` and `logic.hole.narrow` hold for every other
equality, and an explicit `rewrite` remains the way to ask for more.

`logic.match.refine`, revised: its last sentence reads "A scrutinee that
is not a variable is not replaced anywhere; the arm is given the fact
that it equals the pattern. In a `match` on a run-time place `s`, each
fact in scope that names `s`'s model is also known in an arm with that
model replaced by the arm's pattern." The facts are not changed, only
added to.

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
with no bindings it is `matches!(s, q)`. With a guard, `h: p if g =>`,
`h` proves that proposition `&& G`, `G` being what `g` states of the
arm's bindings, as for a named branch; a guard that states no
proposition (it calls a run-time function, say) makes the name an error,
since `h` would claim less than the arm knows. The arm gives no name to
later arms. A name on an arm whose pattern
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
which reads its places without moving them, at run time as in logic.

`builtin.syntax`, revised: `matches!(...)` joins the list of bare forms.

`syntax.expr.if` and `syntax.stmt`, revised: a
`let` condition of `if` or `while`, and a `let .. else` statement, may be
preceded by `name :` (`ops.match.named.let`).

`syntax.expr.builtin`, revised: the table gains the row
"`matches!` | one expression, `,`, one pattern, then optionally `if` and
a guard (a proposition in logic, a `bool` at run time)". The pattern is read as in a `match` arm
(`syntax.pattern`), never as an expression, so `0 | 255` and `0..=9` are
patterns there. The `if` part is read as an arm's guard, after every
alternative.
