# 39. Proposed: `matches!` in logic (RFC 0039)

**Every rule in this chapter is from
[RFC 0039](../design/rfcs/0039-logical-matches.md), which is a draft. None
is accepted or implemented.** When it is built, `logic.matches` moves to
chapter 5 after `logic.forms`, and `ops.match.named`, `builtin.syntax`
and `syntax.expr.builtin` are revised as given at the end of this chapter.

r[logic.matches]
`matches!(e, p)` is the proposition that the value of `e` has the shape
of the pattern `p`. `matches!(e, p if c)` is the proposition that it has
that shape and that `c` holds, `c` a proposition that may name `p`'s
bindings. It is a logical form: it is written only in logical code
(contracts, logic functions, `prove!`, quantifier bodies), where a
run-time place in `e` is read as its model (`logic.capture`), and `p` is
checked against the type of `e`'s model. Any pattern of `ops.pat.forms`
may be used: literals, constructors, `_`, `..`, ranges, alternatives,
`x @ q` and nested patterns, but not a reference pattern or a binding
mode, since logical values are not borrowed. Names bound by `p` are in
scope in `c` and nowhere else. `matches!(e, p if c)` means

```
match e { p => c, _ => false }       // with `true` for a missing `c`
```

as a logical `match` producing a `Prop` (`logic.match.refine`); an
alternative pattern's bindings follow `ops.pat.or`. A pattern that
cannot fail makes the form `c` (or `true`); it is not an error. Over a
known constructor the form reduces: `matches!(Some(v), Some(_))` is
`true`, so a hole whose goal is a `matches!` is closed once the
scrutinee's shape is known, for example by an arm's case fact
(`ops.match.facts`).

```
fn get(m: Option<u32>) -> u32 needs(@(matches!(m, Some(_)))) { .. }
logic fn small(n: Nat) -> Prop { matches!(n, 0..=9) }
logic fn bad(m: Option<Nat>) -> Prop { matches!(m, Some(x)) && x > 0 }   // reject: x is not bound here
fn f(m: Option<u32>) -> bool { matches!(m, Some(_)) }                   // reject: matches! is logical
```

## Revised rules

`ops.match.named`, revised: the paragraph on a `match` reads "In a `match`
whose scrutinee is a place `s`, the arm `h: p => e` binds `h` in `e`, and
in its guard, to a proof of a proposition about `s`. When `p` is made of
constructors, literals and bindings only, with no `_`, `..`, range or
alternatives, the proposition is `s === p`, with `p`'s bindings standing
for the parts of `s` they name. Otherwise it is `matches!(s, q if x1 ===
y1 && .. && xn === yn)`, where `q` is `p` with each of its bindings `yi`
renamed `xi`; with no bindings it is `matches!(s, p)`. The guard is not
part of it, and the arm gives no name to later arms. A name on an arm
whose pattern cannot fail (`_`, a binding), or on an arm of a `match`
whose scrutinee is not a place, is an error." The rest of the rule is
unchanged. So `h: Some(x)` proves `m === Some(x)`, `h: Some(_)` proves
`matches!(m, Some(_))`, `h: Line(a, _)` proves
`matches!(s, Line(b, _) if b === a)`, and `h: 0..=9` proves
`matches!(n, 0..=9)`. Names that differ only in the bound names of `q`
state the same proposition.

`builtin.syntax`, revised: `matches!(...)` joins the list of bare forms.

`syntax.expr.builtin`, revised: the table gains the row
"`matches!` | one expression, `,`, one pattern, then optionally `if` and
a proposition". The pattern is read as in a `match` arm
(`syntax.pattern`), and the optional `if` part as an arm's guard.
