# RFC 0039: `matches!` in logic, and named arms of any shape

- **Status:** draft
- **Issue:** issues/logical-matches.md
- **Supersedes:** none

## Summary

Adds the logical form `matches!(e, p)`, and `matches!(e, p if c)`: the
proposition that `e`'s value has the shape of pattern `p` (and that `c`
holds of `p`'s bindings). It means the logical
`match e { p => c, _ => false }`, so it needs nothing new in the kernel.
It is the fact a named arm states when its pattern has a part it does not
name: `h: Some(_) =>` proves `matches!(m, Some(_))`. That lifts two
limits of RFC 0029: a named arm may now hold `_` or `..`, and may be a
range or have alternatives (today P0244). A named arm whose pattern names
every part keeps its equality, now written `s === p` (sameness) rather
than `s == p` (the type's equivalence, `logic.eq.equiv`), since sameness
is what a case gives.

The owner suggested a logical `matches!` on 2026-12-09, after the first
build of named arms supported only patterns that name every part.
Accepting this RFC authorizes the proposed chapter 39, its 12 package
examples, and the change of one RFC 0029 example
(`litmus-packages/match-forms/named-arm.accept.json`, `==` to `===`).
Nothing has run. Two examples do not parse yet and are marked
`unparsed`. The others parse, because the parser today reads
`matches!(m, Some(_))` as a form whose arguments are expressions.

## Motivation

A caller often knows only a value's shape:

```
fn unwrap_known(m: Option<u32>) -> u32 needs(@(matches!(m, Some(_)))) { .. }

fn f(m: Option<u32>) -> u32 {
    match m {
        h: Some(_) => unwrap_known(m)#(h),
        None => 0,
    }
}
```

Without `matches!`, the requirement must be written as
`exists |x: Nat| m === Some(x)`, or with a logic fn per enum
(`is_some`), and the arm must name a payload it does not use. A range
arm, `h: 0..=9 =>`, cannot be named at all today, though
`matches!(n, 0..=9)` says exactly what it knows.

## Design

```
logic fn small(n: Nat) -> Prop { matches!(n, 0..=9) }
fn long(s: Shape) -> u32 needs(@(matches!(s, Shape::Line(a, b) if a < b))) { .. }

match s {
    h: Shape::Line(a, _) => first(s, a)#(h),   // h: @matches!(s, Shape::Line(b, _) if b === a)
    g: Shape::Dot => 0,                       // g: @(s === Shape::Dot)
}
match n { h: 0..=9 => digit(n)#(h), _ => 10 } // h: @matches!(n, 0..=9)
```

- **The form** (`logic.matches`). `e` is a logical term; a run-time
  place in it is read as its model. `p` is any pattern of
  `ops.pat.forms` over `e`'s model type, without reference patterns or
  binding modes. `p`'s names are in scope only in `c`. The meaning is
  the logical match `match e { p => c, _ => false }`. Over a known
  constructor it reduces, so a case fact closes a `matches!` goal. A
  pattern that cannot fail is not an error: the form is then `c`.
- **Logic only.** In run-time code `matches!` is an error that suggests
  `if let` or `match`. Rust's run-time `matches!` macro is left to a
  later RFC (M3).
- **Named arms** (`ops.match.named`, revised). A pattern of constructors,
  literals and bindings proves `s === p`. Any other pattern that can fail
  proves `matches!(s, q if x1 === y1 && ..)`, with `q` being `p` with its
  bindings renamed, so each of the arm's names is tied to its part. This
  is `matches!(s, p)` when `p` binds nothing. Names on arms that cannot
  fail, and on matches of values that are not places, stay errors.
- **Grammar** (`syntax.expr.builtin`). `matches!(expr, pattern)`, and
  optionally `if expr` after the pattern, read as an arm's pattern and
  guard.

### Core and elaboration

There is no new Core term. Elaboration writes `matches!` as the logical
match above, on the model's inductive (RFC 0031; for run-time structs and
enums, the `T.model` inductive that elaboration emits). The kernel
reduces it by the recursor. A named arm's fact is a hole after the arm's
bindings, filled by the search. With `matches!`, the search reduces the
goal after rewriting the scrutinee by the arm's case fact.

## Rules

| Rule | Examples |
|---|---|
| `logic.matches` | `litmus-packages/logical-matches/is-some.accept.json`, `litmus-packages/logical-matches/is-some-unknown.reject.json`, `litmus-packages/logical-matches/guard.accept.json`, `litmus-packages/logical-matches/binding-escapes.reject.json`, `litmus-packages/logical-matches/runtime-use.reject.json`, `litmus-packages/logical-matches/ranges-alternatives.accept.json` |
| `ops.match.named` | `litmus-packages/logical-matches/named-wildcard.accept.json`, `litmus-packages/logical-matches/named-partial.accept.json`, `litmus-packages/logical-matches/named-range.accept.json`, `litmus-packages/logical-matches/named-alternatives.accept.json`, `litmus-packages/logical-matches/named-full-same.accept.json`, `litmus-packages/logical-matches/named-catch-all.reject.json`, `litmus-packages/match-forms/named-arm.accept.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `ops.match.named` | A fully named pattern proves `s === p` (was `s == p`); any other pattern that can fail, ranges and alternatives included, proves a `matches!`. Text in chapter 39. |
| `builtin.syntax` | `matches!` joins the bare forms. |
| `syntax.expr.builtin` | Row for `matches!`: an expression, a pattern, an optional guard. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `p` is checked against `e`'s model type; the form has type `Prop`. Exhaustiveness is not checked (the form has its own `_` arm). |
| Contracts, logic and proofs | A new proposition form, defined by a logical match. No new axiom. |
| Ownership and permissions | None: nothing is evaluated or borrowed. |
| Erasure and runtime behavior | None: logical code is erased. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | P0244 loses its range and alternatives cases. `matches!` in run-time code gets a new error. A binding of `p` used outside `c` is the existing "`x` is not bound here". |
| Trust model and Lean model | No trust change. The Lean grammar and check models gain the form, and the elaboration model lowers it to a match. |

## Alternatives

- **Existentials** (`exists |x| m === Some(x)`): no new form, but they
  are verbose. Every `_` needs a binder and its type, and goals need a
  witness instead of a reduction.
- **Per-enum logic fns** (`is_some`): written by hand or derived, one
  per variant. They cover no nested or range shapes.
- **Named arms prove `matches!(s, p)` only**, with bindings not tied:
  simpler, but `h: Line(a, _)` would not say what `a` is.
- **Keep `s == p` for fully named arms**: matches the RFC 0029 text, but
  `==` is the type's equivalence (`logic.eq.equiv`). A case gives
  sameness, and turning sameness into equivalence needs a lemma for each
  type.
- **Also a run-time `matches!`** returning `bool`, as in Rust: cheap,
  since it lowers to `match`, but it is a separate question (M3).

## Prior art

- Rust's `matches!(e, p if c)` macro (run time, `bool`), whose spelling
  and guard this form follows.
- Lean's `match` producing `Prop`, and decidable `Option.isSome`;
  Dafny's datatype discriminators `m.Some?`; F*'s `Some? m`.
  Discriminators test one constructor; patterns also cover nested shapes
  and literals.

## Unresolved questions

Decisions M1 to M4 are on
[logical-matches](../../issues/logical-matches.md), each with a
recommendation, and all await the owner. They block the build.

Implementation sequence, in one build PR after acceptance:

1. Parser: `matches!` takes an expression, a pattern and an optional
   guard; Lean grammar model; `cargo xtask lean-compare parse`.
2. Type checking: the pattern against the model type, bindings scoped to
   the guard, the run-time error, and the named-arm fact; Lean check
   reference; `lean-compare types`.
3. Elaboration: the logical match, and the named arm's fact as a hole;
   search reduces `matches!` goals. The examples run as source-run tests
   as each stage lands.
