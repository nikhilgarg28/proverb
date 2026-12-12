# RFC 0039: `matches!` in logic, and named arms of any shape

- **Status:** accepted
- **Issue:** issues/logical-matches.md
- **Supersedes:** none

## Summary

Adds the logical form `matches!(e, p)`, and `matches!(e, p if c)`: the
proposition that `e`'s value has the shape of pattern `p` (and that `c`
holds of `p`'s bindings). In run-time code the same form is a `bool`,
as Rust's `matches!` is, and as a condition it makes the proposition
known. In logic it means the logical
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
A proof of `matches!` is used through that meaning: in a match on `e`,
the arms its pattern excludes are closed with `unreachable(_)`, and the
arm it selects knows the guard of its parts (`logic.matches.use`, with
`logic.match.refine` revised so that arms of a match on a run-time place
see their facts refined).

Accepting this RFC authorizes the proposed chapter 39, its 24 package
examples, and the change of one RFC 0029 example
(`litmus-packages/match-forms/named-arm.accept.json`, `==` to `===`, an
expectation change). Nothing has run. Four examples do not parse yet and are marked
`unparsed`. The others parse today only because the parser reads
`matches!`'s arguments as expressions (`0 | 255` as bit-or, `Some(_)` as
a call with a hole); the build reads a pattern and a guard instead, and
until then name resolution rejects `matches!` as an unknown form.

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
  place in it is read as its model. `p` is a pattern over `e`'s model
  type: literals (a `char` is its code point), constructors of logical
  and structural types, tuples, `_`, `..`, ranges, alternatives and
  `x @ q`. Slice, reference, proof and string-literal patterns and
  binding modes are errors. `p`'s names are fresh, and in scope only in
  `c`. The meaning is the logical match `match e { p => c, _ => false }`,
  alternatives left to right. Literal and range parts over `Nat`/`Int`
  are comparisons; constructor parts use the type's recursor. A pattern
  that cannot fail is an error, as in `if let`.
- **Two readings of one form** (`ops.matches`). In run-time code
  `matches!(e, p if g)` is a `bool`, `match e { p if g => true, _ => false }`.
  A place is matched where it is, not moved; bindings are shared
  references, in scope in `g` only. A value is evaluated into a temporary,
  dropped after. As a condition it makes the logical reading known:
  `if h: matches!(m, Some(_)) { get(m)#(h) }`. This is the relation a
  comparison has between its `bool` and its proposition. There is no
  macro facility (`builtin.syntax`); both readings are the one built-in
  form, chosen by where it is written.
- **Using a proof** (`logic.matches.use`). A proof means its match, so
  under a known constructor it evaluates. In a match on `e`, an excluded
  arm has the fact evaluate to `false` (closed by `unreachable(_)`), and
  the selected arm knows `c` of its parts (`prove!(x === a)`). No new
  lemma, procedure or kernel rule: holes already work up to evaluation
  (`logic.hole`). Parts are not extracted from the proof; a value is had
  by matching the value (`logic.prop.match.proof`). For a run-time place
  this needs the arms to see their facts with the place replaced by the
  pattern: `logic.match.refine` is revised to add those refined facts.
- **From sameness to shape** (M7). A known `m === Some(x)` gives
  `matches!(m, Some(_))`: a hole takes the goal at `Some(x)`, where it
  evaluates to `true`. `logic.hole` is revised to allow exactly this,
  replacing a variable or place model by a closed or constructor-headed
  term that a known `===` fact gives it; the search already does this for
  closed terms (`rewrite` in `elab/src/from_typed/search.rs`), and the
  build extends it to constructor-headed ones. Written out, the proof is
  `rewrite m => Some(x) using h;`. A `==` fact on an enum is the user's
  `PartialEquiv` and is not used.
- **Named arms** (`ops.match.named`, revised). Reference patterns and
  binding modes are removed first. A pattern of constructors, literals
  and bindings proves `s === p`. Any other pattern that can fail (with
  `_`, `..`, `@`, a range or alternatives) proves
  `matches!(s, q if x1 === y1 && ..)`, with `q` being `p` with its
  bindings renamed to fresh names, the conjuncts in binding order, so
  each of the arm's names is tied to its part. This is `matches!(s, p)`
  when `p` binds nothing. Propositions are identified only up to the
  names bound inside `matches!`. Names on arms that cannot fail, on
  matches of values that are not places, and on scrutinees whose model
  is not structural (a user `impl Model`, `Vec`'s `Seq`) stay errors.
- **Guards** (M9). `h: p if g =>` proves the arm's proposition `&& G`.
  A guard that states no proposition (a run-time call) makes the name an
  error, since `h` would claim less than the arm knows; such an arm can
  name the condition inside its body with `if h: ..`.
- **Named `let` forms** (`ops.match.named.let`, M8). `if h: let p = e`,
  `while h: let p = e` and the statement `h: let p = e else { .. };`
  name the `let`'s fact; the name goes before the condition, as in
  `if h: c`. The name cannot go before the pattern (`let h: p = e`),
  which is `let x: Type = e`. In a chain `h` proves the conjunction of the
  links. Else branches stay unnamed.
- **Every arm knows its proposition** (`ops.match.facts`, revised), named
  or not, as an unnamed fact. So `Some(_) => get(m)` meets
  `needs(@(matches!(m, Some(_))))` from the fact, with no rewriting.
- **Grammar** (`syntax.expr.builtin`). `matches!(expr, pattern)`, and
  optionally `if expr` after the pattern, read as an arm's pattern and
  guard.

### Core and elaboration

There is no new Core term. Elaboration writes `matches!` as the logical
match above: comparisons for literal and range parts, the recursor of the
model's inductive for constructors (RFC 0031; for run-time structs and
enums, the `T.model` inductive that elaboration emits). An arm's
proposition is a fact after the arm's bindings, its proof a hole. The
search closes that hole by the arm's case fact: the case fact makes the
scrutinee's model a constructor application, and the proposition then
evaluates to `true` (or to the ties, which hold by reflexivity). This is
the existing "facts, then compute" step of the search, applied in the
arm, not a rewrite of the goal (`logic.eq.use`). A goal written by the
user is closed when it is exactly a known fact, up to bound names.

## Rules

| Rule | Examples |
|---|---|
| `ops.matches` | `litmus-packages/logical-matches/runtime-bool.accept.json`, `litmus-packages/logical-matches/runtime-if-fact.accept.json`, `litmus-packages/logical-matches/runtime-else-negation.reject.json`, `litmus-packages/logical-matches/runtime-linear-temp.reject.json` |
| `ops.match.named.let` | `litmus-packages/logical-matches/named-if-let.accept.json`, `litmus-packages/logical-matches/named-while-let.accept.json`, `litmus-packages/logical-matches/named-let-else.accept.json`, `litmus-packages/logical-matches/named-let-value.reject.json` |
| `logic.matches.use` | `litmus-packages/logical-matches/from-sameness.accept.json`, `litmus-packages/logical-matches/from-sameness-explicit.accept.json`, `litmus-packages/logical-matches/from-equivalence.reject.json`, `litmus-packages/logical-matches/use-dead-arm.accept.json`, `litmus-packages/logical-matches/use-ties.accept.json`, `litmus-packages/logical-matches/use-no-extraction.reject.json` |
| `logic.matches` | `litmus-packages/logical-matches/cannot-fail.reject.json`, `litmus-packages/logical-matches/alternatives-different-names.reject.json`, `litmus-packages/logical-matches/slice-pattern.reject.json`, `litmus-packages/logical-matches/is-some.accept.json`, `litmus-packages/logical-matches/is-some-unknown.reject.json`, `litmus-packages/logical-matches/guard.accept.json`, `litmus-packages/logical-matches/binding-escapes.reject.json`, `litmus-packages/logical-matches/ranges-alternatives.accept.json` |
| `ops.match.named` | `litmus-packages/logical-matches/named-wildcard.accept.json`, `litmus-packages/logical-matches/named-partial.accept.json`, `litmus-packages/logical-matches/named-range.accept.json`, `litmus-packages/logical-matches/named-alternatives.accept.json`, `litmus-packages/logical-matches/named-full-same.accept.json`, `litmus-packages/logical-matches/named-partial-other-part.reject.json`, `litmus-packages/logical-matches/named-guard.accept.json`, `litmus-packages/logical-matches/named-guard-opaque.reject.json`, `litmus-packages/match-forms/named-catch-all.reject.json`, `litmus-packages/match-forms/named-arm.accept.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `ops.match.named` | A fully named pattern proves `s === p` (was `s == p`); any other pattern that can fail, ranges and alternatives included, proves a `matches!` with each name tied; scrutinees need a structural model. Text in chapter 39. |
| `ops.match.facts` | Every arm knows its proposition as an unnamed fact. |
| `syntax.expr.if`, `syntax.stmt` | A `let` condition or `let .. else` may be preceded by `name :`. |
| `logic.hole` | A known `x === v`, `v` closed or constructor-headed, lets the goal be taken at `v` before evaluation. |
| `logic.match.refine` | In a match on a run-time place, facts naming its model are also known with the model replaced by the arm's pattern. |
| `logic.prop.forms`, `logic.forms` | Both lists gain `matches!`. |
| `builtin.syntax` | `matches!` joins the bare forms. |
| `syntax.expr.builtin` | Row for `matches!`: an expression, a pattern, an optional guard. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `p` is checked against `e`'s model type; the form has type `Prop`. Exhaustiveness is not checked (the form has its own `_` arm). |
| Contracts, logic and proofs | A new proposition form, defined by a logical match. No new axiom. |
| Ownership and permissions | In logic none. At run time a place is matched in place and its bindings are shared borrows that end with the guard; a value goes to a temporary dropped after the test, and a `!Discard` one is rejected. |
| Erasure and runtime behavior | The run-time reading lowers to the `match` it means; the logical reading is erased. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | P0244 loses its range and alternatives cases, gains one for a scrutinee whose model is not structural, and its note changes. A pattern that cannot fail, and a slice, reference or proof pattern in `matches!` get errors. A binding of `p` used outside `c` is the existing "nothing named `x` is in scope". |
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
  on an enum or struct `==` is the type's own `PartialEquiv`
  (`logic.eq.equiv`), which the user defines and need not be reflexive in
  any checked way. A case gives sameness. On integers and `Bool` the two
  are already the same.
- **Logic only, run-time `matches!` later** (M3 (a)): a smaller RFC, but
  the two readings would be designed apart, and `if matches!(..)` would
  not give its fact meanwhile.
- **A lemma library for `matches!`** (`matches_some_get` and the like) in
  place of evaluation: lemmas per type, where evaluation needs none.
- **Extracting parts from the proof** (a projection `h.0`): contradicts
  `logic.prop.match.proof` (proofs carry no witnesses); match the value.

## Prior art

- Rust's `matches!(e, p if c)` macro (run time, `bool`), whose spelling
  and guard this form follows.
- Lean's `match` producing `Prop`, and decidable `Option.isSome`;
  Dafny's datatype discriminators `m.Some?`; F*'s `Some? m`.
  Discriminators test one constructor; patterns also cover nested shapes
  and literals.

## Unresolved questions

Decisions M1 to M7 are decided: the owner took (a) for M1 on 2026-12-09
and accepted the proposed rules, with every recommendation (M3 (b), the
others (a)), the same day. He then asked for named `let` forms and
guards in named arms: M8 (spelling) is decided, (a); M9 (guards) follows his suggestion and awaits his word on its one addition, the error for a guard that states nothing
([logical-matches](../../issues/logical-matches.md)). M9 blocks its part of the build.

Implementation sequence, in one build PR after acceptance:

1. Parser: `matches!` takes an expression, a pattern and an optional
   guard; Lean grammar model; `cargo xtask lean-compare parse`.
2. Type checking: the pattern against the model type, bindings scoped to
   the guard, the run-time error, and the named-arm fact; Lean check
   reference; `lean-compare types`.
3. Elaboration: the logical match, and the named arm's fact as a hole;
   search reduces `matches!` goals. The examples run as source-run tests
   as each stage lands.
