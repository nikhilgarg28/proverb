# RFC 0029: Patterns and matching

- **Status:** proposed
- **Issue:** issues/match-forms.md
- **Supersedes:** none

## Summary

The specification already covers part of matching:

- how a `match` moves and borrows (`values.match.*`);
- how an arm refines a logical scrutinee (`logic.match.refine`);
- how a proof is taken apart (`logic.prop.match`).

It does not say which patterns exist, in which order arms are tried, that
a `match` must be exhaustive, or what an arm knows about the arms before
it. This RFC states those rules, as chapter 31's `ops.pat.*` and
`ops.match.*`. It also adds the match forms the owner put in the
end-to-end subset:

- or-patterns;
- range patterns;
- slice patterns, and `..` in tuples;
- constant patterns;
- `if let`, `let .. else` and `while let`, with let chains
  (`if let Some(x) = m && x > 0`);
- Rust's binding of a tested value, `n @ 13..=19` and `rest @ ..`, told
  from the proof pattern `Arm(w) @ h` by what stands before `@`.

It revises `logic.match.refine` so that the forms it cannot replace into
get facts instead. The owner decided M1 to M10 on 2026-12-09, with let
chains in the subset (M4 b), and `n @ pattern` as Rust spells it, which
closes [match-binding-spelling](../../issues/match-binding-spelling.md).

Accepting this RFC authorizes chapter 31's rules and the 36 package
examples under `litmus-packages/match-forms/`. Nothing here has run:

- 22 of the examples use syntax the parser does not read yet and are
  marked `unparsed`;
- the other 14 parse today, but no stage checks their verdicts.

The core needs no new form. Elaboration compiles every `match`,
`if let`, `let .. else` and `while let` with one match compiler. The
compiler produces the core's `case` on variants and its tests on integers
and lengths. It also carries each test's fact into its arm.

## Motivation

```
fn classify(v: &[u32], age: u32) -> u32 {
    let [first, .., last] = v else { return 0; };      // v.len() >= 2 below
    match age {
        0..=12 => *first,
        13..20 => *last,                               // 13 <= age && age < 20
        20 | 21 => *first + *last,
        _ => 10 / age,                                 // age != 0: arm 0..=12 did not match
    }
}
```

Each of these forms is ordinary in Rust. In Proverb each arm also states
a fact that a proof can use. The last arm divides by `age` with no test,
because the first arm took zero. So the order of arms, and what the
earlier arms tell a later one, belong to the language, not to the
compiler.

## Design

### Patterns

- **`ops.pat.forms`** lists the patterns. These are new against today's
  parser:
  - `..` inside a tuple or a tuple-struct pattern;
  - slice patterns;
  - ranges;
  - `|`.

  A second `..` in one tuple or slice is the parser's error once it reads
  these forms. Until then, its example is held as `unparsed`.
- **`ops.pat.const`.** A single name is a constant pattern when it
  resolves to a constant (integer, `char`, `bool`, `&str`) or to a unit
  variant. Any other single name binds (M8). A const generic parameter is
  excluded: with it, exhaustiveness and reachability would depend on a
  value that is not known.
- **`ops.pat.modes`.** A scrutinee of reference type is matched in that
  reference's mode (M6). This extends `values.match.modes`, which already
  keys a match's mode to `&e` and `&mut e`, to a value whose type is
  already a reference. Without it, a slice can only be matched through
  `&*v`.
- **`ops.pat.linear`** spells out what `types.class.discard` already
  implies. A by-value pattern cannot drop a linear part under `_` or `..`.
- **`ops.pat.refutable`** separates two kinds of position:
  - positions that need a pattern every value matches: `let` without
    `else`, parameters, `for`, and closure parameters;
  - positions that test: `match`, `if let`, `while let` and
    `let .. else`.

  An irrefutable pattern in a testing form is an error (M10), because its
  other path cannot run.
- **`ops.pat.or`.** Alternatives must bind the same names with the same
  types. The bindings come from the leftmost alternative that matches. The
  arm knows the disjunction of the alternatives.
- **`ops.pat.range`** gives five forms on integers and `char` (M2). Their
  ends are literals or constants. The arm's facts are the comparisons with
  the ends. An empty range is an error, because it is always a mistake.
  For `char`, a range wholly inside the surrogates is also empty.
- **`ops.pat.slice`**, on arrays and slices:
  - the arm knows the length the pattern requires;
  - it knows that each written part is the element at its index;
  - it knows nothing about the parts under `..`;
  - `..` binds nothing, unless written `rest @ ..` (M1).
- **`ops.pat.bind`.** `x @ p` binds the whole value `p` matched, as in
  Rust, with `p`'s facts. A new name before `@` makes this form; a
  constructor of a proposition makes the proof pattern. Only `x @ y` with
  two new names could be either, and it is an error.

### Matching

- **`ops.match.order`.** The scrutinee is evaluated once. The first arm
  that matches wins. Its guard is evaluated after its pattern matches.
  The guard may read the bindings and the scrutinee, but it may not change
  or move them. This keeps the facts of later arms true: a guard that set
  `n` to zero would otherwise make "an earlier arm took zero" false.
- **`ops.match.exhaustive`** is checked from the patterns alone (M9).
  - An arm with a guard covers nothing, and facts are not used. This keeps
    the check decidable and fast, and its error can name an uncovered
    value.
  - `usize` and `isize` are covered only by an open end or a catch-all
    (M7), because their size depends on the target.
  - `char` is covered without the surrogates.
  - An empty `match` covers a type with no values.
- **`ops.match.unreachable`** (M3). An arm or alternative that no value
  reaches is an error. It is always a mistake, and usually a mistake in
  the order of the arms, which also makes the facts wrong.
- **`ops.match.facts`** (M5). An arm knows three things about the
  scrutinee's value at evaluation:
  - its own pattern's test;
  - what an `if` on its guard would know in that `if`'s first branch;
  - that each earlier arm failed, either because its pattern did not
    match or because its guard was false. A failed guard is turned into
    facts about the scrutinee, with each of that arm's bindings standing
    for the part of the scrutinee it names.

  A guard gives what an `if` on it would: a logical expression gives
  itself, and a call gives what its contract states. A scrutinee that is
  not a place is an unnamed value, so its facts are not about a second
  call of its expression.

  The number of facts grows with the number of arms before an arm. The
  match compiler adds an arm's facts as hypotheses only on the path to
  that arm, so a match of `n` arms adds O(n²) hypotheses in the worst
  case. Its cost is measured when it is built (`cargo xtask bench`).

- **`ops.match.named`** (M11). A branch may be named, to make a proof of
  its test a local, as Lean's `if h : c` and `match h : e` do.
  - `if h: c` gives `h: @c` in its branch and `h: @(!c)` in every later
    branch of the chain; `else if g: d` likewise; a plain `else` takes
    no name.
  - `h: p =>` gives `h: @(s == p)` in that arm, for a scrutinee that is a
    place `s`. It names only the pattern's test, not the guard, and gives
    later arms nothing: they already know, unnamed, that earlier arms
    failed (`ops.match.facts`).
  - A name is an ordinary local: it may be reused and shadowed, and a
    later branch's name is never in scope earlier.
  - A name on an arm that cannot fail, on alternatives or a range, or on
    a scrutinee that is not a place, is an error: it would name nothing
    that can be stated as `s == p`.

  In Lean, `if h : c then t else e` is `dite c (fun h : c => t)
  (fun h : ¬c => e)`: two binders that share a name, so `h` has one type
  in each branch. `std/lifetime` already writes `arm: State::Empty =>`
  with `rewrite a => State::Empty using arm`; this gives that form a rule.

### Conditional and looping matches

- **`if let p = e { a } else { b }`** is `match e { p => a, _ => b }`.
  `else if` and `else if let` chain.
- **`let p = e else { b };`**:
  - `b` must diverge;
  - `p`'s bindings stay in scope after the statement;
  - an initializer that ends in `}` is written in parentheses.
- **`while let`** tests again on each iteration. When its scrutinee is a
  place and no `break` leaves this loop, the code after the loop knows
  that the place does not match.

- **Let chains** (M4). An `if` or `while` condition may join Boolean
  links and `let` links with `&&`. Each `let`'s bindings reach the links
  after it and the first branch. The `else` knows that some link failed,
  link by link. A `let` link is never under `||`, `!` or brackets, and its
  scrutinee holds no bare `&&` or `||`, as in Rust 2024.

### Revision of `logic.match.refine`

That rule checks an arm by replacing the scrutinee variable with the
arm's pattern. Replacement has no meaning for `0 | 1`, `13..20`,
`[a, .., b]`, a guard, or a catch-all that knows earlier arms failed.
Chapter 31 gives the revised text: replacement applies only to a variant
or struct pattern without alternatives, ranges or a guard, and every
other arm gets the facts of `ops.match.facts`. Every program the rule
accepts today keeps its meaning, because today's patterns are exactly
the ones that keep replacement.

### What is not proposed

- Struct-like enum variants (`V { x, y }`): enums have tuple variants
  only.
- Patterns on `str` other than literals and constants.
- Box and deref patterns.
- Patterns on floats.

## Rules

| Rule | Examples |
|---|---|
| `ops.pat.forms` | `litmus-packages/match-forms/nested-forms.accept.json`, `litmus-packages/match-forms/two-rests.reject.json` |
| `ops.pat.bind` | `litmus-packages/match-forms/bind-range.accept.json`, `litmus-packages/match-forms/bind-slice-rest.accept.json`, `litmus-packages/match-forms/bind-twice.reject.json` |
| `ops.pat.const` | `litmus-packages/match-forms/const-generic-pattern.reject.json`, `litmus-packages/match-forms/const-pattern.accept.json` |
| `ops.pat.modes` | `litmus-packages/match-forms/reference-mode-move.reject.json`, `litmus-packages/match-forms/reference-mode.accept.json` |
| `ops.pat.linear` | `litmus-packages/match-forms/linear-borrowed.accept.json`, `litmus-packages/match-forms/linear-dropped.reject.json` |
| `ops.pat.refutable` | `litmus-packages/match-forms/irrefutable-let.accept.json`, `litmus-packages/match-forms/refutable-let.reject.json` |
| `ops.pat.or` | `litmus-packages/match-forms/or-different-names.reject.json`, `litmus-packages/match-forms/or-same-names.accept.json` |
| `ops.pat.range` | `litmus-packages/match-forms/range-empty.reject.json`, `litmus-packages/match-forms/range-facts.accept.json` |
| `ops.pat.slice` | `litmus-packages/match-forms/slice-ends.accept.json`, `litmus-packages/match-forms/slice-length.reject.json` |
| `ops.match.order` | `litmus-packages/match-forms/first-arm-wins.accept.json`, `litmus-packages/match-forms/guard-changes-scrutinee.reject.json` |
| `ops.match.exhaustive` | `litmus-packages/match-forms/guard-not-covering.reject.json`, `litmus-packages/match-forms/u8-covered.accept.json`, `litmus-packages/match-forms/u8-gap.reject.json` |
| `ops.match.unreachable` | `litmus-packages/match-forms/arm-after-catch-all.reject.json`, `litmus-packages/match-forms/arm-reached.accept.json` |
| `ops.match.facts` | `litmus-packages/match-forms/earlier-arm-false.accept.json`, `litmus-packages/match-forms/guard-not-known.reject.json` |
| `ops.match.named` | `litmus-packages/match-forms/named-arm.accept.json`, `litmus-packages/match-forms/named-catch-all.reject.json`, `litmus-packages/match-forms/named-if.accept.json`, `litmus-packages/match-forms/named-later-branch.reject.json` |
| `ops.match.if-let` | `litmus-packages/match-forms/if-let-else-binding.reject.json`, `litmus-packages/match-forms/if-let-else.accept.json`, `litmus-packages/match-forms/let-chain.accept.json`, `litmus-packages/match-forms/let-chain-or.reject.json` |
| `ops.match.let-else` | `litmus-packages/match-forms/let-else-falls-through.reject.json`, `litmus-packages/match-forms/let-else-returns.accept.json` |
| `ops.match.while-let` | `litmus-packages/match-forms/while-let-break.reject.json`, `litmus-packages/match-forms/while-let-drains.accept.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `logic.match.refine` | Replacement only for variant or struct patterns without alternatives, ranges or a guard; other arms get `ops.match.facts`. Text in chapter 31. |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | An or-pattern's alternatives agree on each binding's type. A range's ends have the scrutinee's type. A scrutinee of reference type is matched in its mode. |
| Contracts, logic and proofs | Arms gain facts: their pattern's test, their guard, and the failure of earlier arms. Logical matches on `Int` use the same forms; a range on `Int` has no type bound, so only an open end or a catch-all covers it. |
| Ownership and permissions | `values.match.*` is unchanged. A guard holds the bindings shared and may not change the scrutinee. A by-value pattern may not drop a linear part. |
| Erasure and runtime behavior | One decision tree per match. A range is two comparisons, and a slice pattern is one length test. There is no new core form. |
| Modules, compilation and caching | A constant from another package is read when its patterns are checked, so a change to it can change their exhaustiveness. This is the same dependency as any use of a constant's value. |
| C interoperability | None. |
| Diagnostics | The new errors each need a page and must use only source terms:<br>- a refutable pattern where an irrefutable one is needed (naming a value);<br>- an irrefutable pattern in a testing form;<br>- alternatives that bind different names;<br>- an empty range;<br>- an uncovered value (naming one);<br>- an unreachable arm;<br>- a guard that changes the scrutinee;<br>- a linear part dropped by a pattern;<br>- a const generic parameter used as a pattern;<br>- a `let .. else` that does not diverge. |
| Trust model and Lean model | No trust change. The elaboration model in Lean gains the match compiler and its facts. The core model is unchanged. |

## Alternatives

- **No facts from earlier arms (M5 b).** This is simpler to state. But
  every program like the motivating one would then need a redundant test,
  and the decision tree knows the fact anyway.
- **Coverage using facts (M9 b).** This would accept `x if x > 0`,
  `x if x == 0` as total. But it makes the check depend on the prover,
  makes it slower, and makes its errors harder to explain.
- **Allow unreachable arms (M3 b).** Rust warns about them. Proverb has
  no warnings.
- **Only inclusive ranges (M2 b).** Rust stabilized exclusive range
  patterns because `0..N` matches how bounds are written. Nothing makes
  them harder to check.
- **A rest binding spelled `..rest` (M1 b)** and **`pattern as n`** for
  bindings. Both avoid `@`, but `@`'s two uses never meet except in
  `x @ y`, and Rust's spelling is what readers know.
- **Branch names only on their own branch, with `~h` for the negation
  (M11).** `h` would exist only where its test held, and a later branch
  would write `~h` for `@(!c)`. That gives the same proofs with a visible
  marker, at the cost of a new proof operator and a meaning for `~` on
  match arms. It can be added later if the shared name reads badly.
- **No let chains (M4 a).** Simpler, but `if let Some(x) = m && x > 0`
  would need a nested `if` and a duplicated `else`.

## Prior art

Rust's patterns are the model:

- or-patterns (RFC 2535);
- exclusive range patterns (stable in 1.80);
- slice patterns (RFC 2359);
- `let else` (RFC 3137);
- default binding modes (RFC 2005);
- `@` bindings, with bindings after `@` (stable in 1.56);
- let chains (RFC 2497, stable in the 2024 edition);
- Lean's `if h : c` and `match h : e`, for named branches (Rust has none);
- its exhaustiveness and usefulness checking, including its treatment of
  `usize` and `isize`.

Proverb differs from Rust in three ways:

- the facts of each arm, including the failure of earlier arms, are part
  of the language;
- an unreachable arm is an error, not a warning;
- a guard may not change the scrutinee.

## Unresolved questions

None. M1 to M11 are decided in
[issues/match-forms.md](../../issues/match-forms.md).

Implementation order, once the RFC is accepted:

1. The parser reads the new forms.
2. Resolution checks the bindings of alternatives and constant patterns.
3. Type checking checks range ends and reference modes.
4. Elaboration's one match compiler provides the facts per arm,
   exhaustiveness and unreachable arms.

The package examples become compiler tests as each stage lands.
