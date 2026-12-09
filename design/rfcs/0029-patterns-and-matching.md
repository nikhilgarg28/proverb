# RFC 0029: Patterns and matching

- **Status:** draft
- **Issue:** issues/match-forms.md
- **Supersedes:** none

## Summary

The specification says how a `match` moves and borrows
(`values.match.*`), how an arm refines a logical scrutinee
(`logic.match.refine`) and how a proof is taken apart
(`logic.prop.match`). It does not say which patterns exist, in which
order arms are tried, that a `match` must be exhaustive, or what an arm
knows about the arms before it. This RFC states those rules and adds the
match forms the owner put in the end-to-end subset: or-patterns, range
patterns, slice patterns, `..` in tuples, `if let`, `let .. else` and
`while let`. Binding a value while testing it (Rust's `n @ pat`) is left
to [match-binding-spelling](../../issues/match-binding-spelling.md).

Accepting it authorizes chapter 31's rules and the 25 package examples
under `litmus-packages/match-forms/`. Nothing here has run: 15 of the
examples use syntax the parser does not read yet and are marked
`unparsed`; the other 10 parse today, and no stage checks their verdicts.

The core needs no new form. Elaboration compiles every `match`,
`if let`, `let .. else` and `while let` with one match compiler into the
core's `case` on variants and its tests on integers, and carries each
test's fact into its arm (chapter 14).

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

Each of these is ordinary in Rust. In Proverb each arm also states a
fact a proof can use: the last arm divides by `age` with no test because
the first arm took zero. That fact is what makes the order of arms and
the facts of earlier arms part of the language rather than a compiler
detail.

## Design

### Patterns

`pat.forms` lists the patterns. New against today's parser: `..` inside
a tuple or tuple-struct pattern, slice patterns, ranges, and `|`. A path
that names a constant is a literal pattern; a path that names a unit
variant matches that variant; any other single name binds.

`pat.refutable` separates the positions that need a pattern every value
matches (`let` without `else`, parameters, `for`, closure parameters)
from those that test (`match`, `if let`, `while let`, `let .. else`).

`pat.or`: alternatives bind the same names with the same types and modes.
An alternative is tried left to right; since patterns have no effects
this order shows only in which alternative's bindings are used, and
alternatives bind the same names. The arm knows the disjunction.

`pat.range`: `a..=b`, `a..b`, `a..`, `..=b`, `..b` on integers and
`char`, with ends that are literals or named constants (M2). The ends'
comparisons are the arm's facts. An empty range is an error, since it is
always a mistake.

`pat.slice`: `[p1, .., pn]` on arrays and slices. The arm knows the length
and that each part is `v[i]` (counted from the end after `..`). `..` binds
nothing (M1).

### Matching

`match.order`: first match wins, guard evaluated after the pattern, with
the pattern's bindings borrowed shared. A guard has no other effect on
ownership: a by-value binding is moved only once its arm is taken
(`values.match.move`).

`match.exhaustive`: arms cover every value, guards counted as possibly
false. The error names one uncovered value, as `128` or `[_]` or `None`.
Integers are covered only by covering their whole type. A proof
scrutinee is covered as `logic.prop.match` says.

`match.unreachable` (M3): an arm no value reaches is an error. It is
always a mistake, usually an order mistake whose facts are then wrong.

`match.facts` (M5): an arm knows its pattern's test, its guard, and the
failure of every arm before it (pattern not matched, or guard false).
This is what the motivating example uses, and it is exactly the
information the decision tree has at that arm, so it costs the checker
nothing new.

### Conditional and looping matches

`if let p = e { a } else { b }` is the `match e { p => a, _ => b }` with
the else-branch fact that `e` does not match `p`. `else if` and
`else if let` chain. `let p = e else { b };` requires `b` to diverge and
leaves `p`'s bindings in scope. `while let` re-tests each iteration; when
the scrutinee is a place and the loop has no `break`, the code after it
knows the place does not match.

Let chains (`if let p = e && c`) are not part of this RFC (M4): they
change how `&&` reads in a condition and can come later without
changing these rules.

### What is not proposed

- Binding a whole value inside a pattern (`n @ p`), and binding the
  middle of a slice: match-binding-spelling.
- Struct-like enum variants (`V { x, y }`): enums have tuple variants
  only.
- Patterns on `str` other than literal strings, and box or deref
  patterns.

## Rules

| Rule | Examples |
|---|---|
| `pat.forms` | `litmus-packages/match-forms/nested-forms.accept.json`, `litmus-packages/match-forms/two-rests.reject.json` |
| `pat.refutable` | `litmus-packages/match-forms/irrefutable-let.accept.json`, `litmus-packages/match-forms/refutable-let.reject.json` |
| `pat.or` | `litmus-packages/match-forms/or-different-names.reject.json`, `litmus-packages/match-forms/or-same-names.accept.json` |
| `pat.range` | `litmus-packages/match-forms/range-empty.reject.json`, `litmus-packages/match-forms/range-facts.accept.json` |
| `pat.slice` | `litmus-packages/match-forms/slice-ends.accept.json`, `litmus-packages/match-forms/slice-short.reject.json` |
| `match.order` | `litmus-packages/match-forms/first-arm-wins.accept.json`, `litmus-packages/match-forms/guard-after-pattern.reject.json` |
| `match.exhaustive` | `litmus-packages/match-forms/guard-not-covering.reject.json`, `litmus-packages/match-forms/u8-covered.accept.json`, `litmus-packages/match-forms/u8-gap.reject.json` |
| `match.unreachable` | `litmus-packages/match-forms/arm-after-catch-all.reject.json`, `litmus-packages/match-forms/arm-reached.accept.json` |
| `match.facts` | `litmus-packages/match-forms/earlier-arm-false.accept.json`, `litmus-packages/match-forms/guard-not-known.reject.json` |
| `match.if-let` | `litmus-packages/match-forms/if-let-else-binding.reject.json`, `litmus-packages/match-forms/if-let-else.accept.json` |
| `match.let-else` | `litmus-packages/match-forms/let-else-falls-through.reject.json`, `litmus-packages/match-forms/let-else-returns.accept.json` |
| `match.while-let` | `litmus-packages/match-forms/while-let-break.reject.json`, `litmus-packages/match-forms/while-let-drains.accept.json` |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | An or-pattern's alternatives must agree on each binding's type. Range ends have the scrutinee's type. |
| Contracts, logic and proofs | Arms gain facts: their pattern's test, their guard, and the failure of earlier arms. `logic.match.refine` is unchanged and applies per arm. Logical matches use the same forms. |
| Ownership and permissions | `values.match.*` unchanged. A guard borrows the pattern's bindings shared; a slice pattern on `&[T]` binds `&T`. |
| Erasure and runtime behavior | One decision tree per match; a range is two comparisons, a slice pattern one length test. No new core form. |
| Modules, compilation and caching | None. |
| C interoperability | None. |
| Diagnostics | New errors: refutable pattern where none may be (naming a value), alternatives binding different names, empty range, uncovered value (naming one), unreachable arm, `let .. else` that does not diverge. Each needs a page. |
| Trust model and Lean model | No trust change. The elaboration model (Lean) gains the match compiler; the core model is unchanged. |

## Alternatives

- **Keep `match` without facts from earlier arms (M5 b).** Simpler to
  state, but every program like the motivating one then needs a
  redundant test, and the decision tree knows the fact anyway.
- **Allow unreachable arms (M3 b).** Rust warns; Proverb has no warnings,
  and an unreachable arm is a mistake.
- **Only inclusive ranges (M2 b).** Rust stabilized exclusive range
  patterns because `0..N` matches how bounds are written; nothing makes
  them harder to check.
- **A rest binding spelled `..rest` now (M1 b).** Settles part of
  match-binding-spelling before its RFC; better decided with it.

## Prior art

Rust's patterns are the model: or-patterns (RFC 2535), exclusive range
patterns (stable in 1.80), slice patterns (RFC 2359), `let else`
(RFC 3137), and its exhaustiveness and usefulness checking. Proverb
differs in making the facts of each arm, including earlier arms'
failures, part of the language, and in making an unreachable arm an
error rather than a warning.

## Unresolved questions

M1 to M5 in [issues/match-forms.md](../../issues/match-forms.md), each
with a recommendation. Implementation, once accepted: the parser
(agent 1) reads the new forms, resolution and type checking check
bindings of alternatives and range ends, and elaboration's one match
compiler gives facts per arm, exhaustiveness and unreachable arms. The
package examples become compiler tests as each stage lands.
