# Logical `matches!` and named arms of any shape

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0039; `matches!` in the parser, type checking and elaboration; named arms with `_`, `..`, ranges or alternatives
- **Rules:** `logic.matches`, `ops.match.named`, `builtin.syntax`, `syntax.expr.builtin`

## Scope

Named arms (`h: p =>`, RFC 0029) prove `s == p`, which cannot be written
when `p` has a part it does not name. The owner suggested a logical
`matches!` to state such facts. [RFC 0039](../design/rfcs/0039-logical-matches.md)
proposes it.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| M1 | What is `matches!(e, p)`? | (a) a logical form, the match `match e { p => true, _ => false }`, with an optional guard `if c` over `p`'s bindings; (b) the same without guards | (a) |
| M2 | What does a named arm prove? | (a) `s === p` when `p` names every part, else `matches!(s, q if x === y ..)`, tying each of its names; every arm also knows it unnamed; scrutinee needs a structural model; (b) always `matches!(s, p)`, names not tied; (c) keep RFC 0029 (`s == p`, no `_`/`..`/ranges/alternatives) | (a) |
| M3 | Is `matches!` allowed in run-time code? | (a) not in this RFC: an error suggesting `if let`; (b) yes, the same form as a `bool`, built together, its condition making the logical reading known | (b) |
| M4 | Fully named arms: `===` or `==`? | (a) `===`, sameness, which a case gives; (b) `==`, as RFC 0029 wrote, which on a struct or enum is the user's `PartialEquiv` | (a) |
| M5 | A `matches!` pattern that cannot fail | (a) an error, as in `if let`; (b) allowed, meaning its guard | (a) |
| M6 | How is a proof of `matches!` used? | (a) through its meaning: it evaluates under a known constructor, excluded arms close with `unreachable(_)`, the selected arm knows the guard; `logic.match.refine` adds refined facts for run-time places; (b) a lemma library per type; (c) (a) without the refine revision, so only logical scrutinees | (a) |

## Log

### 2026-12-09

Raised with RFC 0039, after the first build of named arms (PR #146)
covered only patterns that name every part, and after the owner suggested
a logical `matches!`.

### 2026-12-09, review

A fresh review found: no stated proof path for an unnamed arm (each arm
now knows its proposition as a fact; the search evaluates it under the
case fact, without rewriting); models that are not structural (named arms
now need a structural model); literals, ranges and slices against model
types (literals and ranges are comparisons, a `char` is its code point,
slices are errors); an irrefutable pattern meaning `true` (now an error,
M5); reference patterns, binding modes, `@` and proof patterns in named
arms; the lists `logic.prop.forms` and `logic.forms`; P0244's note; fresh
names, shadowing, conjunct order and what "same proposition" means;
left-to-right alternatives and the guard over all of them; the expected
error text of binding-escapes; a duplicate catch-all example (removed);
missing rejects (added: cannot-fail, alternatives-different-names,
slice-pattern, named-partial-other-part); and that examples parsing today
read the arguments as expressions (the RFC now says so; the repository
check allows `unparsed` only on text that fails to parse).

### 2026-12-09, owner

The owner accepted M1 (a). He asked for a run-time `matches!` and how the
two relate, and how a proof is used. The RFC now has both readings of
one form (`ops.matches`; M3 recommendation changed to (b), built
together) and `logic.matches.use` with the `logic.match.refine`
revision (M6). Six examples added; `runtime-use.reject` became
`runtime-bool.accept`.
