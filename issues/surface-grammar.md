# The surface grammar is the parser's, not the specification's

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner’s acceptance of RFC 0028 on 2026-12-09, recorded on PR #140

## Scope

The specification has no chapter on syntax: no lexical rules, no grammar, no table of precedence. The programs in `litmus/` and the examples in `spec/` use a syntax consistently, and the parser was written to accept all of them. Where they left a choice open the parser made one. [compiler/crates/syntax/GRAMMAR.md](../compiler/crates/syntax/GRAMMAR.md) describes what it accepts and lists those choices.

A design record should make the grammar a chapter of the specification, with rule markers, so that the parser has something to be wrong against.

## Questions it must answer

Each is a choice the parser has already made one way.

- How `f<T>(x)` is told from `a < b`. Now: by reading ahead for type arguments followed by `(` or `::`.
- Where a `{` after a name is a struct literal and where it opens a body.
- The table of precedence, in particular `==>` and `<==>` against `||`, and bitwise operators against comparisons.
- Whether comparisons chain. Now: an error.
- Which words are reserved. `needs`, `gives`, `by`, `take`, `derive`, `perm`, `mod` and `pkg` are now names except in one position each.
- Whether a string may span lines. Now: no.
- What attributes `#[..]` are. Now: kept and ignored.
- Whether `..` for "declarations that do not matter here" is part of the language or only of examples.
- Numbers: bases, `_` between digits, which suffixes.
- Whether Rust's spellings (`trait`, `use`, `mod`, `unsafe`, `'a`, `::<`, `pub(crate)`) keep dedicated errors. Now: each has one, with the fix.

## Log

### 2026-11-30, the parser

Raised with the parser, which had to choose.

### 2026-11-30, the examples in the specification

Of the 99 code fences in `spec/`, 41 parse as files and 23 more parse inside a function or an interface. The other 35 were read one by one:

- 16 are signatures with a contract and no `;` or body, one after another.
- 15 are the core's notation and inference rules in chapters 13 and 14, which are not source.
- 2 are lists of names or of declarations in prose.
- 1 is `impl static mut NAME: T { .. }` in chapter 3, a way of saying what every `static mut` provides; it is not source either.
- 1, in chapter 15, writes a quantifier as `forall j: Nat. body`. Everywhere else the specification and the litmus programs write `forall |j: Nat| body`, which is what the parser accepts. One of the two spellings is a slip.

So no construct the examples use is missing from the parser, and the specification has one inconsistency of syntax to settle.

### 2026-12-09, the owner's choices

The owner took all eleven recommendations, numbered as in RFC 0028:
lookahead for type arguments; no struct literal in a head except inside
brackets; chapter 6's precedence, ranges not chaining; the contextual
words stay names; strings on one line; attributes a closed set, including
`attr(..)` (and `wrap(..)` if the macros RFC is accepted); `..` as a body
only in `std`; `@true` and `@false` as proof types; `forall |j: Nat|` as
the one quantifier spelling; Rust spellings keep their errors; `if` with
braces, the `else` branch knowing the negation. RFC 0028 writes them as
chapter 30. This issue closes when the RFC is accepted.

### 2026-12-09, G1 from the review of RFC 0028

The parser reads a match arm `h: pattern => ..`, and elaboration gives
`h` a proof that the scrutinee equals the pattern
(`compiler/crates/elab/tests/named-enum-arm.prvb`). No rule defines it.
Options: (a) keep it and state its meaning in `ops.match.facts` when RFC
0029 is built; (b) remove it. Recommended: (a).

### 2026-12-09, G1 decided

The owner decided named branches together with named `if` branches, now:
a name proves only its own branch's test, and the negation in later
branches of an if chain. RFC 0029 states it as `ops.match.named` (M11 on
[match-forms](match-forms.md)); chapter 30 reads `name :` after `if` and
before a match arm's pattern.

### 2026-12-09, the attribute set

The closed set as first written held every attribute the specification
defines: `derive`, `cfg`, `cfg_attr`, `test`, `ignore`, `path`,
`decreases`, `model` and `attr(..)`. The owner kept `path` and
`decreases`, and changed the other three: `#[ignore]` becomes
`#[test(ignore)]`; `#[cfg_attr(p, a)]` becomes `#[when(p, a)]` (first written as
`#[cfg(p => a)]`; the owner then chose one word, so `cfg(p)` keeps one
meaning);
`#[model(derive(..))]` becomes `#[derive(Model(derive(..)))]`, by a
general rule that a derive may take arguments and a derive that generates
a type takes `derive(..)` for it (`gen.derive.args`). The old spellings
are errors naming the new ones. RFC 0028 states the folds and revises
`cfg.helpers`, `test.selection`, `gen.derive.model` and
`gen.derive.model.relations`.

### 2026-12-09, accepted

The owner accepted RFC 0028 (2026-12-09, 08:09 UTC) with every decision recorded above.
