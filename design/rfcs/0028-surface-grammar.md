# RFC 0028: The surface grammar

- **Status:** accepted
- **Issue:** issues/surface-grammar.md
- **Supersedes:** none

## Summary

The specification has no chapter on syntax. The parser chose the grammar,
and [compiler/crates/syntax/GRAMMAR.md](../../compiler/crates/syntax/GRAMMAR.md)
describes what it chose. This RFC makes the grammar a chapter of the
specification, chapter 30, with rules a parser can be wrong against. It
records the owner's eleven choices of 2026-12-09
([surface-grammar](../../issues/surface-grammar.md)).

Most rules state what the parser already does. Two are changes:

- the attributes are a closed set, and an unknown one is an error rather
  than ignored (`syntax.attr`). Three attributes change:
  `#[ignore]` folds into `#[test(ignore)]`, `#[cfg_attr(p, a)]` is
  renamed `#[when(p, a)]`, and `#[model(derive(..))]` folds into
  `#[derive(Model(derive(..)))]`, by a new rule that a derive may take
  arguments (`gen.derive.args`);
- `@true` and `@false` are proof types (`syntax.type.proof`).

It also revises `logic.facts.flow` to say what an `else` branch knows:
the negation of its condition, and for `else if d`, `!c && d`. The
checker already does this; the rule did not say so.

It revises `cfg.helpers`, `test.selection`, `gen.derive.model` and
`gen.derive.model.relations` for the folded attributes.

It also corrects `text.search`'s example, which wrote a quantifier as
`forall j: Nat.`, the only place the specification does.

Parsing gets a Lean model, replacing the property tests alone that
`design/lean-references.md` planned for it, as the owner asked on
2026-12-09.

The grammar is the one parser that remains after RFC 0026 removes loose
mode, so visibility, `use` and `mod` follow chapter 16, not the legacy
mode's `pub(mod)` and `pub(pkg)`.

Accepting this RFC authorizes chapter 30, the new rule `gen.derive.args`, the revisions, and the 68
package examples under `litmus-packages/surface-grammar/`. Nothing here
has run beyond the checker's parse: 31 rejections are parser errors, and
`cargo xtask check` confirms that each one's first parser message is the
expected one. The 30 acceptances parse, except `proof-of-true`, which is
marked `unparsed` until the change is built. Seven rejections belong to
later stages (an unknown attribute, the three folded attributes, a derive
argument that is not taken, a body to come, an unknown fact) and are not
run.

## Motivation

The parser is the only statement of what a program looks like. So no one
can tell whether `if p == P { x: 1 } { }` is a struct literal, whether
`#[inline]` means anything, or whether `@true` is a type, except by
running it. And the Lean model of parsing that the owner asked for (each
stage has a Lean model and a differential test) has nothing to be written
from.

```
#[inline]                       // today: kept and ignored, silently
fn f(p: @true) -> u32 {         // today: "expected a proposition after `@`"
    if d == 0 { 0 } else { n / d }   // today: checks, but no rule says why
}
```

## Design

The chapter is in [spec/30-proposed-surface-grammar.md](../../spec/30-proposed-surface-grammar.md).
It is organized as words and marks, declarations, types, patterns,
statements and expressions. Each production names the rule that gives its
meaning. Where a chapter already states part of the grammar (16 for
visibility and `use`, 19 for `cfg` placement, 20 for built-in forms, 15
for formatting literals, 28 for frontmatter, 31 for the new patterns), it
points there and does not restate it.

The owner's choices, as numbered on the issue:

1. **`f<T>(x)` against `a < b`** (`syntax.expr.generic-args`): by
   lookahead. Type arguments must close and be followed by `(` or `::`.
   `::<` is its own error.
2. **Struct literals in a head** (`syntax.expr.head`): not in the head of
   `if`, `while`, `for`, `match` or `using`, except inside brackets.
3. **Precedence**: chapter 6's `ops.precedence`, unchanged. A range is
   not an operand of a range (`ops.precedence.chain`); the parser, which
   groups `a..b..c` to the left, is to be fixed to match.
4. **Contextual words** (`syntax.lex.contextual`): `needs`, `gives`,
   `by`, `take`, `derive`, `perm` and `mod` stay names outside their
   position. `pkg` leaves the list, since `pub(pkg)` is rejected by
   chapter 16; `crate` and `super` join it, from chapter 16's paths.
5. **Strings** stay on one line (`syntax.lex.strings`).
6. **Attributes** are a closed set (`syntax.attr`). The owner named
   `derive`, `cfg`, `test` and `attr(..)`. The set is every attribute the
   specification defines, so it also holds `path` and `decreases`, which
   chapters 16 and 5 define. The owner then changed the three others the
   specification defined:
   - `#[ignore]` and `#[ignore = ".."]` become `#[test(ignore)]` and
     `#[test(ignore = "..")]` (`test.selection`);
   - `#[cfg_attr(p, a)]` becomes `#[when(p, a)]` (`cfg.helpers`), "add
     these attributes if `p`". `cfg(p)` keeps its one meaning, "remove
     this unless `p`". A separate word was chosen over a `cfg(p => a)`
     form, which a slip of the arrow would turn into a plain `cfg`;
   - `#[model(derive(..))]` becomes `#[derive(Model(derive(..)))]`. The
     owner asked for a general form, since deriving on generated types is
     common: a derive may take arguments, and a derive that generates a
     type takes `derive(..)` for it (`gen.derive.args`).

   The old spellings are errors that name the new ones. `wrap(..)` joins
   if the macros RFC is accepted.
7. **`..` as a body or member list** (`syntax.body-to-come`): part of the
   language, allowed only in `std`.
8. **`@true` and `@false`** are proof types (`syntax.type.proof`).
9. **Chapter 15's `forall j: Nat.`** is a slip, corrected in `text.search`.
10. **Rust spellings** keep their dedicated errors (`syntax.rust`).
11. **`if`** (`syntax.expr.if`): braces required, no parentheses needed.
    The then branch knows `c`, the else branch `!c`, and an `else if d`
    branch `!c && d` (`logic.facts.flow`).

What the chapter does not say: how the parser recovers from errors, and
the shape of its tree. Those are the implementation's, and the Lean model
of the tree is written against them in the build.

## Rules

| Rule | Examples |
|---|---|
| `syntax.type` | `litmus-packages/surface-grammar/array-without-length.reject.json`, `litmus-packages/surface-grammar/types.accept.json` |
| `syntax.lex.tokens` | `litmus-packages/surface-grammar/block-comment.reject.json`, `litmus-packages/surface-grammar/comments.accept.json`, `litmus-packages/surface-grammar/unknown-character.reject.json` |
| `syntax.body-to-come` | `litmus-packages/surface-grammar/body-to-come-in-program.reject.json` |
| `syntax.expr.builtin` | `litmus-packages/surface-grammar/built-in-arity.reject.json`, `litmus-packages/surface-grammar/built-in-forms.accept.json` |
| `syntax.expr` | `litmus-packages/surface-grammar/chained-comparison.reject.json`, `litmus-packages/surface-grammar/expression-forms.accept.json` |
| `syntax.lex.contextual` | `litmus-packages/surface-grammar/contextual-position.reject.json`, `litmus-packages/surface-grammar/contextual-words.accept.json` |
| `syntax.data` | `litmus-packages/surface-grammar/data-declarations.accept.json`, `litmus-packages/surface-grammar/variant-value.reject.json` |
| `syntax.item` | `litmus-packages/surface-grammar/declaration-without-name.reject.json`, `litmus-packages/surface-grammar/declarations.accept.json`, `litmus-packages/surface-grammar/trailing-visibility.reject.json` |
| `logic.facts.flow` | `litmus-packages/surface-grammar/early-return-fact.accept.json`, `litmus-packages/surface-grammar/else-if-knows-both.accept.json`, `litmus-packages/surface-grammar/else-knows-negation.accept.json`, `litmus-packages/surface-grammar/fact-after-if.reject.json` |
| `syntax.expr.if` | `litmus-packages/surface-grammar/else-without-braces.reject.json`, `litmus-packages/surface-grammar/if-forms.accept.json`, `litmus-packages/surface-grammar/if-without-braces.reject.json` |
| `syntax.generics` | `litmus-packages/surface-grammar/empty-bound.reject.json`, `litmus-packages/surface-grammar/generic-parameters.accept.json` |
| `syntax.pattern` | `litmus-packages/surface-grammar/expression-pattern.reject.json`, `litmus-packages/surface-grammar/patterns.accept.json` |
| `syntax.lex.format` | `litmus-packages/surface-grammar/format-empty-hole.reject.json`, `litmus-packages/surface-grammar/format-holes.accept.json` |
| `syntax.expr.generic-args` | `litmus-packages/surface-grammar/generic-arguments-or-comparison.accept.json`, `litmus-packages/surface-grammar/turbofish.reject.json` |
| `syntax.trait-impl` | `litmus-packages/surface-grammar/impl-without-body.reject.json`, `litmus-packages/surface-grammar/statement-in-trait.reject.json`, `litmus-packages/surface-grammar/traits-and-impls.accept.json` |
| `gen.derive.args` | `litmus-packages/surface-grammar/derive-arguments-unknown.reject.json`, `litmus-packages/surface-grammar/derive-on-model.accept.json`, `litmus-packages/surface-grammar/model-attribute-gone.reject.json` |
| `cfg.helpers` | `litmus-packages/surface-grammar/cfg-attr-adds-attributes.accept.json`, `litmus-packages/surface-grammar/when-unknown.reject.json` |
| `test.selection` | `litmus-packages/surface-grammar/ignore-attribute-gone.reject.json`, `litmus-packages/surface-grammar/test-ignore.accept.json` |
| `syntax.attr` | `litmus-packages/surface-grammar/known-attributes.accept.json`, `litmus-packages/surface-grammar/two-derive-lists.reject.json`, `litmus-packages/surface-grammar/unknown-attribute.reject.json` |
| `syntax.stmt` | `litmus-packages/surface-grammar/missing-semicolon.reject.json`, `litmus-packages/surface-grammar/statements.accept.json` |
| `syntax.lex.names` | `litmus-packages/surface-grammar/names.accept.json`, `litmus-packages/surface-grammar/reserved-word.reject.json`, `litmus-packages/surface-grammar/underscore-name.reject.json` |
| `syntax.lex.numbers` | `litmus-packages/surface-grammar/number-no-digits.reject.json`, `litmus-packages/surface-grammar/number-suffix.reject.json`, `litmus-packages/surface-grammar/numbers.accept.json` |
| `syntax.lex.marks` | `litmus-packages/surface-grammar/one-character-marks.accept.json`, `litmus-packages/surface-grammar/split-operator.reject.json` |
| `syntax.fn` | `litmus-packages/surface-grammar/parameter-without-type.reject.json`, `litmus-packages/surface-grammar/signatures.accept.json` |
| `syntax.type.proof` | `litmus-packages/surface-grammar/proof-of-nothing.reject.json`, `litmus-packages/surface-grammar/proof-of-true.accept.json` |
| `syntax.rust` | `litmus-packages/surface-grammar/proverb-spellings.accept.json`, `litmus-packages/surface-grammar/rust-lifetime.reject.json`, `litmus-packages/surface-grammar/rust-unsafe.reject.json` |
| `text.search` | `litmus-packages/surface-grammar/quantifier-dot.reject.json`, `litmus-packages/surface-grammar/quantifier-spelling.accept.json` |
| `syntax.lex.strings` | `litmus-packages/surface-grammar/string-spans-lines.reject.json`, `litmus-packages/surface-grammar/strings.accept.json` |
| `syntax.expr.head` | `litmus-packages/surface-grammar/struct-literal-in-brackets.accept.json`, `litmus-packages/surface-grammar/struct-literal-in-head.reject.json` |

`syntax.body-to-come` has a rejection only: its acceptance is a declaration of the standard library, which a package example cannot be. The standard library itself is that example.

## Revised rules

| Rule | Revision |
|---|---|
| `logic.facts.flow` | The `else` branch knows the negation; `else if d` knows `!c && d`; neither fact outlives the conditional. Text in chapter 30. |
| `text.search` | Its example's quantifiers are written `forall |j: Nat| ..`. |
| `cfg.helpers` | `#[when(p, attributes)]` replaces `#[cfg_attr(p, attributes)]`. Text in chapter 30. |
| `test.selection` | Ignored tests are marked `#[test(ignore)]` or `#[test(ignore = "reason")]`. |
| `gen.derive.model` | Its pointer to `#[model(derive(..))]` reads `#[derive(Model(derive(..)))]`. |
| `gen.derive.model.relations` | The relations are asked for with `#[derive(Model(derive(PartialEquiv, Equiv)))]` (`gen.derive.args`). |

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | `@true` and `@false` are proof types, as `@(true)` and `@(false)`. |
| Contracts, logic and proofs | `logic.facts.flow` now states the `else` facts and the facts after a branch that does not finish, which the checker already gives. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | An unknown attribute is reported where it is written, by name resolution. A crate that used one compiles no longer; none in the repository does. |
| C interoperability | None. |
| Diagnostics | New errors: an unknown attribute, naming it and the nearest known one; each folded attribute, naming its new form; a derive argument that is not taken. Every other error in the examples exists today. |
| Generics and derives | A derive may take arguments (`gen.derive.args`). `Model` is the only derive that takes one today. Deriving on any generated type, such as a shape, uses the same `derive(..)` argument. |
| Trust model and Lean model | No trust change. Parsing gains a Lean model, a grammar-to-tree reference compared with the parser by `cargo xtask lean-compare parse`, as the lexer already is. This replaces the Parse row of `design/lean-references.md`, which had property tests only. |

## Alternatives

- **Keep the grammar in GRAMMAR.md.** Nothing would be decided, and the
  Lean model would be written from the parser it is meant to check.
- **`#[cfg(p => a)]`** for `cfg_attr`. One attribute fewer, but a
  mistyped arrow silently gives a different `cfg`; `when` is one plain
  word with one meaning.
- **Keep `cfg_attr`, `ignore` and `model`** as Rust has them. The owner
  chose fewer attributes, each with one job, since Proverb's attributes and
  macros already differ from Rust's.
- **A `model` argument list outside `derive`.** It would need a rule for
  each derive that generates a type; `derive(..)` arguments are one rule.
- **Open attributes** (keep ignoring unknown ones). A misspelt `#[tset]`
  silently removes a test.
- **Reserve every contextual word.** Simpler to lex, but `take`, `needs`,
  `by` and `perm` are common names, and each has one position.
- **Multi-line strings.** Every unclosed string would swallow the rest of
  the file into one error. The owner kept one line.

## Prior art

- Rust's reference states its grammar in a notation close to this one,
  and its parser has the same struct-literal restriction in conditions
  and the same `>>` splitting. Proverb drops `::<` because its lookahead
  decides type arguments.
- Rust ignores unknown tool attributes and lints and rejects others; Proverb
  has no tools namespace, so every attribute is known or an error.

## Unresolved questions

The eleven choices are recorded on the issue. The review found one more
form, G1 on [surface-grammar](../../issues/surface-grammar.md): named
match arms `h: pattern =>`, which the parser read with no rule behind
them. The owner decided them together with named `if` branches
(`if h: c`); RFC 0029 states both as `ops.match.named`, and this chapter's
grammar reads both.

The examples' acceptance of RFC 0018's `#[attr(..)]` and RFC 0027's
defaults depends on those RFCs; chapter 28 and 31 references depend on
RFCs 0026 and 0029.

Implementation sequence, in one build PR after acceptance:

1. `@true` and `@false` in the parser; drop `proof-of-true`'s `unparsed`
   mark.
2. Ranges that do not chain (`ops.precedence.chain`), a parser fix.
3. The unknown-attribute error in name resolution, with its page; the
   new forms `test(ignore)`, `when(p, a)` and derive arguments, and
   the errors for the old spellings, in the parser and in `configuration.rs`,
   with the repository's uses (driver tests, `design/derivation.md`)
   moved to the new forms.
4. The `else` facts in elaboration, with the Lean elaboration model.
5. The Lean grammar-to-tree model and `cargo xtask lean-compare parse` on
   trees, on the repository's texts and generated programs.
6. GRAMMAR.md shrinks to the parser's recovery and tree shape, pointing at
   chapter 30.
