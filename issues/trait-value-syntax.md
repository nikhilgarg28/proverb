# How trait values are written

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0057; trait values in the parser, name resolution, type checking and elaboration (the surface slice of the trait values build)
- **Rules:** `syntax.any.type`, `syntax.any.pattern`, `gen.any.destructure`, `gen.any.destructure.fresh`, `gen.any.held`

## Scope

RFC 0012 chose the spellings `Any<|S: B| Body>`, `Any(e)` and
`Any::<T>(p)` before the surface grammar was written (RFC 0028, RFC
0029). The grammar has no production for the binder form, reads `|` in a
type as a closure's type, and makes `::<` an error everywhere.
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md) fits the forms
into the grammar.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| G1 | How is `\|S: B\| Body` told from a closure's type? | (a) a binder form is an argument of a type's path only; after the closing bar, `->`, `,` or `>` means a closure's type and anything else a binder form; (b) a keyword or other mark before the bars; (c) decide by the name `Any` during parsing | (a) |
| G2 | How does the pattern name hidden types? | (a) `Any<T, _>(p)`, as type arguments are written everywhere; resolution, seeing `Any`, introduces the names; (b) keep `Any::<T>(p)`, the one place `::<` is legal; (c) names between bars, `Any<\|T, _\|>(p)`; (d) the pattern takes no names and another form names them | (a) |
| G3 | May an expression's type arguments hold a binder form, as in `Any<\|S: Show\| Box<S>>(e)`? | (a) yes; this changes how `h(a < b, \|x: u32\| x > (c))` parses, a valid program today; (b) no: the constructor is `Any(e)` with an expected type or an alias, and a generic call names such a type through an alias or an annotation | (b) |
| G4 | May names follow an alias in a pattern, `AnyShow<T>(p)`? | (a) no: an alias's angle brackets hold its own arguments; write `Any<T>(p)`; (b) yes, after the alias's own arguments | (a) |
| G5 | May a binder carry an attribute, such as `cfg`? | (a) no; (b) yes, as a generic parameter may | (a) |

## Log

### 2026-12-11

Raised with RFC 0057. G2 was put to the owner as a card on 2026-12-10
with options (a), (b) and (d); no answer yet. Nothing is decided.

### 2026-12-11, review

A fresh review of the first draft found:

1. binder forms in expression type arguments change the reading of
   `h(a < b, |x: u32| x > (c))`; the draft recommended allowing them.
   G3's recommendation is now (b) and the rule says the lookahead never
   reads one;
2. the pattern rule was conditioned on the name `Any`, which the parser
   cannot know. The rule now gives the parser's grammar (`_` among a
   pattern path's arguments) and what resolution does for each head;
3. the parser reads no type arguments in a pattern's path today, though
   chapter 30 allows them. The RFC now says so;
4. a binder form was grammatical in a default and a method call's
   arguments, which the rejection did not reach. The production is now
   on a type path's segment only;
5. "`Any` with no argument is rejected" contradicted `Any(e)` and
   `Any(p)`. It now says `Any` written as a type;
6. to 8. three examples did not isolate their rule; replaced;
9. the expression lookahead stops at `+`, `?` and `=`; moot with G3 (b);
10. `!` is the never type in a closure's entry; an empty binder list and
    a trailing comma were unstated. Stated, with examples;
11. "no attribute on a binder" was prose only. Now in the rule, with G5;
12. `Any::<S>(b)` does not get the `::<` error in a pattern today. Stated
    as build work;
13. 21 decided examples write `Any::<`, not 13;
14. parser rejections did not carry their stage. The RFC's Diagnostics
    row now says which stage owns each error; the examples gain
    `"stage": "syntax"` in the build, because the repository check
    compares a staged message with today's parser;
15. the chapter list called the RFC proposed.

New alternative recorded: names between bars in the pattern (G2 (c)).
The revised text has not been reviewed again.
