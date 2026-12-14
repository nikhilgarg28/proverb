# How trait values are written

- **Kind:** decision
- **Status:** closed
- **Closed by:** the owner's acceptance of RFC 0057 on 2026-12-10, recorded on PR #176
- **Blocks:** RFC 0057; trait values in the parser, name resolution, type checking and elaboration (the surface slice of the trait values build)
- **Rules:** `syntax.any.type`, `syntax.any.pattern`, `syntax.type`, `gen.any.type`, `gen.any.construct`, `gen.any.destructure`, `gen.any.destructure.fresh`, `gen.any.held`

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
| G3 | May an expression's type arguments hold a binder form, as in `Any<\|S: Show\| Box<S>>(e)`? | (a) yes; this changes how `h(a < b, \|x: u32\| x > (c))` parses, a valid program today; (b) no: the constructor is `Any(e)` with an expected type or an alias, and a generic call names such a type through an alias or an annotation; `Vec<a, Any<\|S: Show\| Box<S>>>::new(..)` stays the syntax error it is today ("expected `;` after a `let`, found `,`") until a message is designed | (b) |
| G4 | May names follow an alias in a pattern, `AnyShow<T>(p)`? One decided example (`core-any/rehide-destructured.accept.json`, RFC 0022) writes `AnyShow::<S>(b)`. | (a) no: an alias's angle brackets hold its own arguments; write `Any<T>(p)`; that example's pattern is rewritten so, with the same verdict; (b) yes, after the alias's own arguments, `Node<a, S>(b)` | (a) |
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

### 2026-12-11, second review

A second fresh review, of the revised text, found:

1. a decided example names the hidden type after an alias
   (`core-any/rehide-destructured.accept.json`, `AnyShow::<S>(b)`), which
   G4 (a) rewrites; 22 examples write `::<` in a pattern, not 21. Now in
   G4 and the RFC;
2. "a type after a closure type's closing bar is an error" rejected
   programs that parse today (`|h: |u32|| -> u32`). A closure's type now
   ends as today and only a message changes; two examples that parse
   today pin it;
3. the pattern production gave `Any<S>(b)` two derivations. It now has
   its own path production;
4. the RFC and the chapter disagreed on defaults, and "at any depth" was
   undefined. A binder form is now read wherever a type is read as a
   type; only the reading ahead in an expression excludes it, up to
   where an expression begins;
5. the reading of entries before the form is known was underspecified
   (`!`, bindings, attributes, a lone name). Now stated;
6. a follower that begins no type chose the binder form. The binder form
   is now chosen exactly when the next token can begin a type;
7. `Any<u32>(e)`, and `_` before `{`, had no stated verdict. Stated;
8. no example for the expression that must not change. Added, with a
   trailing comma, a default and a cast, and constructor arguments;
9. process narration in the design text removed; `show_all::<T>` as a
   function's address is noted as a separate question.

The text after these changes has not been reviewed again.

### 2026-12-11, G2

The owner decided G2 (a) on the card: the pattern names hidden types as
`Any<T>(p)`, with no `::`. G1, G3, G4 and G5 remain open.

### 2026-12-10 (owner's evening), the arrow

The owner accepted G1 and G5 as recommended, was uneasy about G3 and G4,
and asked whether the type could be written with `->` like a closure. It
can, and the owner adopted it after asking whether anything else became
ambiguous: the type is `Any<|S: B| -> Body>`.

This replaces G1 and G3. The argument of `Any` is written as a closure's
type with a result; the parser does not tell them apart and name
resolution does. A binder form may be written in an expression's type
arguments after all, so `Any<|S: Show| -> Box<S>>(e)` is the constructor
with its type.

Probes against the parser of this branch, all with `proverb parse`:

- parse today: `let d = Any<|S: Show| -> Box<S>>(e);`,
  `Vec<a, Any<|S: Show| -> Box<S>>>::new(e)`, a type alias of the form,
  two binders with a tuple body, a closure's type as the body,
  `g<|x: u32| -> u32>(a)` as a call with type arguments;
- errors today, so allowing them changes no valid program:
  `|S: Show + ?Discard| -> ..` and `|S: Handler<Needs = Alive(k)>| -> ..`
  in a type, and `h(a < b, |x: A + B| -> C > (c))` and the same with a
  binding in an expression;
- an attribute on an entry is a parser error today and stays one (G5).

Standing: G1 (superseded by the arrow), G2 (a), G3 (superseded: allowed),
G5 (a) are decided. G4 is open; the owner asked to revisit it.

The RFC, chapter 57 and the examples were rewritten for the arrow. The
two fresh reviews above were of the arrowless text; the arrow text has
not had a fresh review.

### 2026-12-10 (owner's evening), names in a pattern

Revisiting G4 after the arrow, the owner chose `::<..>` for the names a
pattern introduces, after `Any` and after an alias: `Any::<S>(b)`,
`Node<a>::<S>(b)`. In a pattern `<..>` supplies type arguments and
`::<..>` introduces names; in an expression `::<` stays an error. The
owner asked whether match blocks get more cluttered: naming is optional,
and a pattern writes `::<..>` only where the arm needs the hidden type's
name.

This reverses the G2 decision of the same evening (`Any<T>(p)`), which
was made before aliases were considered, and keeps chapter 23's spelling
of the pattern and all 22 decided patterns, the alias-headed one
included. G2 and G4 are decided so. No question remains open.

### 2026-12-10, accepted

The owner accepted RFC 0057 ("Yep I accept it. You can proceed with
building it out"). Recorded on PR #176: the closure type's production in
chapter 30, the arrow in chapters 7, 23 and 25, the constructor and alias
sentences of `gen.any.construct` and `gen.any.destructure`, and the 96
decided examples respelled with the arrow. Expected messages that print
a trait value type are respelled with it; no verdict changes.
