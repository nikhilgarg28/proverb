# How trait values are written

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0057; trait values in the parser, name resolution, type checking and elaboration (the surface slice of the trait values build)
- **Rules:** `syntax.any.type`, `syntax.any.pattern`, `gen.any.construct`, `gen.any.destructure`, `gen.any.destructure.fresh`, `gen.any.held`

## Scope

RFC 0012 chose the spellings `Any<|S: B| Body>`, `Any(e)` and
`Any::<T>(p)` before the surface grammar was written (RFC 0028, RFC
0029). The grammar has no production for the binder form, reads `|` in a
type as a closure's type, and makes `::<` an error everywhere.
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md) fits the three
forms into the grammar.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| G1 | How is `\|S: B\| Body` told from a closure's type? | (a) a binder form is a type argument only; after the closing bar, `->`, `,` or `>` means a closure's type and anything else a binder form; (b) a keyword or other mark before the bars; (c) decide by the name `Any` during parsing | (a) |
| G2 | How does the pattern name hidden types? | (a) `Any<T, _>(p)`, as type arguments are written everywhere; (b) keep `Any::<T>(p)`, the one place `::<` is legal; (c) the pattern takes no names and another form names them | (a) |
| G3 | May the constructor write its type, `Any<\|S: Show\| Box<S>>(e)`? | (a) yes, as any name in an expression takes type arguments; (b) no, only `Any(e)` with an expected type, or an alias | (a) |
| G4 | May names follow an alias in a pattern, `AnyShow<T>(p)`? | (a) no: an alias's angle brackets hold its own arguments; write `Any<T>(p)`; (b) yes, after the alias's own arguments | (a) |

## Log

### 2026-12-11

Raised with RFC 0057. G2 was put to the owner as a card on 2026-12-10;
no answer yet. Nothing is decided.
