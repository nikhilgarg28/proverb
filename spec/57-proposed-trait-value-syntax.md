# 57. Proposed: how trait values are written (RFC 0057)

**Every rule in this chapter is proposed by
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md), which is proposed.
None is accepted and none is implemented.** If accepted,
`syntax.any.type` joins `syntax.type` in chapter 30, `syntax.any.pattern`
joins `syntax.pattern` there, and chapters 23 and 25 are respelled as the
RFC's revised rules say.

r[syntax.any.type]
A trait value type is written `Any<|S: B| -> Body>`: the one type
argument of `Any` has the form of a closure's type with a result. The
production of a closure's type in `syntax.type` becomes:

```
type1       = .. | `|` list((name `:`)? bounds) `|` (`->` type)?
```

An entry takes no attribute. It is read as bounds (`syntax.generics`),
whose paths may end with bindings; a `!` followed by `,` or `|` is the type `!`. The type
arguments that follow a name in an expression
(`syntax.expr.generic-args`) are read the same way. The parser does not
tell a trait value type's argument from a closure's type. Name
resolution does, by what the path before the `<` resolves to:

- the prelude's `Any`, written as a type or as a constructor with type
  arguments. It has exactly one argument, which has this form with a
  result. Each entry is a binder of `gen.any.type`: a name, `:` and at
  least one bound. There is at least one entry. The
  names are in scope in the bounds and in the result, which is the body.
  Anything else is rejected: no argument, several, an argument of
  another form, no result, no entry, an entry without a name.
- anything else. The form is a closure's type, and each entry is one
  type: an entry with a second bound, with `?` or `!` before a type, or
  with a binding is rejected.

r[syntax.any.pattern]
In a pattern, `<` after a segment of a path always begins its arguments,
and the last segment may write `_` among them:

```
pattern-path = `::`? (segment `::`)* last-segment
last-segment = (name | `Self`) pat-args?
pat-args     = `<` list(generic-arg | `_`) `>`
```

When the path resolves to the prelude's `Any` and a parenthesized pattern
follows, the arguments are names for the hidden types and logical values
(`gen.any.destructure`), not types: each is one name or `_`, one for each
binder in order, and `Any(p)` names none. Name resolution rejects
anything else there, a type with arguments, a path of several segments or
a literal, and introduces each name (`gen.any.destructure.fresh`). When
the path resolves to anything else, an alias of a trait value type
included, the arguments are that name's own type arguments as in any
path, a `_` among them is rejected by name resolution, and the pattern
names no hidden type. `::` before the `<` is the error of
`syntax.expr.generic-args`, reported by the parser.
