# 57. How trait values are written (RFC 0057)

**Every rule in this chapter is from
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md), which the owner
accepted on 2026-12-10. None is implemented yet.** When it is built,
`syntax.any.type` joins `syntax.type` in chapter 30 and
`syntax.any.pattern` joins `syntax.pattern` there. The closure type's
production in chapter 30 and the spellings in chapters 7, 23 and 25
already follow it.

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
  arguments, or the prelude's `Some`, written as a type
  ([gen.some.type](23-trait-values.md)). It has exactly one argument, which has this form with a
  result. Each entry is a binder of `gen.any.type`: a name, `:` and at
  least one bound. There is at least one entry. The
  names are in scope in the bounds and in the result, which is the body.
  Anything else is rejected: no argument, several, an argument of
  another form, no result, no entry, an entry without a name.
- anything else. The form is a closure's type, and each entry is one
  type: an entry with a second bound, with `?` or `!` before a type, or
  with a binding is rejected.

r[syntax.any.pattern]
In a pattern, `::<..>` after a path and before a parenthesized pattern
introduces names for hidden types and logical values:

```
pattern1    = .. | path any-names? `(` list(attr* (pattern | `..`)) `)`
any-names   = `::` `<` list(name | `_`) `>`
```

Each entry is one name or `_`; anything else between the angle brackets
is an error of the parser. The path names a trait value type: the
prelude's `Any`, or an alias of a trait value type with the alias's own
type arguments, `Node<a>::<S>(b)`. There is one entry for each binder, in
order, and each name is introduced (`gen.any.destructure`,
`gen.any.destructure.fresh`). `Any(p)` and `Node<a>(p)` name none. After
any other path `::<..>` is rejected. Angle brackets directly after a
segment of a pattern's path hold type arguments as in any path, never new
names: `Any<S>(p)` is rejected, with a message that gives `Any::<S>(p)`.
In an expression `::<` remains the error of `syntax.expr.generic-args`.
