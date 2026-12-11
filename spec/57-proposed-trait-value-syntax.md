# 57. Proposed: how trait values are written (RFC 0057)

**Every rule in this chapter is proposed by
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md). None is accepted
and none is implemented.** If accepted, `syntax.any.type` joins
`syntax.type` in chapter 30, `syntax.any.pattern` joins `syntax.pattern`
there, and chapter 23 is respelled as the RFC's revised rules say.

r[syntax.any.type]
A type argument may be a binder form:

```
generic-arg = .. | `|` list(binder) `|` type
binder      = name `:` bounds
```

The list holds at least one binder, and each binder has a `:` and at
least one bound. A `|` that begins a type argument is read to its closing
`|`. If `->`, `,` or the `>` that closes the arguments follows, it is a
closure's type (`syntax.type`); otherwise a type follows and it is a
binder form. A binder form is written nowhere else: where a type is read
outside a type argument, `|` always begins a closure's type, and a type
after its closing `|` is an error that says a binder form is a type
argument of `Any`. In an expression, the type arguments that follow a
name (`syntax.expr.generic-args`) are read the same way. A binder form is
the one type argument of `Any` (`gen.any.type`); as an argument of any
other name it is rejected when the name is resolved, and `Any` with any
other argument or with none is rejected there too.

r[syntax.any.pattern]
In a pattern, the arguments written after `Any` are names for the hidden
types and logical values (`gen.any.destructure`), not types:

```
pattern1    = .. | path `(` list(attr* (pattern | `..`)) `)`    -- as today
any-names   = `<` list(name | `_`) `>`                          -- after `Any`
```

`Any<T, _>(p)` gives one name or `_` for each binder, in order;
`Any(p)` names none. Anything else between the angle brackets, a type
with arguments, a path, a literal or a binder form, is rejected. The
names are written only on `Any`: after an alias of a trait value type,
angle brackets hold the alias's own type arguments as in any path, and
the pattern names no hidden type. `::` before the `<` is the error of
`syntax.expr.generic-args`, as everywhere.
