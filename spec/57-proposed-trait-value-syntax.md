# 57. Proposed: how trait values are written (RFC 0057)

**Every rule in this chapter is proposed by
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md), which is a draft.
None is accepted and none is implemented.** If accepted,
`syntax.any.type` joins `syntax.type` in chapter 30, `syntax.any.pattern`
joins `syntax.pattern` there, and chapter 23 is respelled as the RFC's
revised rules say.

r[syntax.any.type]
In a type, an argument of a path's segment may be a binder form:

```
segment     = (name | `Self` | `self` | `crate` | `super`) type-args?    -- in a path-type
type-args   = `<` list(generic-arg | binder-form) `>`
binder-form = `|` list(binder) `|` type
binder      = name `:` bounds
```

The list holds at least one binder; a trailing comma is allowed. A binder
has a name, a `:` and at least one bound, and takes no attribute. A `|`
that begins such an argument is read to its closing `|`, each entry as an
optional `name :` and then a type or bounds. If `->`, `,` or the `>` that
closes the arguments follows the closing `|`, it is a closure's type
(`syntax.type`), and an entry with more than one bound or a `?` is an
error. Otherwise a type follows and it is a binder form, and an entry
with no name is an error. These are errors of the parser.

A binder form is written nowhere else. Where a type is read outside the
arguments of a type's path, `|` begins a closure's type, and a type after
its closing `|` is an error of the parser that says a binder form is the
argument of `Any`. A parameter's default, the type arguments of a method
call and the type arguments after a name in an expression
(`syntax.expr.generic-args`) are not read as holding a binder form at any
depth: `Any<|S: Show| Box<S>>(e)` and `Vec<a, Any<|S: Show| Box<S>>>::new(..)`
are not type arguments followed by a call. A type that holds a binder
form is written in an expression through an alias, or left to an
annotation.

A binder form is the one argument of a type path that resolves to the
prelude's `Any` (`gen.any.type`). Name resolution rejects a binder form
as an argument of any other name, and rejects `Any` written as a type
with any other argument list or with none.

r[syntax.any.pattern]
In a pattern, the last segment of a path that is followed by `(` may
write `_` among its arguments:

```
pattern1    = .. | path pat-args? `(` list(attr* (pattern | `..`)) `)`
pat-args    = `<` list(generic-arg | `_`) `>`
```

When the path resolves to the prelude's `Any`, the arguments are names
for the hidden types and logical values (`gen.any.destructure`), not
types: each is one name or `_`, one for each binder in order, and
`Any(p)` names none. Name resolution rejects anything else there, a type
with arguments, a path of several segments or a literal, and introduces
each name (`gen.any.destructure.fresh`). When the path resolves to
anything else, an alias of a trait value type included, the arguments are
that name's own type arguments as in any path, a `_` among them is
rejected, and the pattern names no hidden type. `::` before the `<` is
the error of `syntax.expr.generic-args`, reported by the parser.
