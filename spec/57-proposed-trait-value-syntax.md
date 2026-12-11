# 57. Proposed: how trait values are written (RFC 0057)

**Every rule in this chapter is proposed by
[RFC 0057](../design/rfcs/0057-trait-value-syntax.md), which is proposed.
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

The list holds at least one binder; a trailing comma is allowed. A `|`
that begins an argument of a type's path is read to its closing `|`. Each
entry between the bars is read as attributes, an optional `name :`, and
then bounds (`syntax.generics`), whose paths may end with bindings; a `!`
followed by `,` or `|` is the type `!`. Then one token decides. If the
token after the closing `|` can begin a type, the argument is a binder
form and that type is its body. Otherwise it is a closure's type
(`syntax.type`), which `->` and a result may follow. The entries are then
checked against the form, and each failure is an error of the parser, not
a reason to read the argument the other way:

- in a closure's type, an entry is one type: a second bound, a `?`, a `!`
  before a type, or a binding (`P0022`) is an error;
- in a binder form, an entry is `name : bounds` with no attribute. An
  entry that is one name alone needs a bound; any other entry without
  `name :` needs a name.

A binder form is read only there. Everywhere else a type is read, `|`
begins a closure's type, which ends as it does today; where a type then
follows the closing `|` and nothing can take it, the error says that a
binder form is the argument of `Any`.

Wherever a type is read as a type, a path in it may hold a binder form:
in a declaration, an annotation, a parameter's default, after `as`, and
in a qualified path. The type arguments that follow a name or `.name` in
an expression (`syntax.expr.generic-args`) are different: they are found
by reading ahead, and that reading takes no binder form, neither as an
argument nor inside the arguments of a type among them, up to where an
expression begins (a block or an array's length). So
`Any<|S: Show| Box<S>>(e)` and `Vec<a, Any<|S: Show| Box<S>>>::new(..)`
are not type arguments followed by a call. Such a type is named through
an alias or given by an annotation.

A binder form is the one argument of a type path that resolves to the
prelude's `Any` (`gen.any.type`). Name resolution rejects a binder form
as an argument of any other name, rejects `Any` written as a type with
any other argument list or with none, and rejects type arguments on `Any`
written as a constructor in an expression.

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
