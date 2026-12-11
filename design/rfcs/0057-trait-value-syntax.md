# RFC 0057: How trait values are written

- **Status:** draft
- **Issue:** issues/trait-value-syntax.md
- **Supersedes:** none

## Summary

RFC 0012 chose how trait values look: the type `Any<|S: B| Body>`, the
constructor `Any(e)` and the pattern `Any::<T>(p)`. It was accepted
before the surface grammar (RFC 0028) and the pattern chapter (RFC 0029)
were written, and those give the forms no production. This RFC fits them
in:

- `|S: B| Body` is a new kind of argument of a type's path, a *binder
  form*. It is told from a closure's type by what follows the closing
  bar. It is not read in an expression's type arguments.
- The pattern names hidden types as `Any<T, _>(p)`. The accepted grammar
  makes `::<` an error everywhere, so `Any::<T>(p)` is respelled.

It adds `syntax.any.type` and `syntax.any.pattern`, and respells
`gen.any.destructure`, `gen.any.destructure.fresh` and the example of
`gen.any.held`. No rule about what a trait value means changes, and the
constructor stays as chapter 23 has it. Accepting it authorizes the
proposed chapter 57, its 19 package examples and the respelling of the 21
decided examples that write `Any::<`. Nothing has run: three examples
parse today, and the others are paper source marked `unparsed`.

## Motivation

```
trait Show { fn show(&self) -> u32; }
type AnyShow = Any<|S: Show| Box<S>>;

fn twice(d: &AnyShow) -> u32 {
    let Any::<S>(b) = d;          // chapter 23 today
    <S as Show>::show(b) + b.show()
}
```

Under the accepted grammar this program does not parse, twice over:

1. In a type, `|` begins a closure's type, `|x: A, B| -> C`
   (`syntax.type`). `|S: Show|` reads as a closure's type with one
   parameter, and `Box<S>` after it is an error.
2. `::<` is an error with a fix that removes the `::`
   (`syntax.expr.generic-args`): type arguments follow the name directly,
   `id<u32>(a)`.

## Design

### The binder form

```
type AnyShow  = Any<|S: Show| Box<S>>;
type Node<a>  = Any<|S: Show + ?Discard, b: AllocId| (BoxIn<a, S>, BoxIn<b, u8>)>;
fn all<a: AllocId>(v: &Vec<a, Any<|S: Show| Box<S>>>) -> u32 { .. }
```

```
type-args   = `<` list(generic-arg | binder-form) `>`     -- on a segment of a path-type
binder-form = `|` list(binder) `|` type
binder      = name `:` bounds
```

A binder is written as a generic parameter is, with its `:` and at least
one bound required (`gen.any.type` asks each hidden type for a trait and
each logical binder for its type). It takes no attribute (so no `cfg`),
no default and no `const`. The list is not empty.

**Telling it from a closure's type.** Both begin with `|`, and a closure's
parameter may also be `name: type`, so the bars' contents do not decide.
What follows the closing bar does. As an argument of a type's path, a
closure's type is followed by `->` and its result, by `,`, or by the
closing `>`; the reviewer checked this against the parser for defaults,
bindings and bounds too. A binder form is followed by its body, a type,
and no type begins with `->`, `,` or `>`. So the parser reads to the
closing bar, each entry as an optional `name :` and then a type or
bounds, looks at one token, and then checks the entries against the form
it chose: a closure's parameter has one type; a binder has a name and no
attribute. These checks are errors, not a reason to read the text
another way. There is no backtracking.

**Only in a type's path.** Elsewhere a type can be followed by many
things, some of them names: a result type `-> |u32|` is followed by
`needs`. So outside the arguments of a type's path `|` always begins a
closure's type, and a type after its closing bar is reported as a
misplaced binder form.

**Not in an expression.** The type arguments after a name in an
expression are found by lookahead (`syntax.expr.generic-args`), and a
binder form there would change programs that are valid today:

```
h(a < b, |x: u32| x > (c));      // two arguments: a comparison and a closure
```

If the lookahead read binder forms, `a<b, |x: u32| x>(c)` would be a
call with type arguments. So the lookahead never reads one, at any
depth, and neither do a method call's type arguments or a parameter's
default written directly (`T = |S: B| X` is not a type's path). The cost:
`Any<|S: Show| Box<S>>(e)` and `Vec<a, Any<|S: Show| Box<S>>>::new(..)`
are not written. The constructor is `Any(e)` with an expected type or an
alias, as `gen.any.construct` already says, and a generic call takes the
type from an annotation or names it through an alias:

```
let d: AnyShow = Any(Box::new(p));
let d = AnyShow(Box::new(p));
let v: Vec<a, AnyShow> = Vec::new(alloc);
```

**Only on `Any`.** `Any` is a name in the prelude, not a keyword
(`gen.any.type`), and a `use` may rename it, so the parser cannot know
which name a binder form follows. The grammar accepts it as an argument
of any type path. Name resolution rejects it on every name but the
prelude's `Any`, and rejects `Any` written as a type with any other
argument list or with none. (`Any(e)` and `Any(p)` are not `Any` written
as a type.)

### The pattern

```
let Any(b) = d;                   // no names
let Any<S>(b) = &d;               // names the hidden type
let Any<_, a>(pair) = h;          // names the second binder only
match e { Shape::Dyn(Any<S>(b)) => .., _ => .. }
```

```
pattern1    = .. | path pat-args? `(` list(attr* (pattern | `..`)) `)`
pat-args    = `<` list(generic-arg | `_`) `>`
```

The parser reads angle brackets after the last segment of a pattern's
path as type arguments in which `_` may also stand. It does not know
whether the path is `Any`. Name resolution does:

- the path resolves to the prelude's `Any`: each argument is one name or
  `_`, one for each binder in order. The names are introduced
  (`gen.any.destructure.fresh`), not looked up. A type with arguments, a
  path of several segments or a literal there is an error.
- the path resolves to anything else: the arguments are type arguments
  as in any path, and a `_` is an error. An alias of a trait value type
  is such a path: `Node<a>(b)` is a pattern of the type `Node<a>` and
  names no hidden type. To name one, write `Any<S>(b)`; the scrutinee
  gives the type.

So a user's own type named `Any`, which shadows the prelude's, reads
`Any<T>(p)` as its own pattern with the type argument `T`.

Chapter 30's `path` production already allows type arguments in a
pattern's path, but the parser does not read them yet (`let Any<S>(b)`
and `Opt<u32>::Some(b)` are both errors today). Building this rule
builds that. `Any::<S>(b)` must give the `::<` error and its fix; the
pattern parser does not do that yet either.

## Rules

| Rule | Examples |
|---|---|
| `syntax.any.type` | `litmus-packages/trait-value-syntax/binder-form.accept.json`, `litmus-packages/trait-value-syntax/several-binders.accept.json`, `litmus-packages/trait-value-syntax/nested-in-argument.accept.json`, `litmus-packages/trait-value-syntax/closure-type-argument.accept.json`, `litmus-packages/trait-value-syntax/binder-without-bound.reject.json`, `litmus-packages/trait-value-syntax/no-binders.reject.json`, `litmus-packages/trait-value-syntax/attribute-on-binder.reject.json`, `litmus-packages/trait-value-syntax/closure-entry-with-bounds.reject.json`, `litmus-packages/trait-value-syntax/binder-form-outside-argument.reject.json`, `litmus-packages/trait-value-syntax/binder-form-on-other-type.reject.json`, `litmus-packages/trait-value-syntax/any-with-plain-argument.reject.json`, `litmus-packages/trait-value-syntax/two-binder-forms.reject.json`, `litmus-packages/trait-value-syntax/arrow-after-bars.reject.json` |
| `syntax.any.pattern` | `litmus-packages/trait-value-syntax/names-after-any.accept.json`, `litmus-packages/trait-value-syntax/underscore-name.accept.json`, `litmus-packages/trait-value-syntax/alias-own-arguments.accept.json`, `litmus-packages/trait-value-syntax/underscore-after-alias.reject.json`, `litmus-packages/trait-value-syntax/double-colon-before-names.reject.json`, `litmus-packages/trait-value-syntax/type-as-name.reject.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `gen.any.destructure` | "`Any::<T>(p)`" becomes "`Any<T>(p)`" (`syntax.any.pattern`). |
| `gen.any.destructure.fresh` | "A name in `Any::<..>`" becomes "A name in `Any<..>`". |
| `gen.any.held` | Its example writes `let Any<S>(b) = h;`. |

The 21 decided examples under `litmus-packages/trait-values/` (13) and
`litmus-packages/core-any/` (8) that write `Any::<` are respelled when
this RFC is accepted, with no change of verdict or message. They are
paper source today, and this PR leaves them and chapter 23 as they are.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond the spelling. What `Any<..>` means is chapter 23's. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | The parser decides with one token after the closing bar. Resolution, not the parser, ties the binder form and the pattern's names to `Any`. |
| C interoperability | None. |
| Diagnostics | Parser: a binder with no bound, with no name or with an attribute; an empty binder list; a closure's parameter with bounds; a binder form outside a type's path; `::<` in a pattern. Resolution: a binder form on a name other than `Any`; `Any` as a type without exactly one; something other than a name or `_` after `Any` in a pattern; `_` after another name. Codes are assigned in the build. |
| Trust model and Lean model | None in the core. The Lean models of the parser and of resolution gain the forms with the build. |
| Expressions | No expression changes its reading: the lookahead for type arguments does not read binder forms. `Any<\|S: Show\| Box<S>>(e)` reads as comparisons and a closure, as today, and is rejected as that. A message that points at the alias or annotation is diagnostics work; it has no example here because its text is not designed. |
| `Some` | The static form RFC 0012 reserves, `Some<\|S: B\| Body>`, would use the same binder form; its own RFC decides. |

## Alternatives

- **A mark before the bars**, such as `Any<for |S: Show| Box<S>>`. No
  lookahead, and it could be read in expressions too, but it changes the
  spelling the owner chose in RFC 0012.
- **Decide by the name `Any` in the parser.** Breaks when `Any` is
  renamed or shadowed, and makes the grammar depend on resolution.
- **Binder forms in expressions too**, so `Any<|S: Show| Box<S>>(e)` is
  the constructor with its type. It changes how
  `h(a < b, |x: u32| x > (c))` parses, a valid program today.
- **Keep `Any::<T>(p)`** as the one place `::<` is legal. Two spellings
  of type arguments, and the fix-it for `::<` would be wrong here.
- **Names between bars in the pattern**, `Any<|S, a|>(p)`. It does not
  look like type application, so the reader is not asked whether `S` is
  used or introduced, and the parser needs no `_` among type arguments.
  It is heavier to write and is a third meaning for bars.
- **No names in the pattern**, with a separate form to name hidden
  types. New design for something the pattern already does.
- **Names after an alias**, `AnyShow<T>(p)`. Ambiguous with the alias's
  own arguments when it has parameters.

## Prior art

Rust tells closures from the `|` operators by position and has no binder
types of this shape; its `for<'a>` binder uses a keyword. Rust decides
whether a name in a pattern binds or refers to a constant during
resolution, as this RFC does for the names after `Any`. Swift writes
`any P` and `some P` with keywords and opens existentials implicitly.
The closure-like binder is RFC 0012's choice.

## Unresolved questions

The owner's choices are G1 to G5 on
[trait-value-syntax](../../issues/trait-value-syntax.md); each blocks the
surface slice of the trait values build. Recommendations: G1 (a) decide
after the closing bar, in a type's path only; G2 (a) `Any<T, _>(p)`;
G3 (b) no binder form in an expression; G4 (a) no names after an alias;
G5 (a) no attribute on a binder.

A fresh review (2026-12-11) found 15 problems in the first draft; the
issue log lists them and what changed. The revised text has not been
reviewed again.

Not covered by an example: `Any` renamed by `use .. as`, a qualified path
to the prelude's `Any`, and a user's type that shadows `Any`, because how
the prelude's names are written in a path is not this RFC's; and the
message for a binder form written in an expression.

Tuple structs (RFC 0025) are not accepted. The constructor call and the
pattern `path(p)` are already in the grammar for enum variants, so this
RFC does not depend on it; examples that declare a tuple struct do.

Build sequence after acceptance: the parser and its Lean model; name
resolution; type checking of `gen.any.*`; elaboration to the core forms
of chapter 25. Each is checked against the examples here and in
`litmus-packages/trait-values/`, which stop being paper source as their
syntax is built.
