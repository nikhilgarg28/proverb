# RFC 0057: How trait values are written

- **Status:** proposed
- **Issue:** issues/trait-value-syntax.md
- **Supersedes:** none

## Summary

RFC 0012 chose how trait values look: the type `Any<|S: B| Body>`, the
constructor `Any(e)` and the pattern `Any::<T>(p)`. It was accepted
before the surface grammar (RFC 0028) and the pattern chapter (RFC 0029)
were written, and those give the forms no production. This RFC fits them
in, with two changes of spelling that the owner decided on 2026-12-10:

- the type gains an arrow, `Any<|S: B| -> Body>`. Its argument is then
  written exactly as a closure's type with a result, which the parser
  already reads in types and in expressions. Name resolution, seeing it
  under `Any`, reads the entries as hidden types.
- the pattern names hidden types as `Any<T, _>(p)`. The accepted grammar
  makes `::<` an error everywhere.

It adds `syntax.any.type` and `syntax.any.pattern`, revises the closure
type's production in `syntax.type`, and respells `gen.any.type`,
`gen.any.construct`, `gen.any.destructure`, `gen.any.destructure.fresh`,
the example of `gen.any.held` and the surface types written in chapter
25. No rule about what a trait value means changes. Accepting it
authorizes the proposed chapter 57, its 22 package examples and the
respelling of the 96 decided examples that write a trait value type.
Nothing has run: 12 examples parse today, and the others are paper
source marked `unparsed`.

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

### The type

```
type AnyShow  = Any<|S: Show| -> Box<S>>;
type Node<a>  = Any<|S: Show + ?Discard, b: AllocId| -> (BoxIn<a, S>, BoxIn<b, u8>)>;
fn all(v: &List<Any<|S: Show| -> Box<S>>>) -> u32 { .. }
let d = Any<|S: Show| -> Box<S>>(Box::new(p));
let v = Vec<a, Any<|S: Show| -> BoxIn<a, S>>>::new(al);
```

With the arrow, the argument of `Any` has the form of a closure's type
with a result. It reads as what it is: for a hidden `S: Show`, a
`Box<S>`. The parser needs no way to tell the two apart, and does not
try. All of the lines above but the second parse today, in types and in
the type arguments of an expression, because `g<|x: u32| -> u32>(a)`
already does.

The one addition to the grammar is what may stand between the bars. A
closure's parameter is `(name :)? type`; a binder is `name : bounds`,
with `+`, `?Discard` and bindings such as `Handler<Needs = Alive(k)>`.
So the entry becomes `(name :)? bounds`:

```
type1 = .. | `|` list((name `:`)? bounds) `|` (`->` type)?
```

A second bound, a `?` and a binding between the bars are parse errors
today, in a type and in the type arguments of an expression (the
read-ahead of `syntax.expr.generic-args` stops at them). Allowing them
therefore changes how no valid program reads. An entry takes no
attribute, as today; `cfg` must not change a type's shape.

**Name resolution tells the two apart**, by the path before the `<`:

- it resolves to the prelude's `Any`: the one argument has this form
  with a result. Each entry is a binder with a name and at least one
  bound; there is at least one. The names are in scope in the bounds and
  the body. `Any<|S: Show|>`, `Any<|Show| -> Box<u8>>`, `Any<Box<u32>>`
  and `Any<|| -> Box<u8>>` are rejected.
- anything else: the form is a closure's type, and each entry is one
  type. `Wrap<|x: Show + Send| -> u32>` is rejected.

`Any` is a name in the prelude, not a keyword, so resolution is the
earliest stage that can know. The consequence is that some mistakes a
parser could have caught are reported one stage later:
`Any<|x: u32| -> u8>` parses, and resolution says that `u32` is not a
trait.

### The constructor

```
let d: AnyShow = Any(Box::new(p));                 // expected type
let d = AnyShow(Box::new(p));                      // alias
let d = Any<|S: Show| -> Box<S>>(Box::new(p));     // the type, written
```

The third form falls out of the grammar. `gen.any.construct` gains a
sentence saying that it needs no expected type.

### The pattern

```
let Any(b) = d;                   // no names
let Any<S>(b) = &d;               // names the hidden type
let Any<_, a>(pair) = h;          // names the second binder only
match e { Shape::Dyn(Any<S>(b)) => .., _ => .. }
```

```
pattern-path = `::`? (segment `::`)* last-segment
last-segment = (name | `Self`) pat-args?
pat-args     = `<` list(generic-arg | `_`) `>`
```

In a pattern, `<` after a segment always begins its arguments; there is
no comparison to confuse it with. The parser reads the arguments of the
last segment as type arguments in which `_` may also stand, whatever
follows the path. It does not know whether the path is `Any`. Name
resolution does:

- the path resolves to the prelude's `Any`: each argument is one name or
  `_`, one for each binder in order. The names are introduced
  (`gen.any.destructure.fresh`), not looked up. A type with arguments, a
  path of several segments or a literal there is an error.
- the path resolves to anything else: the arguments are type arguments
  as in any path, and a `_` is an error. An alias of a trait value type
  is such a path: `Node<a>(b)` is a pattern of the type `Node<a>` and
  names no hidden type. To name one, write `Any<S>(b)`; the scrutinee
  gives the type. (This is G4, which is open.)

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
| `syntax.any.type` | `litmus-packages/trait-value-syntax/arrow-form.accept.json`, `litmus-packages/trait-value-syntax/binding-in-bound.accept.json`, `litmus-packages/trait-value-syntax/closure-type-argument.accept.json`, `litmus-packages/trait-value-syntax/constructor-with-type.accept.json`, `litmus-packages/trait-value-syntax/in-expression-arguments.accept.json`, `litmus-packages/trait-value-syntax/nested-in-argument.accept.json`, `litmus-packages/trait-value-syntax/several-binders.accept.json`, `litmus-packages/trait-value-syntax/trailing-comma.accept.json`, `litmus-packages/trait-value-syntax/any-with-plain-argument.reject.json`, `litmus-packages/trait-value-syntax/attribute-on-binder.reject.json`, `litmus-packages/trait-value-syntax/bounds-in-closure-type.reject.json`, `litmus-packages/trait-value-syntax/constructor-plain-argument.reject.json`, `litmus-packages/trait-value-syntax/entry-without-name.reject.json`, `litmus-packages/trait-value-syntax/no-binders.reject.json`, `litmus-packages/trait-value-syntax/no-result.reject.json`, `litmus-packages/trait-value-syntax/two-arguments.reject.json` |
| `syntax.any.pattern` | `litmus-packages/trait-value-syntax/alias-own-arguments.accept.json`, `litmus-packages/trait-value-syntax/names-after-any.accept.json`, `litmus-packages/trait-value-syntax/underscore-name.accept.json`, `litmus-packages/trait-value-syntax/double-colon-before-names.reject.json`, `litmus-packages/trait-value-syntax/type-as-name.reject.json`, `litmus-packages/trait-value-syntax/underscore-after-alias.reject.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `syntax.type` | The closure type's production is `\|` list((name `:`)? bounds) `\|` (`->` type)?, with the entries checked by name resolution as `syntax.any.type` says. |
| `gen.any.type` | "`Any<\|S: B\| Body>`" becomes "`Any<\|S: B\| -> Body>`", and its two examples gain the arrow. |
| `gen.any.construct` | After "`AnyShow(e)`." add: "`Any` written with its type argument, `Any<\|S: Show\| -> Box<S>>(e)`, is the constructor of that type and needs no expected type." |
| `gen.any.destructure` | "`Any::<T>(p)`" becomes "`Any<T>(p)`" (`syntax.any.pattern`). |
| `gen.any.destructure.fresh` | "A name in `Any::<..>`" becomes "A name in `Any<..>`". |
| `gen.any.held` | Its text and example write `Any<\|S: B\| -> Held<Body>>` and `let Any<S>(b) = h;`. |

Every other place chapters 7, 23 and 25 write a surface trait value type
gains the arrow. The core's own notation in chapters 13 and 25,
`Any<|S: I + .., a: A| T>` with `open` and `Any<..>[C..; t..](o)`, is
not surface syntax and does not change; the core printer and its 33
fixtures stay as they are.

The 96 decided examples under `litmus-packages/trait-values/` (68) and
`litmus-packages/core-any/` (28) write a trait value type and are
respelled with the arrow when this RFC is accepted; the 22 of them that
write `::<` in a pattern lose the `::`. No verdict or message changes.
They are paper source today, and this PR leaves them and the accepted
chapters as they are. One of them,
`litmus-packages/core-any/rehide-destructured.accept.json` (RFC 0022),
writes the names after an alias, `let AnyShow::<S>(b) = d;`; what it
becomes is G4.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond the spelling. What `Any<..>` means is chapter 23's. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | The parser gains nothing but bounds between a closure type's bars. Resolution ties the form and the pattern's names to `Any`; it resolves the path before its arguments. |
| C interoperability | None. |
| Diagnostics | Parser: `::<` in a pattern. Resolution: `Any` without exactly one argument of the form; no result; no entry; an entry without a name; bounds or a binding in a closure's type that is not under `Any` (a parser error today, reported one stage later); something other than a name or `_` after `Any` in a pattern; `_` after another name. Codes are assigned in the build. |
| Trust model and Lean model | None in the core. The Lean models of the parser and of resolution gain the forms with the build. |
| Expressions | No valid expression changes its reading: the read-ahead for type arguments already takes a closure's type with a result, and the bounds it newly takes between bars are errors today. |
| `Some` | The static form RFC 0012 reserves would be written `Some<\|S: B\| -> Body>`; its own RFC decides. |

## Alternatives

- **No arrow**, `Any<|S: Show| Box<S>>`, RFC 0012's spelling and this
  RFC's first proposal. The parser must tell it from a closure's type by
  the token after the closing bar, and it cannot be read in an
  expression's type arguments at all: `h(a < b, |x: u32| x > (c))`, a
  comparison and a closure today, would become type arguments. So
  `Any<|..| ..>(e)` and `Vec<a, Any<|..| ..>>::new()` could not be
  written. The owner chose the arrow for this reason.
- **A mark before the bars**, such as `Any<for |S: Show| Box<S>>`.
  Unambiguous, but a new use of a keyword and further from closures.
- **Decide by the name `Any` in the parser.** Breaks when `Any` is
  renamed or shadowed, and makes the grammar depend on resolution.
- **Bounds between bars only directly under a type argument**, so that
  `|x: A + B|` elsewhere stays a parser error. A special case in the
  grammar to keep one message a stage earlier.
- **Keep `Any::<T>(p)`** as the one place `::<` is legal. The owner
  chose `Any<T>(p)`; G4 may revisit it for aliases.
- **Names between bars in the pattern**, `Any(|S| b)`. Bars in a
  pattern are alternatives (RFC 0029).
- **No names in the pattern**, with a separate form to name hidden
  types. New design for something the pattern already does.

## Prior art

Rust has no binder types of this shape; its `for<'a>` binder uses a
keyword, and `dyn Trait` hides one type implicitly. Rust decides whether
a name in a pattern binds or refers to a constant during resolution, as
this RFC does for the names after `Any`. Swift writes `any P` and
`some P` with keywords and opens existentials implicitly. Type theory
writes an existential as a function from the hidden type to the body,
which is how the arrow form reads.

## Unresolved questions

Decided by the owner (see the issue log): the arrow (G1 and G3 fall
away), `Any<T>(p)` (G2), no attribute on a binder (G5). Open: G4, names
after an alias, on
[trait-value-syntax](../../issues/trait-value-syntax.md); it blocks the
pattern half of the surface slice.

Two fresh reviews (2026-12-11) examined the earlier, arrowless text. The
arrow form has been checked against the parser by hand (the issue log
lists the probes) but not by a fresh review.

Not covered by an example: `Any` renamed by `use .. as`, a qualified path
to the prelude's `Any`, and a user's type that shadows `Any`, because how
the prelude's names are written in a path is not this RFC's.

Three decided examples write `show_all::<T>` in an expression with no
call after it (`trait-values/fn-address-*`, `core-any/fn-address-at-opened`).
That is also `::<`, and `show_all<T>` with no `(` is not type arguments
under `syntax.expr.generic-args`. How a function's address is written
with type arguments is a separate question, not this RFC's.

Tuple structs (RFC 0025) are not accepted. The constructor call and the
pattern `path(p)` are already in the grammar for enum variants, so this
RFC does not depend on it; examples that declare a tuple struct do.

Build sequence after acceptance: the parser and its Lean model; name
resolution; type checking of `gen.any.*`; elaboration to the core forms
of chapter 25. Each is checked against the examples here and in
`litmus-packages/trait-values/`, which stop being paper source as their
syntax is built.
