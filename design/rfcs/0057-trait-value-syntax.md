# RFC 0057: How trait values are written

- **Status:** draft
- **Issue:** issues/trait-value-syntax.md
- **Supersedes:** none

## Summary

RFC 0012 chose how trait values look: the type `Any<|S: B| Body>`, the
constructor `Any(e)` and the pattern `Any::<T>(p)`. It was accepted
before the surface grammar (RFC 0028) and the pattern chapter (RFC 0029)
were written, and those give the three forms no production. This RFC
fits them in:

- `|S: B| Body` is a new kind of type argument, a *binder form*. It is
  told from a closure's type by what follows the closing bar.
- The pattern names hidden types as `Any<T, _>(p)`. The accepted grammar
  makes `::<` an error everywhere, so `Any::<T>(p)` is respelled.
- The constructor may write its type, `Any<|S: Show| Box<S>>(e)`, as any
  name in an expression takes type arguments.

It adds `syntax.any.type` and `syntax.any.pattern`, and respells
`gen.any.construct`, `gen.any.destructure`, `gen.any.destructure.fresh`
and the example of `gen.any.held`. No rule about what a trait value means
changes. Accepting it authorizes the proposed chapter 57, its 15 package
examples and the respelling of the 13 decided examples that write
`Any::<`. Nothing has run: the examples are paper source, marked
`unparsed`.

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
generic-arg = .. | `|` list(binder) `|` type
binder      = name `:` bounds
```

A binder is written as a generic parameter is, with its `:` and at least
one bound required (`gen.any.type` asks each hidden type for a trait and
each logical binder for its type). It takes no attribute, no default and
no `const`.

**Telling it from a closure's type.** Both begin with `|`, and a closure's
parameter may also be `name: type`, so the bars' contents do not decide.
What follows the closing bar does. As a type argument, a closure's type
is followed by `->` and its result, by `,`, or by the closing `>`. A
binder form is followed by its body, a type, and no type begins with
`->`, `,` or `>`. So the parser reads to the closing bar, each entry as
an optional `name :` and then bounds, looks at one token, and then checks
the entries against the form it chose: a closure's parameter has one
type, with no `+`, `?` or `!`; a binder has a name. There is no
backtracking, and the type arguments after a name in an expression, which
are already found by lookahead, read the same way.

**Only as a type argument.** Elsewhere a type can be followed by many
things, some of them names: a result type `-> |u32|` is followed by
`needs`. So outside a type argument `|` always begins a closure's type,
and a type after its closing bar is reported as a misplaced binder form.
Since a binder form is only ever the argument of `Any` (and later of
`Some`), nothing is lost.

**Only on `Any`.** `Any` is a name in the prelude, not a keyword
(`gen.any.type`), and an alias or a `use` may rename it, so the parser
cannot know which name it follows. The grammar accepts a binder form as
any type argument. Name resolution rejects it on every name but `Any`,
and rejects `Any` with any other argument list.

### The pattern

```
let Any(b) = d;                   // no names
let Any<S>(b) = &d;               // names the hidden type
let Any<_, a>(pair) = h;          // names the second binder only
match e { Shape::Dyn(Any<S>(b)) => .., _ => .. }
```

After `Any` in a pattern, angle brackets hold one name or `_` for each
binder, in order. They are names being introduced
(`gen.any.destructure.fresh`), not types: a type with arguments, a path
or a literal there is an error. With an alias, `AnyShow(b)` matches, and
angle brackets after the alias are the alias's own arguments as in any
path, so `Node<a>(b)` is a pattern of the type `Node<a>` and names no
hidden type. To name one, write `Any<S>(b)`; the scrutinee gives the
type.

### The constructor

```
let d: AnyShow = Any(Box::new(p));            // expected type
let d = AnyShow(Box::new(p));                 // alias
let d = Any<|S: Show| Box<S>>(Box::new(p));   // the type, written
```

The third form follows from the grammar once a binder form is a type
argument, and `gen.any.construct` already says the type is its own
constructor. This RFC says so explicitly: `Any` with its type argument
needs no expected type.

## Rules

| Rule | Examples |
|---|---|
| `syntax.any.type` | `litmus-packages/trait-value-syntax/binder-form.accept.json`, `litmus-packages/trait-value-syntax/several-binders.accept.json`, `litmus-packages/trait-value-syntax/nested-in-argument.accept.json`, `litmus-packages/trait-value-syntax/closure-type-argument.accept.json`, `litmus-packages/trait-value-syntax/constructor-with-type.accept.json`, `litmus-packages/trait-value-syntax/binder-without-bound.reject.json`, `litmus-packages/trait-value-syntax/binder-form-outside-argument.reject.json`, `litmus-packages/trait-value-syntax/binder-form-on-other-type.reject.json`, `litmus-packages/trait-value-syntax/any-with-plain-argument.reject.json`, `litmus-packages/trait-value-syntax/arrow-after-bars.reject.json` |
| `syntax.any.pattern` | `litmus-packages/trait-value-syntax/names-after-any.accept.json`, `litmus-packages/trait-value-syntax/underscore-name.accept.json`, `litmus-packages/trait-value-syntax/double-colon-before-names.reject.json`, `litmus-packages/trait-value-syntax/names-after-alias.reject.json`, `litmus-packages/trait-value-syntax/type-as-name.reject.json` |

## Revised rules

| Rule | Revision |
|---|---|
| `gen.any.construct` | After "`AnyShow(e)`." add: "`Any` written with its type argument, `Any<\|S: Show\| Box<S>>(e)`, is the constructor of that type and needs no expected type." |
| `gen.any.destructure` | "`Any::<T>(p)`" becomes "`Any<T>(p)`" (`syntax.any.pattern`). |
| `gen.any.destructure.fresh` | "A name in `Any::<..>`" becomes "A name in `Any<..>`". |
| `gen.any.held` | Its example writes `let Any<S>(b) = h;`. |

The 13 decided examples under `litmus-packages/trait-values/` and
`litmus-packages/core-any/` that write `Any::<` are respelled when this RFC is accepted,
with no change of verdict or message. They are paper source today, and
this PR leaves them and chapter 23 as they are.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | None beyond the spelling. What `Any<..>` means is chapter 23's. |
| Contracts, logic and proofs | None. |
| Ownership and permissions | None. |
| Erasure and runtime behavior | None. |
| Modules, compilation and caching | The parser decides with one token after the closing bar. Resolution, not the parser, ties the form to `Any`, so a renamed `Any` works. |
| C interoperability | None. |
| Diagnostics | New errors: a binder with no bound; a binder form outside a type argument; a binder form on a name other than `Any`; `Any` without one; something other than a name or `_` after `Any` in a pattern. `Any::<T>(p)` gets the existing `::<` error and its fix. Codes are assigned in the build. |
| Trust model and Lean model | None in the core. The Lean models of the parser and of resolution gain the forms with the build. |
| Closures | In an expression, `a < \|x\| y` could begin type arguments only if they close with `>` followed by `(` or `::`; a closure is not an operand of `<`, so no valid program changes. |
| `Some` | The static form RFC 0012 reserves, `Some<\|S: B\| Body>`, would use the same binder form; its own RFC decides. |

## Alternatives

- **A mark before the bars**, such as `Any<for |S: Show| Box<S>>`. No
  lookahead, but it changes the spelling the owner chose in RFC 0012.
- **Decide by the name `Any` in the parser.** Breaks when `Any` is
  renamed or aliased, and makes the grammar depend on resolution.
- **Keep `Any::<T>(p)`** as the one place `::<` is legal. Two spellings
  of type arguments, and the fix-it for `::<` would be wrong here.
- **No names in the pattern**, with a separate form to name hidden
  types. New design for something the pattern already does.
- **Names after an alias**, `AnyShow<T>(p)`. Ambiguous with the alias's
  own arguments when it has parameters.
- **No explicit constructor type.** Then `Any<|..| ..>(e)` parses and is
  rejected later for no reason a user could give.

## Prior art

Rust tells closures from `||`/`|` operators by position and has no
binder types of this shape; its `for<'a>` binder uses a keyword. Swift
writes `any P` and `some P` with keywords and opens existentials
implicitly. Proverb's choice of the closure-like binder is RFC 0012's.

## Unresolved questions

The owner's choices are G1 to G4 on
[trait-value-syntax](../../issues/trait-value-syntax.md); each blocks the
surface slice of the trait values build. Recommendations: G1 (a) decide
after the closing bar, as a type argument only; G2 (a) `Any<T, _>(p)`;
G3 (a) the constructor may write its type; G4 (a) no names after an
alias.

Tuple structs (RFC 0025) are not accepted. The constructor call and the
pattern `path(p)` are already in the grammar for enum variants, so this
RFC does not depend on it; examples that declare a tuple struct do.

Build sequence after acceptance: the parser and its Lean model; name
resolution; type checking of `gen.any.*`; elaboration to the core forms
of chapter 25. Each is checked against the examples here and in
`litmus-packages/trait-values/`, which stop being paper source as their
syntax is built.
