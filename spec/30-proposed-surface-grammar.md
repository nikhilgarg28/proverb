# 30. Proposed: the surface grammar (RFC 0028)

**Every rule in this chapter is proposed by
[RFC 0028](../design/rfcs/0028-surface-grammar.md). None is accepted.**
Most of it states what the parser already accepts. The parts that differ
from the parser today are marked *(change)*: the closed set of attributes
(`syntax.attr`), `@true` and `@false` as proof types (`syntax.type.proof`),
and the facts of `else` branches (the revision of `logic.facts.flow` at the
end). The revisions at the end also correct a slip in chapter 15.

This chapter is the source text's grammar: which texts are programs, and
how a text is grouped into declarations, statements, expressions, types
and patterns. What a form means is in the chapter the form belongs to;
each production names it. Where another chapter already states part of
the grammar (visibility and `use` in chapter 16, `cfg` placement in
chapter 19, the built-in forms in chapter 20, formatting literals in
chapter 15, patterns and matching in chapter 31, a script's frontmatter in
chapter 28), this chapter points to that rule and does not restate it.

Notation: `a?` is optional, `a*` is zero or more, `a+` is one or more,
`a | b` is either. `list(x)` is zero or more `x` separated by `,`, with an
optional `,` after the last. Words and marks in backquotes are written as
they stand. A comment `-- ..` explains a production.

## Words and marks

r[syntax.lex.tokens]
A source file is UTF-8 text, read as a sequence of tokens. White space
separates tokens and is otherwise ignored. A comment runs from `//` to the
end of its line and is white space; there is no other comment. A file may
begin with a byte-order mark, a `#!` line and a frontmatter under
`pkg.script.frontmatter`. A character that begins no token is an error.

r[syntax.lex.names]
A name starts with a letter or `_` and continues with letters, digits and
`_`. `_` alone is not a name: it is the wildcard. These words are keywords
and are never names:

```
as break const continue else enum exists extern false fn for forall if
impl in let logic loop match move mut prop prove pub return rewrite self
Self static struct trait true trusted type union unfold use using where
while
```

`export`, `import` and `interface` are reserved: they are not names, and a
program that writes one is told the word Proverb uses instead.

r[syntax.lex.contextual]
`needs`, `gives`, `by`, `take`, `derive`, `perm`, `mod`, `crate` and
`super` are names except in the one position where each has a meaning:
`needs` and `gives` before `(` after a signature, `by` after `prove`,
`take` at the start of an operand, `derive` before `impl`, `perm` and
`mod` where a declaration starts, and `crate` and `super` at the start of
a path or in a visibility. Elsewhere each is an ordinary name.

r[syntax.lex.numbers]
A number is decimal, or hexadecimal, octal or binary after `0x`, `0o` or
`0b`, with at least one digit. `_` may stand between digits. A decimal
number with a fraction `.digits` or an exponent `e±digits` is a float. A
suffix directly after the digits names the number's type, and must be one
of `u8` .. `u128`, `usize`, `i8` .. `i128`, `isize`, `f32` and `f64`.

r[syntax.lex.strings]
A string `".."` takes the escapes `\n \r \t \\ \" \' \0 \xNN \u{..}`. A
raw string `r".."` takes none; a byte string `b".."` holds bytes. A
character is `'c'` or `b'c'`. A string ends on the line it starts on; a
line break inside one is an error.

r[syntax.lex.format]
A formatting literal `f".."` is read as its text runs and its holes; each
hole is `{`, the tokens of a place, an optional format from `:` to before
`}`, and `}` (`text.fmt.holes`). `{{` and `}}` are text. It too ends on
its line.

r[syntax.lex.marks]
`<`, `>`, `&` and `|` are always tokens of one character. Two that touch,
with no space between, are read as one operator (`<<`, `>=`, `&&`, `||`,
`<==>`) where an operator can stand, so that `Option<Option<u32>>` closes
two lists. Marks separated by white space are separate marks.

## Declarations

r[syntax.item]
A file is a sequence of declarations, and so is the body of an inline
module, a trait or an `impl`:

```
file        = item*
item        = attr* vis? ( use | mod | function | struct | enum | union
                         | trait | impl | type | const | static
                         | prop | perm )
vis         = `pub` ( `(` ( `crate` | `self` | `super`
                          | `in` path ) `)` )?           -- mod.vis
use         = `use` use-tree `;`                        -- mod.use.forms
            | `use` string `{` (item | `..`)* `}`       -- a C header, mod.use.c
use-tree    = `::`? (name `::`)* ( name (`as` (name | `_`))?
                                 | `*` | `{` list(use-tree) `}` )
mod         = `mod` name ( `;` | `{` item* `}` )        -- mod.module, mod.path
type        = `type` name generics? (`:` bounds)? (`=` type)? `;`
const       = `const` name `:` type `=` expr `;`
static      = `static` `mut`? name `:` type `=` expr `;`
```

A declaration that is cut short, or lacks its name, is an error.

r[syntax.attr]
An attribute is `#[..]` before a declaration, a member, a field, a
variant, a parameter or, under `cfg.placement`, a statement, an expression,
a type or a pattern element. *(change)* The attributes are a closed set,
the ones the specification defines; any other is an error, not ignored:

| Attribute | Rule |
|---|---|
| `#[derive(..)]`, at most one list | `gen.derive` |
| `#[cfg(..)]`, `#[cfg_attr(..)]` | `cfg.placement` |
| `#[test]`, `#[ignore]`, `#[ignore = ".."]` | `test.declaration`, `test.selection` |
| `#[path = ".."]` | `mod.path` |
| `#[decreases(..)]` | `logic.fn.total` |
| `#[model(derive(..))]` | chapter 7 |
| `#[attr(..)]` | RFC 0018's declaration attributes, such as `#[attr(Lang { item: ".." })]` |

A future accepted RFC adds to this table; until then an attribute outside
it is rejected where it is written.

r[syntax.fn]
A function is:

```
function    = (`trusted` string)? (`logic` | `extern`)? `fn` name generics?
              `(` list(attr* param) `)` (`->` result)?
              (where | needs | gives)* ( block | `;` )
param       = `&` `mut`? `self` | `self` (`:` type)? | `mut`? pattern `:` type
result      = type | `(` list(name `:` type) `)`
needs       = `needs` `(` list(contract) `)`
gives       = `gives` `(` list(contract) `)`
contract    = `..` | (name `:`)? type (`if` expr)?
```

Every parameter has a type. A parameter takes no default (`gen.param.default`).
`cfg` is not written on a single contract clause (`cfg.placement`).

r[syntax.generics]
Generic parameters and bounds are:

```
generics    = `<` list( attr* ( name (`:` bounds)? default?
                              | `const` name `:` type default? ) ) `>`
default     = `=` generic-arg                          -- gen.param.default
bounds      = bound (`+` bound)*
bound       = (`?` | `!`)? type
where       = `where` list(type `:` bounds)
```

A `:` is followed by at least one bound.

r[syntax.data]
Structures, enumerations, unions, permissions and propositions are:

```
struct      = `struct` name generics? where?
              ( `{` list( attr* ( `..` | vis? name `:` type ) ) `}` | `;` )
            | `struct` name generics? `(` list(attr* vis? type) `)` where? `;`
enum        = (`enum` | `union`) name generics? where?
              `{` list( attr* name (`(` list(type) `)`)? ) `}`
perm        = `perm` name generics? (`(` list(param) `)`)? ( `{` .. `}` | `;` )
prop        = `prop` name generics? (`(` list(param) `)`)?
              ( `{` ( name (`(` list(param) `)`)? `=>` block `,`? )* `}` | `;` )
```

A variant has no `= value`. `extern` may precede any of them, as chapter
11 says.

r[syntax.trait-impl]
Traits and implementations hold declarations only:

```
trait       = `trait` name generics? (`:` bounds)? where? `{` (item | `..`)* `}`
impl        = `derive`? `impl` generics? type (`for` type)? where? `{` (item | `..`)* `}`
```

An `impl` always has its braces.

r[syntax.body-to-come]
`..` in a list of declarations, fields or contract clauses, and `{ .. }`
as a function's body, stand for parts still to be written. They are part
of the language, and are allowed only in the standard library
(`P0111`); in a program each is an error.

## Types

r[syntax.type]
A type is:

```
type        = type1 (`->` type)?                       -- a logic function's type
type1       = path-type | `!`
            | `&` `mut`? type1
            | `@` proposition                          -- syntax.type.proof
            | `[` type `]` | `[` type `;` expr `]`
            | `(` list(type) `)`
            | `extern`? `fn` `(` list(type) `)` (`->` type)?
            | `|` list((name `:`)? type) `|` (`->` type)?   -- a closure's type
            | `<` type `as` type `>` (`::` name generic-args?)*
path-type   = `::`? segment (`::` segment)* (`(` list(expr) `)`)?
segment     = (name | `Self` | `self` | `crate` | `super`) generic-args?
generic-args = `<` list(generic-arg) `>`
generic-arg = type | literal | `-` number | block
```

An array type's `;` is followed by its length.

r[syntax.type.proof]
`@` followed by a proposition is the type of its proofs:

```
proposition = `(` expr `)` | path-type | `true` | `false`
```

*(change)* `@true` and `@false` are `@(true)` and `@(false)`. `@` with no
proposition after it is an error.

## Patterns

r[syntax.pattern]
The patterns of chapter 3 and chapter 5 are:

```
pattern     = pattern1 (`@` (name | `_`))?             -- logic.prop.match
pattern1    = `_` | literal | `-` number | `mut`? name
            | `&` `mut`? pattern
            | `(` list(attr* pattern) `)`
            | path | path `(` list(attr* (pattern | `..`)) `)`
            | path `{` list(attr* (`..` | name (`:` pattern)?)) `}`
```

An expression that is not a literal is not a pattern. Chapter 31 adds
or-patterns, ranges, slices and constant patterns to this grammar.

## Statements

r[syntax.stmt]
A block and its statements are:

```
block       = `{` statement* expr? `}`
statement   = `;` | item
            | attr* `let` pattern (`:` type)? (`=` expr)? `;`
            | `rewrite` expr `=>` expr (`using` expr)? `;`
            | attr* expr `;`
            | attr* block-like
block-like  = if | match | while | loop | for | using | block
```

An expression that ends with its own block needs no `;` to be a
statement; any other expression statement and every `let` end with `;`.

## Expressions

r[syntax.expr]
Operators group by `ops.precedence` and `ops.precedence.chain`. The rest
of an expression is:

```
prefix      = (`-` | `!` | `*` | `&` `mut`? | `take`) prefix
            | `..` expr? | `..=` expr
            | `move`? `|` list(pattern (`:` type)?) `|` (`->` type)? expr
            | (`forall` | `exists`) `|` list(pattern (`:` type)?) `|` expr
            | `return` expr? | `break` expr?
            | postfix
postfix     = atom ( `(` list(expr) `)`
                   | `[` expr `]`
                   | `.` name generic-args? (`(` list(expr) `)`)?
                   | `.` number
                   | `?`
                   | `#` `(` list(expr) `)`
                   | `@` ( name | `_` | `(` list(expr) `)` ) -- logic.prop.build
                   )*
atom        = literal | `_` | path | format
            | path `{` list( name (`:` expr)? ) `}`
            | `(` `)` | `(` expr `)` | `(` expr `,` list(expr) `)`
            | `[` list(expr) `]` | `[` expr `;` expr `]`
            | block-like
            | `continue`
            | `prove` `!`? `(` expr `)` (`by` expr)?
            | name `!` `(` .. `)`                        -- syntax.expr.builtin
match       = `match` head `{` ( attr* (name `:`)? pattern (`if` expr)? `=>` expr `,`? )* `}`
while       = `while` head block
loop        = `loop` block
for         = `for` pattern `in` head block
using       = `using` pattern `=` head block
path        = `::`? (name | `self` | `Self` | `crate` | `super`) generic-args?
              (`::` (name | `Self`) generic-args?)*
```

A `return`, a `break` and a closure's body take everything to their right.

r[syntax.expr.generic-args]
After a name in an expression, `<` begins type arguments when what follows
reads as `generic-args`, closes with `>`, and is followed by `(` or `::`
(after `.name`, by `(`). Otherwise `<` is a comparison. So `id<u32>(a)` is
a call and `a < b` a comparison. Rust's `::<` is an error that shows the
Proverb spelling.

r[syntax.expr.head]
`head` is an expression in which `{` after a path opens the body that
follows, not a struct literal. Inside brackets of its own (`(..)`,
`[..]`, a call's arguments) a struct literal is allowed again:
`match (P { x: 1 }) { .. }`.

r[syntax.expr.if]
A conditional is:

```
if          = `if` head block (`else` (if | block))?
```

The condition needs no parentheses, and each branch is a block. An `else`
is followed by a block or by another `if`. What each branch knows is
`logic.facts.flow`.

r[syntax.expr.builtin]
A built-in form is a name, `!` and its arguments in parentheses
(`builtin.syntax`). What each takes:

| Form | Arguments |
|---|---|
| `snap!`, `model!`, `final!` | one place |
| `held!` | one value |
| `assume!` | one proposition, or `_` |
| `cfg!` | one configuration predicate (`cfg.predicate`) |
| `abort!` | none |
| `debug!` | one formatting literal |
| `assert!` | a condition, then optionally a message |
| `assert_eq!` | two values, then optionally a message |
| `prove!` | one proposition, then optionally `by` and a proof |
| `unfold!` | one call (chapter 22) |

A form given other arguments is an error at the form. A bare `name!(..)`
with another name is read as a form with expressions as arguments and
rejected by name resolution under `builtin.syntax`. A form after `::` is
an error: a form is never qualified.

## Rust's spellings

r[syntax.rust]
Where a Rust program would write a form Proverb spells another way, the
error names the Proverb form, with the fix (RFC 0004). The spellings with
their own errors are a lifetime `'a`, `unsafe`, `::<` before type
arguments, and Proverb's own former words `interface` and `import`. Each is
reported once, at the spelling.

## Revised rules

`logic.facts.flow`, revised *(change)*: "A condition gives its fact to the
branch it guards, and its negation to the `else` branch. A branch
`else if d` knows `!c && d`, and the `else` after it knows `!c && !d`;
so on along a chain. After the conditional ends, neither fact is known.
The right operand of `&&` is checked knowing the left is true; the right
operand of `||`, knowing it is false."

`text.search`: the example's quantifiers `forall j: Nat. ..` are written
`forall |j: Nat| ..`, the only spelling of a quantifier.
