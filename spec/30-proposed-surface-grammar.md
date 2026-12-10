# 30. Proposed: the surface grammar (RFC 0028)

**Every rule in this chapter is from
[RFC 0028](../design/rfcs/0028-surface-grammar.md), which the owner accepted
on 2026-12-09.**
Most of it states what the parser already accepts. The parts that differ
from the parser today are marked *(change)*: the closed set of attributes
(`syntax.attr`) and `@true` and `@false` as proof types
(`syntax.type.proof`). The revisions at the end state what an `else`
branch knows, which the checker already does, and correct a slip in
chapter 15.

Some rules this chapter cites are from RFCs on other branches: chapter 28
and `pkg.script.*` from RFC 0026, `gen.param.default` from RFC 0027 (both
accepted), chapter 31 from RFC 0029, and `#[attr(..)]` from RFC 0018 (both
proposed).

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
*(change, RFC 0016)* A backquote opens a template, and the next backquote
that is not inside the parentheses of a splice closes it, so a template
holds another only inside a splice. `$` is a token only inside a template;
`$(` with nothing between the two begins a splice of code. A template
still open where the file ends is an error, reported where it opens.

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

`try` becomes a keyword if RFC 0002 is accepted. `export`, `import` and
`interface` are reserved: they are not names, and a
program that writes one is told the word Proverb uses instead.

r[syntax.lex.contextual]
`needs`, `gives`, `by`, `take`, `derive`, `perm`, `mod`, `crate` and
`super` are names except in the one position where each has a meaning:
`needs` and `gives` before `(` after a signature, `by` after `prove`,
`take` at the start of an operand, `derive` before `impl`, `perm` and
`mod` where a declaration starts, and `crate` and `super` at the start of
a path or in a visibility. Elsewhere each is an ordinary name.
*(change, RFC 0051)* `spec` is a word only where a declaration starts and
`mod` and a name follow it, and `mod` is a word after `spec` and after
`impl` when a name follows it.
*(change, RFC 0016)* `macro` is a word only where a declaration starts
and `fn` follows it.

r[syntax.lex.numbers]
A number is decimal, or hexadecimal, octal or binary after `0x`, `0o` or
`0b`, with at least one digit. `_` may follow any digit, as in Rust
(`1_000`, `1_`). A decimal
number with a fraction `.digits` or an exponent `e±digits` is a float. A
suffix directly after the digits names the number's type, and must be one
of `u8` .. `u128`, `usize`, `i8` .. `i128`, `isize`, `f32` and `f64`.

r[syntax.lex.strings]
A string `".."` takes the escapes `\n \r \t \\ \" \' \0`, `\xNN` up to
`\x7F`, and `\u{..}` of a scalar value. A raw string `r".."`, or
`r#".."#` with any number of `#` on both sides, takes none; a byte string `b".."` holds bytes. A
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
item        = attr* vis? ( use | mod | spec-mod | impl-mod
                         | function | macro | struct | enum | union
                         | trait | impl | type | const | static
                         | prop | perm )
vis         = `pub` ( `(` ( `crate` | `self` | `super`
                          | `in` path ) `)` )?           -- mod.vis
use         = `use` use-tree `;`                        -- mod.use.forms
            | `use` string `{` (item | `..`)* `}`       -- a C header, mod.use.c
use-tree    = `::`? (part `::`)* ( part (`as` (name | `_`))?
                                 | `*` | `{` list(use-tree) `}` )
part        = name | `self` | `crate` | `super`
mod         = `mod` name ( `;` | `{` item* `}` )        -- mod.module, mod.path
spec-mod    = `spec` `mod` name ( `;` | `{` item* `}` )  -- mod.spec.syntax
impl-mod    = `impl` `mod` name ( `;` | `{` item* `}` )  -- mod.spec.syntax
macro       = `macro` function                          -- macro.fn
type        = `type` name generics? (`:` bounds)? (`=` type)? `;`
const       = `const` name `:` type `=` expr `;`
static      = `static` `mut`? name `:` type `=` expr `;`
```

A declaration that is cut short, or lacks its name, is an error.

*(change, RFC 0051)* `impl` followed by `mod` and a name starts an
`impl-mod`, not an `impl`. An `impl-mod` takes no visibility: one written
on it is an error ("an implementation block takes no visibility"). Where
each module form may stand is `mod.spec.syntax`'s, checked with the
module's names.

*(change)* The `*` alternative of `use-tree` is parsed but is always
rejected, by `mod.use.glob` (RFC 0050): there is no glob import. Resolution
reports it, since its help names what the path refers to.

r[syntax.attr]
An attribute is `#[..]` before a declaration, a member, a field, a
variant, a parameter or, under `cfg.placement`, a statement, an expression,
a type or a pattern element. *(change)* The attributes are a closed set,
the ones the specification defines; any other is an error, not ignored:

| Attribute | Rule |
|---|---|
| `#[derive(..)]`, at most one list; a derive may take arguments | `gen.derive`, `gen.derive.args` |
| `#[cfg(p)]` | `cfg.placement` |
| `#[cfg_attr(p, attributes)]` | `cfg.helpers` |
| `#[test]`, `#[test(ignore)]`, `#[test(ignore = "..")]` | `test.declaration`, `test.selection` |
| `#[path = ".."]` | `mod.path` |
| `#[decreases(..)]` | `logic.fn.total` |
| `#[attr(..)]` | RFC 0018's declaration attributes, such as `#[attr(Lang { item: ".." })]` |

*(change)* `#[ignore]` and `#[model(derive(..))]` are not attributes. Each
is an error that names its new form: `#[test(ignore)]` and
`#[derive(Model(derive(..)))]`. `#[cfg_attr(p, a)]` keeps its spelling
(RFC 0016, decision N2, which took back this chapter's `#[when(p, a)]`);
`when` is not an attribute.

A future accepted RFC adds to this table; until then an attribute outside
it is rejected where it is written.

r[gen.derive.args]
A derive in a `#[derive(..)]` list may take arguments in parentheses after
its name. A derive that generates a type takes `derive(..)`, the derives to
apply to the generated type, so a type made by a derive can itself derive.
`Model` is such a derive: `#[derive(Model(derive(PartialEquiv, Equiv)))]`
asks for those relations on the structural model
(`gen.derive.model.relations`). An argument a derive does not take is an
error, as is `derive(..)` given to a derive that generates no type.

```
#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Clone)]
struct Point { x: u32, y: u32 }
```

r[syntax.fn]
A function is:

```
function    = (`trusted` string)? (`logic` | `extern`)? `fn` name generics?
              `(` list(attr* param) `)` (`->` result)?
              (where | needs | gives)* ( block | `;` )
param       = `&` `mut`? `self` | `self` (`:` type)? | `mut`? name `:` type
result      = type | `(` list(name `:` type) `)`
needs       = `needs` `(` list(contract) `)`
gives       = `gives` `(` list(contract) `)`
contract    = `..` | (name `:`)? type (`if` expr)?
```

A parameter is a name, not a pattern, and has a type. A parameter takes no default (`gen.param.default`).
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
binding     = name `=` type                            -- in a bound's trait
```

A `:` is followed by at least one bound.

*(change)* In a bound whose type is a path, the type arguments of the
path may end with bindings, `T: Tr<A, N = U>`: each fixes the trait's
associated type `N` to `U`. Bindings are written in the bounds of generic
parameters, `where` clauses, supertraits and associated types, and only
after the trait's own type arguments. Anywhere else a binding is an error
(`P0022`). Whether `N` names an associated type of the trait, once, is
for resolution.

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
(`P0111`); in a program each is an error. *(change, RFC 0051)* A
function ending in `;` and a field list ending in `..` are also allowed
directly in a `spec mod`, in any package, with the meanings of
`mod.spec.items`.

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

*(change)* `@true` and `@false` are `@(true)` and `@(false)`, proofs of the
Boolean literals read as propositions. `@True` and `@False` name the
library's propositions, which are other types. `@` with no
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

`@` after a pattern names the proof of a proposition's arm
(`logic.prop.match`); the pattern before it is a constructor of a
proposition, which name resolution checks. An expression that is not a
literal is not a pattern. Chapter 31 adds or-patterns, ranges, slices,
constant patterns and Rust's value binding `name @ pattern`, told from a
proof's name by what stands before the `@`.

## Statements

r[syntax.stmt]
A block and its statements are:

```
block       = `{` statement* expr? `}`
statement   = `;` | local-item
            | attr* `let` pattern receive? (`:` type)? (`=` expr)? `;`
            | `using` pattern `=` expr `;`               -- ops.using
            | `rewrite` expr `=>` expr (`using` expr)? `;`
            | attr* expr `;`
            | attr* block-like
block-like  = if | match | while | loop | for | using | block
receive     = `#` ( name | `_` | `(` list(name | `_`) `)`
                  | `{` list(name `:` (name | `_`)) `}` )   -- fn.contract.explicit.named
local-item  = attr* vis? ( use | function | struct | enum | union
                         | trait | impl | const | static )
```

Both `using` forms are today's `ops.using`. RFC 0030 proposes to replace
them with one block form, `using (`<` K `>`)? head (`as` pattern)? block`,
and to make `using x = e;` an error; if it is accepted, its grammar
replaces these two productions.

A block declares functions, structs, enumerations, unions, traits, implementations, imports,
constants and statics, but not `extern` functions; `mod`, `type`, `prop`
and `perm` are declared only among a module's declarations. A `#` after a
`let` pattern binds the contract entries the call on its right gives. An expression that ends with its own block
needs no `;` to be a statement; any other expression statement and every
`let` end with `;`.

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
                   | `#` `(` list(expr) `)`                -- fn.contract.explicit.named
                   | `#` `{` list(name `:` expr) `}`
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
            | name `!` `(` list(expr) `)`                -- a use of a macro, macro.use.call
            | template | splice
template    = `` ` `` template-code `` ` ``              -- macro.template
template-code = expr | (token | splice | template)*
splice      = `$` name | `$(` expr `)`                   -- macro.template.splice
match       = `match` head `{` ( attr* (name `:`)? pattern (`if` expr)? `=>` expr `,`? )* `}`
                                             -- `name :` names the arm's proof, ops.match.named
while       = `while` head block
loop        = `loop` block
for         = `for` pattern `in` head block
using       = `using` pattern `=` head block
path        = `::`? (name | `self` | `Self` | `crate` | `super`) generic-args?
              (`::` (name | `Self`) generic-args?)*
```

*(change, RFC 0016)* A name before `!` that is not a form of chapter 20
is the name of a macro. What a template holds is read from the type
written where the template stands, by that type's name as written
(`macro.template`): in the result position of a macro whose result is
written `Expr<..>` it is one `expr`. Elsewhere, and for a type name the
parser does not know, it is kept as its tokens, splices and templates. A
splice stands only inside a template.

A `return`, a `break` and a closure's body take everything to their right.
The postfix `@` binds as a call does, tightest, and takes a name, `_`, or
proofs in parentheses; `@ (h)` is the one proof `h`. So
`Via(m) @ lemma(x)` is `(Via(m) @ lemma)(x)`: a proof built from a call is
written `Via(m) @ (lemma(x))`. A cast's type is read whole, so `<` after
it opens type arguments: `(x as u32) < 5` needs its parentheses, as in
Rust.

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
if          = `if` (name `:`)? head block (`else` (if | block))?
                                             -- `name :` names the branch's proof, ops.match.named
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

`logic.facts.flow`, revised to say what an `else` branch knows, which
the checker already gives it: "A condition gives its fact to the branch it
guards, and its negation to the `else` branch. A branch `else if d` knows
`!c && d`, and the `else` after it knows `!c && !d`, and so on along a
chain. After the conditional, a fact is known if it holds at the end of
every branch that can finish: when the branch for `c` returns, breaks,
continues or aborts, `!c` is known after the conditional. The right
operand of `&&` is checked knowing the left is true; the right operand of
`||`, knowing it is false." `if let` and `let .. else` are chapter 31's.

`text.search`: the example's quantifiers `forall j: Nat. ..` are written
`forall |j: Nat| ..`, the only spelling of a quantifier.

`cfg.helpers` is unchanged: its attribute is written
`#[cfg_attr(predicate, attributes...)]`. (This chapter once renamed it
`#[when(..)]`; RFC 0016's decision N2 took that back, with the same
meaning.)

`test.selection`: "Mark ignored tests with `#[test(ignore)]` or
`#[test(ignore = "reason")]`", in place of `#[ignore]` and
`#[ignore = "reason"]`.

`gen.derive.model` and `gen.derive.model.relations`: the relations are asked
for with `#[derive(Model(derive(PartialEquiv, Equiv)))]` (`gen.derive.args`),
in place of a separate `#[model(derive(PartialEquiv, Equiv))]`. The example
becomes `#[derive(Model(derive(PartialEquiv, Equiv)), PartialEq, Eq, Clone)]`.
