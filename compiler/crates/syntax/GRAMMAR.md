# The grammar the parser accepts

This is a description of `proverb-syntax`, not a chapter of the
specification: the specification does not yet define the surface syntax.
It was written from the programs in `litmus/` and the examples in `spec/`,
all of which it accepts. Where those left a choice open, the choice made is
listed under [Choices](#choices), and each is the owner's to change
([issues/surface-grammar.md](../../../issues/surface-grammar.md)).

Notation: `a?` is optional, `a*` zero or more, `a+` one or more, `a | b`
either; `list(x)` is zero or more `x` separated by `,` with an optional
`,` after the last. Words in backquotes are written as they stand.

## Words and marks

- White space separates tokens and is otherwise ignored. A comment runs
  from `//` to the end of its line.
- A name starts with a letter or `_` and continues with letters, digits and
  `_`. `_` alone is not a name.
- Keywords: `as break const continue else enum exists extern false fn for
  forall if impl in let logic loop match move mut prop prove pub return
  rewrite self Self static struct trait true trusted type union use using
  where while`.
- Reserved words, which are not names and begin nothing: `export`,
  `import`, `interface`.
- Words that are names everywhere except in one position: `needs`, `gives`
  (before `(` after a signature), `by` (after `prove!(..)` or `prove(..)`), `take` (before
  a name, at the start of an operand), `derive` (before `impl`), `perm`
  (before a name, where a declaration starts), `mod`, `pkg` (inside
  `pub(..)`).
- Numbers: decimal, `0x`, `0o`, `0b`, with `_` between digits; a fraction
  and an exponent make a float; a suffix names the type (`7u32`,
  `2.5f64`).
- Strings: `"..."` with escapes `\n \r \t \\ \" \' \0 \xNN \u{..}`;
  `r"..."` with none; `b"..."` of bytes. A string ends on the line it
  starts on. Characters: `'x'`, `b'x'`.
- A formatting literal `f"..{place:format}.."` is several tokens: `f"`,
  each run of text (escapes, `{{` and `}}` included), each hole as `{`,
  the tokens of its place, the format from its `:` to before its `}` as
  one token, and `}`, then the closing `"`. It too ends on its line.
- `<`, `>`, `&` and `|` are always tokens of one character. Two that touch
  are read as one operator (`<<`, `>=`, `&&`, `||`, `<==>`) where an
  operator can stand.

## Declarations

```
file        = item*
item        = attr* vis? ( use | function | macro | struct | enum | union
                         | trait | impl | type | const | static
                         | prop | perm )
attr        = `#` `[` `derive` `(` list( `!`? type ) `)` `]`   -- at most one
            | `#` `[` tokens `]`
vis         = `pub` ( `(` (`mod` | `pkg`) `)` )?

use         = `use` name (`::` name)* (`::` `{` list(name) `}`)? (`as` name)? `;`
            | `use` string `{` (item | `..`)* `}`           -- a C header

function    = (`trusted` string)? (`logic` | `extern`)? `fn` name generics?
              `(` list(param) `)` (`->` result)? (where | needs | gives)*
              ( block | `;` )
macro       = `macro` function                -- `macro` is a word only before `fn`
param       = `&` `mut`? `self` | `self` (`:` type)? | `mut`? name `:` type
                                         -- `= ..` after it is an error: no default
result      = type | `(` list(name `:` type) `)`
needs       = `needs` `(` list(contract) `)`
gives       = `gives` `(` list(contract) `)`
contract    = `..` | (name `:`)? type (`if` expr)?

generics    = `<` list( name (`:` bounds)? default? | `const` name `:` type default? ) `>`
default     = `=` ( type | literal | `-` number | block )   -- gen.param.default
bounds      = bound (`+` bound)*
bound       = (`?` | `!`)? type
where       = `where` type `:` bounds (`,` type `:` bounds)*

struct      = `struct` name generics? where?
              ( `{` list( `..` | attr* vis? name `:` type ) `}` | `;` )
            | `struct` name generics? `(` list(attr* vis? type) `)` where? `;`   -- a tuple struct
            -- `struct Name(index: T)`, an old permission record, is one error suggesting `perm`
enum        = (`enum` | `union`) name generics? where?
              `{` list( name (`(` list(type) `)`)? ) `}`
trait       = `trait` name generics? (`:` bounds)? where? `{` (item | `..`)* `}`
impl        = `derive`? `impl` generics? type (`for` type)? where? `{` (item | `..`)* `}`
type        = `type` name generics? (`:` bounds)? (`=` type)? `;`
const       = `const` name `:` type `=` expr `;`
static      = `static` `mut`? name `:` type `=` expr `;`
prop        = `prop` name generics? (`(` list(param) `)`)?
              ( `{` ( name (`(` list(param) `)`)? `=>` block `,`? )* `}` | `;` )
perm        = `perm` name generics? (`(` list(param) `)`)? `;`
```

## Types

```
type        = type1 (`->` type)?                       -- of a logic function
type1       = path-type | `!`
            | `&` `mut`? type1
            | `@` ( `(` expr `)` | path-type )         -- proofs of a proposition
            | `[` type `]` | `[` type `;` expr `]`
            | `(` list(type) `)`
            | `extern`? `fn` `(` list(type) `)` (`->` type)?
            | `|` list((name `:`)? type) `|` (`->` type)?   -- of a closure
            | `<` type `as` type `>` (`::` name generic-args?)*
path-type   = segment (`::` segment)* (`(` list(expr) `)`)?   -- with logical indices
segment     = (name | `Self`) generic-args?
generic-args = `<` list( type | literal | `-` number | block ) `>`
```

## Patterns

```
pattern     = pattern1 (`@` (name | `_`))?             -- also names the proof
pattern1    = `_` | literal | `-` number | `mut`? name
            | `&` `mut`? pattern
            | `(` list(pattern) `)`
            | path | path `(` list(pattern | `..`) `)`          -- `..` at most once
            | path `{` list( `..` | name (`:` pattern)? ) `}`
```

## Statements

```
block       = `{` statement* expr? `}`
statement   = `;` | item
            | `let` pattern (`#` (name | `_` | `(` list(name | `_`) `)`))? (`:` type)? (`=` expr)? `;`
            | `using` pattern `=` expr `;`             -- to the end of the block
            | `rewrite` expr `=>` expr (`using` expr)? `;`
            | expr `;`
```

An expression that ends with its own block (`if`, `match`, `while`,
`loop`, `for`, `using .. { }`, a block) needs no `;` as a statement.

## Expressions

From loosest to tightest. Operators on one line hold equally.

| Operators | Groups |
|---|---|
| `=` `+=` `-=` `*=` `/=` `%=` `^=` `&=` `\|=` `<<=` `>>=` | to the right |
| `..` `..=` | to the left; either side may be absent |
| `<==>` | to the left |
| `==>` | to the right |
| `\|\|` | to the left |
| `&&` | to the left |
| `==` `!=` `===` `!==` `<` `<=` `>` `>=` | do not chain |
| `\|` | to the left |
| `^` | to the left |
| `&` | to the left |
| `<<` `>>` | to the left |
| `+` `-` | to the left |
| `*` `/` `%` | to the left |
| `as` type | to the left |
| prefix `-` `!` `*` `&` `&mut` `take` | |
| postfix: call, index, `.name`, `.name(..)`, `?`, `#(..)`, `@ proof` | |

```
prefix      = (`-` | `!` | `*` | `&` `mut`? | `take`) prefix
            | `..` expr? | `..=` expr
            | `move`? `|` list(pattern (`:` type)?) `|` (`->` type)? expr     -- a closure
            | (`forall` | `exists`) `|` list(pattern (`:` type)?) `|` expr
            | `return` expr? | `break` expr?
            | postfix
postfix     = atom ( `(` list(expr) `)`
                   | `[` expr `]`
                   | `.` name generic-args? (`(` list(expr) `)`)?
                   | `.` number
                   | `?`
                   | `#` `(` list(expr) `)`            -- permissions and proofs passed
                   | `@` ( name | `_` | `(` list(expr) `)` )   -- the proof it is built from
                   )*
atom        = literal | `_` | path
            | path `{` list( name (`:` expr)? ) `}`
            | `(` `)` | `(` expr `)` | `(` expr `,` list(expr) `)`
            | `[` list(expr) `]` | `[` expr `;` expr `]`
            | block
            | `if` expr block (`else` (if | block))?
            | `match` expr `{` ( (name `:`)? pattern (`if` expr)? `=>` expr `,`? )* `}`
            | `while` expr block | `loop` block | `for` pattern `in` expr block
            | `using` pattern `=` expr block
            | `continue`
            | `prove` `!`? `(` expr `)` (`by` expr)?
            | `unfold` `!` `(` expr `)`
            | name `!` `(` bang-args `)`                -- a built-in form
            | name `!` `(` list(expr) `)`               -- a use of a macro
            | template | splice
            | format
template    = `` ` `` template-code `` ` ``
template-code = expr       -- in the result position of a macro whose result
                           -- is written `Expr<..>` or `Result<Expr<..>, ..>`
              | (token | splice | template)*    -- anywhere else, for now
splice      = `$` name | `$` `(` expr `)`       -- only inside a template
format      = `f"` ( text | `{` expr (`:` format-spec)? `}` )* `"`
format-spec = ([fill] (`<` | `^` | `>`))? `+`? `#`? `0`? digits? (`.` digits)?
              (`?` | `x` | `X` | `b` | `e`)?
path        = (name | `self` | `Self`) generic-args? (`::` (name | `Self`) generic-args?)*
```

A backquote opens a template, and the next backquote that is not inside
a splice's parentheses closes it; so a template holds another only inside
a splice. What a template holds is read from the type written where it
stands, by that type's name (`macro.template`). `$` is a token only
inside a template. A name before `!` that is not a form of chapter 20 is
the name of a macro.

The built-in forms of chapter 20 and what each takes between its
parentheses:

| Form | Arguments |
|---|---|
| `snap!`, `model!`, `final!` | one place |
| `held!` | one value |
| `assume!` | one proposition, or `_` |
| `cfg!` | one configuration predicate |
| `abort!` | none |
| `debug!` | one formatting literal |
| `assert!` | a condition, then optionally a message |
| `assert_eq!` | two values, then optionally a message |

Any other bare `name!(..)` is read as a form with any expressions as
arguments, and name resolution reports that it does not exist. A built-in
form after `::` is an error: a form is never qualified.

A bare `compute` after `by` selects the computation procedure. A call
such as `by compute(n)` and a parenthesized proof such as `by (compute)`
are ordinary expressions.

## Choices

Each of these was open in the examples, and the parser had to do
something.

1. **Type arguments in an expression.** `f<T>(x)` and `a < b` both start
   with a name and `<`. After a name, the parser reads `<` as type
   arguments if what follows reads as type arguments, closes with `>`, and
   is followed by `(` or `::` (after `.name`, by `(`). Otherwise it is a
   comparison. `f::<T>(x)` is reported with the fix.
2. **A struct literal in a condition.** In the head of `if`, `while`,
   `for`, `match` and `using`, `{` after a path opens the body. Inside any
   brackets there, it is a struct literal again.
3. **A struct literal elsewhere** is `Name {` followed by `}` or by a name
   and one of `:` `,` `}`. `Name { x }` with a block meant as a statement
   after a path does not arise, since a path is not followed by a block.
4. **Comparisons do not chain**: `a < b < c` is an error with its own code.
5. **Precedence** is the table above. It is C's and Rust's where they
   agree, with `==>` below `||`, and `<==>` below `==>`.
6. **Contextual words** (`needs`, `gives`, `by`, `take`, `derive`, `perm`,
   `mod`, `pkg`) are not reserved.
7. **`'a`** is not a token: a lifetime is an ordinary logical parameter.
8. **A string does not span lines.**
9. **Attributes** `#[..]` are kept as tokens and given no meaning.
10. **`..` in a list of declarations, fields or contracts** stands for
    "others that do not matter here". The examples use it; whether a
    program to be compiled may contain it is undecided.
11. **Bitwise `&` `|` `^` hold tighter than comparisons**, as in Rust and
    unlike C.

## What the parser guarantees

- It reads any text to the end and returns a tree containing every token,
  in order. What it could not place is inside `Error` nodes.
- An `Error` node is never without a diagnostic.
- One mistake is reported once: after an error, the rest of the statement,
  list element or declaration it is in is passed over silently.
