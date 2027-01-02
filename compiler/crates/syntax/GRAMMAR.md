# The grammar the parser accepts

This describes the implementation in `proverb-syntax`. The specification
and accepted design records define the language. A clean parse alone does
not imply that a program resolves, type checks or verifies.

The CLI uses `parse_direct_captures` for scripts and package sources.
Historical syntax tests also exercise `parse_module` and `parse`.
The loose grammar below documents those fixture inputs only.
The [checked examples](#checked-examples) also serve as formatter tests.

Notation: `a?` is optional, `a*` zero or more, `a+` one or more, `a | b`
either; `list(x)` is zero or more `x` separated by `,` with an optional
`,` after the last. Words in backquotes are written as they stand.

## Words and marks

- After an optional byte-order mark, a script can start with a `#!` line.
  An optional embedded manifest follows at the start of a line after any blank
  lines. It opens with three or more hyphens followed by `proverb` and
  closes with the same number of hyphens alone.
- White space separates tokens and is otherwise ignored. A comment runs
  from `//` to the end of its line.
- A name starts with a letter or `_` and continues with letters, digits and
  `_`. `_` alone is not a name.
- Keywords: `as asm break const continue else enum exists extern false fn for
  forall if impl in let logic loop match move mut prop prove pub return
  self Self static struct trait true trusted try type unfold union use
  using where while`.
- Reserved words, which are not names and begin nothing: `export`,
  `import`, `interface`, `rewrite`.
- Contextual words include `needs` and `gives` in signatures, `gives` on
  loops, `by` before a proof, `take` before a name, `open` before `logic`,
  and the module and visibility words below.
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
- `.*` is one token, and `.**` is an error: a space goes after `.*`.
- `<`, `>`, `&` and `|` are always tokens of one character. Two that touch
  are read as one operator (`<<`, `>=`, `&&`, `||`, `<==>`) where an
  operator can stand.

## Declarations

An `import` takes no visibility in either mode. Its name is the language
of the source in the string (`mod.import`). The `::` anchor
in a module import starts a dependency path. It cannot follow an existing
prefix. An alias applies to one entry in an explicit module import.

```
file        = shebang? frontmatter? module-item*
module-item = item | name `!` `(` list(expr) `)` `;`
item        = attr* vis? ( use | import | function | macro | trait | impl | const | static | module
                         | `extern`? (struct | enum | type-item | prop) )
attr        = `#` `[` `derive` `(` list(derive-entry) `)` `]`   -- at most one
            | `#` `[` `repr` `(` layout `)` `]`
            | `#` `[` `check` `(` expr `)` `]`   -- a proof field
            | `#` `[` `attr` `(` expr `)` `]`   -- on a named field
            | `#` `[` tokens `]`
layout      = `C` | `transparent` | (`C` `,`)? (`align` `(` expr `)` | tag-type)
tag-type    = `i8` | `i16` | `i32` | `i64` | `isize` | `u8` | `u16` | `u32` | `u64` | `usize`
derive-entry = `!`? type (`(` list(derive-arg) `)`)?
derive-arg   = name (`=` expr | `(` list(derive-entry) `)`)?

-- Explicit modules. An impl mod has no visibility.
module      = (`spec` | `impl`)? `mod` name (`;` | `{` (item | `..`)* `}`)
vis         = `pub` (`(` (root | `in` root (`::` name)*) `)`)?
root        = `crate` | `self` | `super`
use         = `use` `::`? use-tree `;`
use-tree    = (name | `self`) ( `as` (name | `_`) | `::` use-tree )?
            | `*` | `{` list(use-tree) `}`

-- Loose files. A loose use has no visibility.
vis         = `pub` ( `(` (`mod` | `pkg`) `)` )?
use         = `use` name (`::` name)* (`::` `{` list(name (`as` name)?) `}`)? (`as` name)? `;`
import      = `import` name string `{` (item | `..`)* `}`   -- either mode

function    = (`trusted` string)? (`open`? `logic` | `extern` | `const`)? `fn` name generics?
              `(` list(param) `)` (`->` result)? (where | needs | gives)*
              ( block | `;` )
macro       = `macro` function                -- `macro` is a word only before `fn`
param       = attr* (`&` `mut`? `self` | `self` (`:` type)? | `mut`? name `:` type)
            | attr* (`&` `mut`? splice | `mut`? splice (`:` type)?) -- quoted parameters
                                         -- `= ..` after it is an error: no default
result      = type | `(` list(name `:` type) `)`
needs       = `needs` `(` list(contract) `)`
gives       = `gives` `(` list(contract) `)`
contract    = `..` | (`mut`? name `:`)? type

generics    = `<` list(attr* generic) `>`
generic     = name (`:` bounds)? default? | `const` name `:` type default?
default     = `=` ( type | literal | `-` number | block )   -- gen.param.default
bounds      = bound (`+` bound)*
bound       = `?`? type1    -- trait arguments may end with associated bindings Name = type
where       = `where` type1 `:` bounds (`,` type1 `:` bounds)* `,`?

struct      = (`trusted` string)? `struct` name generics? where?
              ( `{` list(field) `}` | `;` )
            | (`trusted` string)? `struct` name generics? `(` list(attr* vis? type) `)` where? `;`   -- a tuple struct
            -- `struct Name(index: T)`, an old permission record, is one error: indices are generic parameters
enum        = (`enum` | `union`) name generics? where?
              `{` list( attr* name (`(` list(type) `)`)? (`=` `-`? integer)? ) `}`
trait       = `trait` name generics? (`:` bounds)? where? `{` (item | `..`)* `}`
impl        = `impl` generics? type (`for` type)? where? `{` (item | `..`)* `}`
type-item   = `type` name generics? (`:` bounds)? (`=` type)? `;`
const       = `const` name `:` type `=` expr `;`
static      = `static` `mut`? name `:` type `=` expr `;`
prop        = `prop` name generics? (`(` list(param) `)`)?
              ( `{` ( name (`(` list(param) `)`)? `=>` block `,`? )* `}` | `;` )
            -- a `perm` declaration, the old spelling of a permission struct, is one error
field       = `..` | attr* vis? name `:` type
```

## Types

```
type        = type1 (`->` type)?                       -- of a logic function
type1       = path-type | `!`
            | `&` `mut`? type1
            | `@` ( `(` expr `)` | path-type )         -- proofs of a proposition
            | `[` type `]` | `[` type `;` expr `]`
            | `(` list((name `:`)? type) `)`            -- later parts may name earlier ones
            | `const` path-type                         -- a C pointer to constant data
            | `extern`? `fn` `(` list(type) `)` (`->` type)?   -- then `needs`, `gives`, unless after a result
            | `|` list((name `:`)? type) `|` (`->` type)?   -- of a closure
            | `<` type `as` type `>` (`::` name generic-args?)*
path-type   = segment (`::` segment)* (`(` list(expr) `)`)?   -- with logical indices
segment     = (name | `Self`) generic-args?
generic-args = `<` list( type | literal | `-` number | block ) `>`
```

In explicit modules a path can start with `::`. A closure type entry may
also describe a hidden type with bounds. Resolution distinguishes these.

## Patterns

```
pattern     = alternative (`|` alternative)*
alternative = name `@` alternative | pattern1 (`@` proof-names)?
proof-names = name | `_` | `(` list(name | `_`) `)`                   -- at least one
pattern1    = `_` | literal | `-` number | `mut`? name
            | `&` `mut`? alternative
            | `(` list(pattern | `..`) `)`
            | `[` list(pattern | (name `@`)? `..`) `]`
            | endpoint? (`..` endpoint? | `..=` endpoint)
            | pat-path (`(` list(pattern | `..`) `)`)?
            | pat-path `{` list( `..` | name (`:` pattern)? ) `}`
pat-path    = path (`::` `<` list(name | `_`) `>`)?
endpoint    = `-`? number | character | path
```

A range needs at least one endpoint. A bare `..` is a rest pattern, at
most once in a positional list. Closure parameters take one alternative.
A single name before `@` can also name a constructor. Resolution distinguishes
binding a value from naming its proof.

## Statements

```
block       = `{` statement* expr? `}`
statement   = `;` | item
            | `let` pattern bindings? (`:` type)? (`=` expr)? `;`
            | expr `;`
bindings    = `#` (binding | `(` list(binding) `)` | `{` list(name `:` (name | `_`)) `}`)
binding     = `mut`? name | `_`
entries     = `#` (`(` list(expr) `)` | `{` list(name `:` expr) `}`)
```

An expression that ends with its own block (`if`, `match`, `while`,
`loop`, `for`, `using .. { }`, `try`, `asm`, a block) needs no `;` as a statement.

## Expressions

From loosest to tightest. Operators on one line hold equally.

| Operators | Groups |
|---|---|
| `=` `+=` `-=` `*=` `/=` `%=` `^=` `&=` `\|=` `<<=` `>>=` | to the right |
| `..` `..=` | no chaining, inclusive ranges need an upper bound |
| `<==>` | to the left |
| `==>` | to the right |
| `\|\|` | to the left |
| `&&` | to the left |
| `==` `!=` `===` `!==` `<` `<=` `>` `>=` | chain in one direction (see below) |
| `\|` | to the left |
| `^` | to the left |
| `&` | to the left |
| `<<` `>>` | to the left |
| `+` `-` | to the left |
| `*` `/` `%` | to the left |
| `as` type | to the left |
| prefix `-` `!` `*` `&` `&mut` `take` | |
| postfix: call, index, `.name`, `.name(..)`, `.*`, `?`, `#(..)`, `@ proof` | |

```
prefix      = (`-` | `!` | `*` | `&` `mut`? | `take`) prefix   -- `*x`: the value that `x` leads to
            | `..` expr? | `..=` expr
            | (`move` | captures generics?)? `|` list(alternative (`:` type)?) `|` (`->` type)?
              (needs block | expr)               -- a closure; needs only outside a condition or subject
            | (`forall` | `exists`) `|` list(alternative (`:` type)?) `|` expr
            | `return` expr? | `break` (expr | entries)?
            | postfix
postfix     = atom ( `(` list(expr) `)`
                   | `[` expr `]`
                   | `.` name generic-args? (`(` list(expr) `)`)?
                   | `.` number
                   | `.*`                            -- the same as a prefix `*`, until no file uses it
                   | `?`
                   | entries                         -- permissions and proofs passed
                   | `@` ( name | `_` | `(` list(expr) `)` )   -- the proof it is built from
                   )*
condition   = link (`&&` link)*   -- top-level let links cannot be joined by ||
link        = `let` pattern bindings? `=` expr | expr
atom        = literal | `_` | path | `<` type `as` type `>` `::` path
            | `(` name `:` expr `)`      -- named condition
            | path `{` list( name (`:` expr)? ) `}`
            | `(` `)` | `(` expr `)` | `(` expr `,` list(expr) `)`
            | `[` list(expr) `]` | `[` expr `;` expr `]`
            | block
            | `if` (name `:`)? condition block (`else` (if | block))?
            | `match` expr `{` ( (name `:`)? pattern (`if` expr)? `=>` expr `,`? )* `}`
            | `while` (name `:`)? condition gives? block (`else` block)?
            | `loop` gives? block
            | `for` pattern bindings? `in` expr gives? block (`else` block)?
            | `using` (`<` alternative `>`)? expr (`as` alternative)? block
            | `try` block                    -- where the `?`s in it go
            | `asm` name (`[` list(name `=` expr) `]`)? block   -- instructions, after the registers' first values
            | `continue`
            | `prove` `!`? `(` expr `)` (`by` expr)?
            | `unfold` `!` `(` expr `)`
            | name `!` `(` bang-args `)`                -- a built-in form
            | name `!` `(` list(expr) `)`               -- a use of a macro
            | template | splice
            | format
captures    = `[` list((`&` `mut`? `*`?)? (name | `self`) | `mut` name) `]`    -- manifest builds only, move in loose sources only
template    = `` ` `` template-code `` ` ``
template-code = expr                  -- Expr
              | type                  -- Type
              | pattern               -- Pat
              | stmt*                 -- Stmts
              | impl                  -- Impl
              | item*                 -- method sequence inside an Impl producer
              | item | splice         -- Fn, Struct, Enum
              | (item | splice)*      -- Items
              | (token | splice | template)*  -- no category supplied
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

In a quoted parameter list, a splice without a type occupies the receiver
slot. With a colon it names a typed parameter. This applies only inside
the parentheses. A reference such as `&$me` borrows the receiver.

Inside a template a function may have a name splice. A splice directly
after its name stands for the whole signature, including the parameter
list and any return type. In that form the block follows immediately.
The block can contain statement fills, including `$for` with a nested
`$match`. Which declaration a splice can read is checked during expansion.

An `Elems` template holds comma-separated expressions. Inside a quote,
a `$for` can supply elements of an array, tuple or `Elems` template. Its
braces delimit another element list. Both positions of `[value; count]`
require single expressions.

Inside a quoted implementation, a splice can supply a sequence of
members. A `$for` fill also supplies members. Its braces delimit an
item list. In a function returning `Impl<S>` a separate quote beginning
with a declaration, or an empty quote, can build an `Items` value.

The built-in forms of chapter 20 and what each takes between its
parentheses:

| Form | Arguments |
|---|---|
| `snap!`, `model!`, `final!` | one place |
| `held!` | one value |
| `decide!`, `classical!` | one proposition |
| `matches!` | an expression, a pattern and an optional `if` guard |
| `assume!` | one proposition, or `_` |
| `cfg!` | one configuration predicate |
| `offset_of!` | a type, a comma, and the name or number of a field |
| `abort!` | none |
| `debug!` | one formatting literal |
| `assert!` | a condition, then optionally a message |
| `assert_eq!` | two values, then optionally a message |

Any other bare `name!(..)` is read as a form with any expressions as
arguments, and name resolution reports that it does not exist. A built-in
form after `::` is an error: a form is never qualified.

In a `using` head, a top-level `as` introduces the binding pattern.
Parenthesize a cast in that position. The body is required.

An expression may end in `by` and a postfix proof. Parenthesize this
form in a condition or loop head. A bare `compute` or `linear` after `by`
selects a proof procedure. A call such as `by compute(n)` and a
parenthesized proof such as `by (compute)` are ordinary expressions.

## Choices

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
4. **Comparisons chain in one direction.** A chain can mix `<` and `<=`, or
   `>` and `>=`. Equality (`==`, `===`) fits either direction. Neither `!=`
   nor `!==` chains.
5. **Precedence** is the table above. It is C's and Rust's where they
   agree, with `==>` below `||`, and `<==>` below `==>`.
6. **Contextual words** (`needs`, `gives`, `by`, `take`, `derive`, `perm`,
   `mod`, `pkg`) are not reserved.
7. **`'a`** is not a token: a lifetime is an ordinary logical parameter.
8. **A string does not span lines.**
9. **Attributes** can also precede expressions in explicit modules.
   Derives have their own grammar. Configuration selection follows parsing.
10. **Macro declarations** are module items. A block or template cannot declare a macro.
10. **`..` in a list of declarations, fields or contracts** stands for
    "others that do not matter here". Later stages check where
    an elision is permitted.
11. **Bitwise `&` `|` `^` hold tighter than comparisons**, as in Rust and
    unlike C.

## What the parser guarantees

- It reads any text to the end and returns a tree containing every token,
  in order. What it could not place is inside `Error` nodes.
- An `Error` node is never without a diagnostic.
- One mistake is reported once: after an error, the rest of the statement,
  list element or declaration it is in is passed over silently.

## Checked examples

These are syntax fragments in complete files. Names need not resolve.
The formatter test parses every example in its indicated mode and checks
the exact layout. Together they exercise every kind in a clean syntax tree.
Run `cargo test -p proverb-fmt --test grammar` from `compiler/`.

### Historical fixtures with loose imports and visibility

```proverb-loose
use data::{Key as Id, Value};

pub(pkg) fn lookup() {
    let f = move |x: u32| x + 1;
}
```

### Scripts

```proverb
#!/usr/bin/env proverb
---proverb
[package]
name = "script"
---

fn main() {
    debug!(f"answer {answer:02x}");
}
```

### Modules and imports

```proverb
mod data;

pub(crate) mod store {
    pub use crate::data::{self, Key as Id, values::*};
}

fn capture(n: u32) {
    apply([n] |x| x.wrapping_add(n));
    apply(
        [n] |x| needs(&Abort) {
            x + n
        },
    );
    spawn([n]<t> || on<t>(n));
}

spec mod api {
    fn get();
}

impl mod api {
    fn get() {}
}

import c "math.h" {
    extern fn abs(x: i32) -> i32;

    extern fn strlen(s: const Ptr<u8>) -> usize;

    fn each(items: &[u32], f: extern fn(&u32) needs(&Abort)) needs(&Abort);
}

import c "list.h" {
    pub trusted "a list keeps nothing outside itself"
    struct list;
}
```

### Expression templates

```proverb
macro fn twice(x: Expr<u32>) -> Expr<u32> {
    `$x + $(x)`
}

fn example() -> u32 {
    twice!(1u32)
}
```

### Macro arguments, types, patterns and registration

```proverb
derive Label using make;

fn read(x: int_type!(), y: bool) -> u32 {
    match y {
        yes!() => report!(x, flag = true),
        _ => 0u32,
    }
}
```

### Generated functions

```proverb
macro fn traced(name: Name, f: Fn) -> Fn {
    `fn $name $(f.signature) {
        note($(f.name));
        $f($(f.arguments))
    }`
}

traced!("traced_add", add);

macro fn by_mode(n: Name, f: Fn) -> Fn {
    `fn $n $(f.signature) {
        $for p in f.params {
            $match p.mode {
                Mode::Ref => {
                    note();
                },
            }
        }
        $f($(f.arguments))
    }`
}
```

### Method parameters in templates

```proverb
macro fn attach<S>(s: Struct<S>) -> Impl<S> {
    let me: Var<S> = Var::receiver();
    let other: Var<S> = Var::new("other");
    `impl S {
        fn eq(&$me, $other: &Self) -> bool {
            $me == $other
        }
    }`
}
```

### Computed method lists

```proverb
macro fn accessors<S>(s: Struct<S>) -> Impl<S> {
    let mut methods: Items = ``;
    for f in s.fields {
        methods += `fn $(concat("get_", f.name))(&self) -> &$(f.ty) {
            &self.$f
        }`;
    }
    `impl S {
        $methods
    }`
}
```

### Data and signatures

```proverb
pub const fn first(n: u32) -> u32 {
    n
}

#[derive(Clone, Model(derive(Eq)), table(slots = width(1, 2), enabled = true))]
pub struct Pair<T>(pub T, T);

struct Buffer<T, const N: usize = 4> {
    items: [T; N],
    ..,
}

#[repr(C)]
#[derive(TryFromBytes)]
struct Span {
    lo: u32,
    hi: u32,
    #[check(lo <= hi)]
    ordered: @(lo <= hi),
}

#[repr(transparent)]
struct Meters<T> {
    value: T,
}

#[repr(C, align(16))]
struct Block {
    data: [u8; 16],
}

#[repr(align(ALIGN))]
struct Aligned<T, const ALIGN: usize> {
    value: T,
}

#[repr(C, i8)]
enum Message<T> {
    Empty = -1,
    Data(T) = 4,
    Done,
}

enum Maybe<T> {
    No,
    Yes(T),
}

#[repr(C, u8)]
extern enum Event {
    Closed,
    Moved(i32, i32),
}

#[repr(C)]
union Bits {
    Byte(u8),
    Word(u32),
}

trait Read: Base {
    type Item;

    fn read(&self) -> Self::Item;
}

impl<T> Marker for T {}

impl Read for Input {
    type Item = u8;

    fn read(&self) -> u8 {
        self.next()
    }
}

type Output<T> = <T as Read>::Item;

type Map = fn(&[u8]) -> (u8, u8);

type Filter = |u8| -> bool;

type Transform = A -> B;

const LIMIT: usize = 4;

static mut COUNT: u32 = 0;

trusted "external"
fn stop() -> !;
```

### Contracts and permissions

```proverb
#[derive(Phantom)]
struct Own<p: Ptr> {
    _seal: (),
}

#[derive(Phantom)]
struct Access<p: Ptr> {
    own: Own<p>,
}

fn split(x: u32) -> (n: u32, @(n === x)) {
    (x, _)
}

prop Ready(x: u32) {
    Now() => {
        true
    }
}

#[decidable(prove!(valid(x) <==> x > 0))]
logic fn valid(x: u32) -> Prop {
    x > 0
}

open logic fn small(x: u32) -> Prop {
    x < 10
}

fn read<T>(x: T) -> (r: u32) where T: Read<Item = u32> needs(mut own: Own(x)) gives(@(r >= 0)) {
    let v # { own: next } = fetch(x) # { own: own };
    v
}
```

### Conditions, loops and scopes

```proverb
fn walk(xs: Items) {
    using <k> scope() as region {
        visit(region);
    }
    while h: let Some(x) = next() && x > 0 gives(@(done())) {
        continue;
    } else {
        finish();
    }
    for x # (step) in xs gives(@(done())) {
        visit(x);
    }
    loop gives(@(true)) {
        break # (proof);
    }
    let sum: Option<u32> = try {
        let x # known = first(xs)?;
        x + second(xs)?
    };
    let high = asm x86_64 [rax = a, rcx = b] {
        mul(rcx);
        rdx.get()
    };
    asm aarch64 {
        nop();
    }
    if ok: (h: valid(x)) && ready {
        return x;
    } else {
        fallback()
    }
}
```

### Patterns

```proverb
fn inspect(x: Value) {
    let (a, _) = pair;
    let &y = ptr;
    let Some(v) @ proof = input;
    let Boxed::<T>(item) = value;
    match x {
        0..=9 | 12 => true,
        [first, rest @ ..] if first > 0 => false,
        p @ Point { x: y, .. } => test(p),
        Color::Blue => true,
        (other) => matches!(other, Some(v) if v > 0),
    }
}
```

### Expressions

```proverb
fn values() {
    let a = [1, 2, 3];
    let b = [0; 4];
    let p = Point { x: a[0], y: 2 };
    let f = |x: u32| x + 1;
    let c = (f(p.x)?, -3.5, 'a');
    let d = <T as Read>::read(&p);
    let r = 0..n;
    let s = take value;
    let m = &mut x;
    let v = [
        #[cfg(test)]
        f(1),
    ];
    let z = unknown!(_);
    abort!();
}
```

### Proofs and operators

```proverb
fn reasoning() {
    let a = forall |x: u32| x >= 0;
    let b = exists |y: u32| y < 10;
    let c = 0 <= i < n;
    let d = !(a || b) ==> c;
    let e = a <==> b;
    let eq = x == y;
    let f = x != y;
    let g = x === y;
    let h = x !== y;
    let t = Now() @ proof;
    prove!(true) by compute;
    prove!(_) by |g: Goal| g.open(names!(max, a::min)).linear();
    unfold!(valid(0));
    assume!(true);
    decide!(false);
    classical!(false);
    assert!(a);
    assert_eq!(x, y);
    let offset = offset_of!(Packet, values);
    let state = (snap!(x), model!(x), final!(x), held!(x), cfg!(test));
}
```

### Assignments

```proverb
fn update() {
    x = p.* as u32;
    p.*.at[1] = r.*[0] * r.*.*;
    x += 1 by proof;
    x -= 2;
    x *= 3;
    x /= 4;
    x %= 5;
    x ^= 6;
    x = x ^ 1;
    x = (x + 1 - 2) * 3 / 4 % 5;
}
```
