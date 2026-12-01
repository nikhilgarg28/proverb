# What elaboration does

This is a description of `proverb-elab`. It translates a program that the
front end accepted into the core of chapter 13, as `elab.table` says, and
hands the result to the core checker. It covers the first slice of the
compiler plan, plain programs; everything else is reported as P0300 and
left out of the core program.

## Input and output

The input is what name resolution made and what type checking kept with
`check_with_locals`: the signatures, and the type of every expression and
local of every body. The output is a core `Program`: its structs, enums and
functions, with no permissions and no logical parameters. `proverb elab
--core <dir>` prints it as JSON.

The standard library is read with every program and is not translated: its
functions are declared with their bodies still to be written
(`mod.std.pending`).

## What is covered

| Surface | Core |
|---|---|
| `u32`, `bool`, `()`; a struct or enum of the program with no generic parameters | `int(32)`, `bool`, `()`, the named type. A struct or enum is `plain` when it is not declared `!Discard`, does not implement `Drop`, and every part is plain |
| A function, an associated function, a method | A core function. One in the root module of the first package keeps its name; any other is named by its module's path, `a::b::name`; a method by its type, `Type::name`. A receiver is the parameter `self`, with its mode |
| `let x = e;`, `let x;` | `var x: T;` and, with a value, the statements computing `e` into `x` |
| A place in value position | `copy p` if its type is `Copy`, else `move p`. A place is a local or a field of a local |
| A value with no place | A temporary `_tN`, declared where it is computed, ended with its block |
| `x = e;`, `x += e;` | The new value computed first; the old one moved into a temporary, so that the core assigns to a moved-out place; then `x := ..` |
| `a + b`, `-`, `*`, `/`, `==`, `<` | `add`, `sub`, `mul`, `div`, `eq`, `lt` |
| `a > b`, `a <= b`, `a >= b`, `a != b` | `lt` with the operands swapped, or `lt` or `eq` and a negation |
| `!c`, `a && b`, `a \|\| b` | A `case` on the operand; the right operand of `&&` and `\|\|` only in the branch that needs it |
| `if`, with or without a value | `case` on the condition, each branch a block; the value assigned to a temporary in each branch that reaches its end |
| `match e { V(x, ..) => .. }` on an enum | `case` by value on the scrutinee, one arm per variant in the enum's order; `_` stands for each variant no arm names |
| `loop`, `while c` | `loop L { .. }` ending in `continue L`; `while` tests `c` at the top and breaks |
| `break`, `continue`, `return` | `end` for every local of the scopes left, then `break L`, `continue L`, or `return` |
| A call, a method call | The call, each argument with its parameter's mode |
| A struct literal, a variant | `S { f = o, .. }` in the order the struct declares its fields; `E::V(o..)` |
| `assert(c)`, the function of `std::ops` | `assert` |
| `needs(@(p))`, `gives(@(p))` | The function's `needs_p` and `gives_p`, one term for each part of `p` joined by `&&`. A named result is `result` |
| `prove(p)`, `prove(p) by _` | `prove` for each part of `p`; the core's search stands in for the hole |
| In a proposition: a literal, a parameter, a local, the result; `+ - * /`; `==` and `===`, `!=`, `<`, `>`, `<=`, `>=`; `!` | `Nat`, `Bool`, `Var`; `add`, `sub`, `mul`, `div`; `eq`, `ne`, `lt`, and `lt` swapped or negated; `not` |
| The end of a block | `end x` for each local declared in it, newest first |

## What is checked here

| Rule | Code |
|---|---|
| a local declared with no value is assigned once, and not in a loop, unless `mut` (`values.local`) | P0302 |
| it is read only where every path has assigned it (`values.local`) | P0303 |

Whether a value is used after it is moved, and whether a linear value is
used, are not checked by the front end yet: the core checker finds them,
and they are reported as P0301 with its message and the function it names.

## Not covered yet

Reported as P0300, the function or declaration left out:

- every other type: other integers, floats, `char`, `str`, tuples, arrays,
  slices, `Ptr`, `Option` and `Result`, generic types. The other unsigned
  integers wait on the core, which gives every integer literal the type
  `int(32)` ([issues/core-literal-width.md](../../../issues/core-literal-width.md));
- generic functions; accessors, functions that return by `&` or `&mut`;
- a call of a function of the standard library other than `assert`;
- in a contract or a `prove`, a permission, a proof written out, and any
  proposition beyond those above (`||`, `==>`, quantifiers, `match`,
  calls of logic fns, `final`); logic fns and the rest of logical code;
  constants, statics, interfaces and their implementations;
- aliases, `let x = &p;`; patterns in `let`; nested patterns, guards, a
  `match` on a borrow or on anything but an enum;
- assignment to a field, which needs `unpack` and `pack`; a field of a
  field;
- `let mut x;` with no value; `break` with a value; closures and `for`.

A `match` by value moves the scrutinee in every arm. `values.match.move`
moves it only in an arm whose pattern binds something by value; until that
is done, a non-`Copy` scrutinee used after a `match` that binds nothing is
rejected by the core.
