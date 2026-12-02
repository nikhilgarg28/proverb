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
| Fixed-width 8/16/32/64-bit integers, `bool`, `()`; a struct or enum of the program with no generic parameters | `int(width)` or `sint(width)`, `bool`, `()`, the named type. A struct or enum is `plain` when it is not declared `!Discard`, does not implement `Drop`, and every part is plain |
| An extern declaration | Preserve private C versus unrestricted public export linkage. Extern structs retain qualification and publication. Resolved extern aliases publish target typedefs only when unrestricted public |
| A function, an associated function, a method | A core function. One in the root module of the first package keeps its name; any other is named by its module's path, `a::b::name`; a method by its type, `Type::name`. File-private duplicates and block-local functions have internal declaration suffixes so their identities survive removal of lexical scopes. Noncapturing block-local functions are collected before their bodies, so forward calls lower normally. A receiver is the parameter `self`, with its mode |
| `let x = e;`, `let x;` | `var x: T;` and, with a value, the statements computing `e` into `x` |
| A place in value position | `copy p` if its type is `Copy`, else `move p`. A place is a local or a field of a local |
| A value with no place | A temporary `_tN`, declared where it is computed, ended with its block |
| `x = e;`, `x += e;` | The new value computed first; a Copy or borrowed old value moved into a temporary; for an owned plain non-Copy local the old binding ends without reading it, so it may have been unavailable after a join; then `x := ..` |
| `p.f = e;`, `p.f += e;`, on a local or a parameter | The new value computed first; `unpack p` if `p` is whole; the old value moved into a temporary unless the field is moved out; then `p.f := ..` |
| A field moved out, `let y = p.f;` | `unpack p` if `p` is whole, then `move p.f` |
| `let S { f, g: y, .. } = e;` | A temporary holding `e`, opened with `destruct`; each field named moved or copied into a local of its own. A linear struct is consumed this way: its place is never packed again |
| A place used as a whole, by passing, borrowing, returning or replacing it, or read in a proposition | `pack p` first if it is open |
| `a + b`, `-`, `*`, `/`, `==`, `<` | `add`, `sub`, `mul`, `div`, `eq`, `lt` |
| `a > b`, `a <= b`, `a >= b`, `a != b` | `lt` with the operands swapped, or `lt` or `eq` and a negation |
| `!c`, `a && b`, `a \|\| b` | A `case` on the operand; the right operand of `&&` and `\|\|` only in the branch that needs it |
| `if`, with or without a value | `case` on the condition, each branch a block; the value assigned to a temporary in each branch that reaches its end |
| `match e { V(x, ..) => .. }` on an enum | `case` by value on the scrutinee, one arm per variant in the enum's order; `_` stands for each variant no arm names |
| `loop`, `while c` | `loop L { .. }` ending in `continue L`; `while` tests `c` at the top and breaks |
| `break`, `continue`, `return` | `release` for every alias of the scopes left, `end` for every local of them, then `break L`, `continue L`, or `return` |
| A call, a method call | The call, each argument with its parameter's mode |
| A struct literal, a variant | `S { f = o, .. }` in the order the struct declares its fields; `E::V(o..)` |
| `assert(c)`, the function of `std::ops` | `assert` |
| `needs(@(p))`, `gives(@(p))` | The function's `needs_p` and `gives_p`, one term for each part of `p` joined by `&&`. A named result is `result` |
| `prove(p)`, `prove(p) by _` | `prove` for each part of `p`; the core's search stands in for the hole |
| In a proposition: a literal, a parameter, a local, the result; `+ - * /`; `==` and `===`, `!=`, `<`, `>`, `<=`, `>=`; `!` | `Nat`, `Bool`, `Var`; `add`, `sub`, `mul`, `div`; `eq`, `ne`, `lt`, and `lt` swapped or negated; `not` |
| `p.f` in a proposition; `final(p)` of a `&mut` parameter | `.f` applied to `p`'s term; `final p` |
| `let x = &p;`, `let x = &mut p;`, `p` a local, a field of one, or a field of an alias | `hold x = & p` or `hold x = &mut p` (`core.check.alias`); for a field, `unpack` of what it is in first, unless that is held by `&` |
| The end of a block | `release x` for each alias bound in it, newest first; then `end x` for each local declared in it, newest first |

### Open places

Elaboration follows, on each path, which struct places are open and which
of their fields are moved out (`values.open`). A place is opened where a
field of it is first moved out or changed, and closed where it is next used
as a whole. Where paths meet, after an `if` or a `match`, at a loop's head
and after it, every open place whose fields all hold values is closed, so
the places still open there are those with a field moved out, and they must
be the same on every path. Before a return, the same is done, and a `&mut`
parameter must be whole.

### Aliases

An alias, `let x = &p;` or `let x = &mut p;`, names the place `p` from the
binding to the end of the block (`values.alias`). In the core it is a hold
of `p` that binds `x` (`core.check.hold`), released at the end of the block
and before every `return`, `break` or `continue` that leaves it
(`core.check.alias`, `core.check.hold.exit`). A use of `x`, or of a field of
it, is a use of the name the hold binds, so the core's rules for a hold are
those of `values.alias.meaning`, and an alias made through another is a hold
of a field of that one's name. A value that names an alias and leaves its
block, as the block's value or a returned one, is put in a temporary before
the alias is released.

A hold of a field of a place opens the place first, with `unpack`, so that
its other fields can be used while the hold lasts (`values.exclusive.fields`);
the place stays open while a field of it is held. A place held by `&`, by a
parameter or another alias, is not opened, and nothing changes it.

The core rejects a use of a place against a hold; so that the error has a
place in the source, these are checked here first:

- every use of a place, in runtime code and in propositions, against the
  aliases that last. While a `&mut` alias lasts, a place that overlaps its
  place is used only through it; while a `&` alias lasts, such a place is
  read and not changed. A local overlaps each of its fields; two fields of
  one place do not overlap;
- nothing is moved out through a `&` alias, as nothing is moved out of a
  parameter taken by `&`, which is checked here too;
- the place of a `&mut` alias holds a value where the alias is released
  (`values.alias.whole`). Its value may be moved out as a whole for a while,
  and then nothing is read through it until it is given a value again.

Assigning through a `&` alias, and borrowing through it by `&mut`, are type
checking's (P0210).

## What is checked here

| Rule | Code |
|---|---|
| a local declared with no value is assigned once, and not in a loop, unless `mut` (`values.local`) | P0302 |
| it is read only where every path has assigned it (`values.local`) | P0303 |
| a place is used as a whole only when no field of it is moved out (`values.open.close`) | P0304 |
| where paths meet, the same fields are moved out on each (`values.open.join`) | P0305 |
| a place held by `&mut` is whole when the function returns (`values.open.borrowed`) | P0306 |
| while an alias lasts, what overlaps its place is used only through it, or only read (`values.alias.exclusive`) | P0307 |
| nothing is moved out of a place held by `&`, a parameter or an alias (`values.alias.meaning`) | P0308 |
| the place of a `&mut` alias is whole where its block ends and where control leaves it (`values.alias.whole`) | P0309 |
| an alias whose value is moved out is not used until it is given one again | P0310 |

Whether a value is used after it is moved, and whether a linear value is
used, are not checked by the front end yet: the core checker finds them,
and they are reported as P0301 with its message and the function it names.

## Not covered yet

Reported as P0300, the function or declaration left out:

- pointer-width integers without a chosen target, floats, `char`, `str`, nonempty tuples, arrays, slices, `Ptr`, `Option` and `Result`, generic types; arithmetic beyond `u32`;
- proof and permission fields in source structs (reported instead of silently erased);
- generic functions; accessors, functions that return by `&` or `&mut`;
- a call of a function of the standard library other than `assert`;
- in a contract or a `prove`, a permission, a proof written out, and any
  proposition beyond those above (`||`, `==>`, quantifiers, `match`,
  calls of logic fns, `final`); logic fns and the rest of logical code;
  constants, statics, interfaces and their implementations;
- an alias of an element, of a dereference or of a place an accessor
  yields; an alias with a tuple pattern (`values.alias.tuple`); a place
  taken apart through an alias; patterns in `let` other than a name and a
  struct's fields; nested patterns, guards, a `match` on a borrow or on
  anything but an enum;
- a field of a field; a proposition about a place with a field moved out;
- a `Drop` type's fields dropped one by one when it goes out of scope open
  (`values.open.owned`), and every other drop of a value that is not plain;
- `let mut x;` with no value; `break` with a value; closures and `for`.

A `match` by value moves the scrutinee in every arm. `values.match.move`
moves it only in an arm whose pattern binds something by value; until that
is done, a non-`Copy` scrutinee used after a `match` that binds nothing is
rejected by the core.

Defined extern signatures and marked types are admitted by type checking
before elaboration. The core checker independently validates this metadata
before erasure. Source visibility is preserved separately from C linkage:
ordinary `pub` items remain internal to the foreign artifact, and restricted
extern visibility produces private C linkage. A source-to-C integration test
checks headers and separately compiled callers, including an explicit guard
that establishes an internal callee's precondition.
