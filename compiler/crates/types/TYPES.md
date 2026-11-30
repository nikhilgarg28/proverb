# What type checking does

This is a description of `proverb-types`. It checks the runtime code of
each function body: what type each expression has, and whether each value
is used as its type and its mode allow. Logical code, ownership and
contracts are later stages'. Where the specification is silent the crate
had to choose; each choice is listed under [Choices](#choices) and put to
the owner in
[issues/type-checking-choices.md](../../../issues/type-checking-choices.md).

## Input and output

The input is what name resolution made. The output is a list of errors
for each file, and, with `proverb check --types`, the type found for each
local.

Signatures are read first, once: the fields and variants of each struct,
enum and union, the type of each constant and static, the parameters,
modes and result of each function, and each `impl` block. Then each body
is checked against the signatures alone, never against another body
(`mod.check`). Bodies do not depend on each other, so they are checked in
parallel, and so are the files whose signatures are read.

## Types

| Type | Written |
|---|---|
| the primitive types | `i8` .. `isize`, `u8` .. `usize`, `f32`, `f64`, `bool`, `char`, `str` |
| tuples, arrays, slices | `(A, B)`, `[T; 4]`, `[T]` |
| a struct, enum or union of the program | with its generic arguments |
| `Option`, `Result`, `Ptr` | the standard types with known variants |
| a generic parameter | of the function or its `impl` |

Anything else is a type this stage does not know: the standard types that
have no declaration yet (`Vec`, `Box`, the text types), logical types,
proofs and permissions, function pointers and closures. Such a type agrees
with every type, and nothing done with a value of it is checked here. A
type that could not be found, because an error was reported, agrees with
every type too, so that one mistake is reported once.

Inside a body, types are inferred: what an expression is expected to be
is passed down, and what it is found to be is unified with that. A number
without a suffix has the type its use gives it.

## What is checked

| Rule | Code |
|---|---|
| an expression has the type its place requires | P0200 |
| a call has an argument for each parameter; a variant, a value for each it holds; a type, its generic arguments | P0201 |
| an argument is written with its parameter's mode; an accessor's result is borrowed as it returns it (`values.modes.call-site`) | P0202 |
| a field or method exists on the type | P0203 |
| a field or method is used where its visibility reaches (`mod.vis.fields`) | P0204 |
| a struct is built with each runtime field once; a struct pattern names every field or ends with `..` | P0205 |
| an operator is defined on its operands' type (`ops.int.bits`, `ops.int.convert`) | P0206 |
| an integer literal is a value of its type | P0207 |
| something fixes the type of every number | P0208 |
| a name used as a value is a value, and one used as a type is a type | P0209 |
| a place is assigned or borrowed by `&mut` only through `mut` or `&mut` (`values.local`) | P0210 |
| a borrow is not used as a value (`values.second-class`) | P0211 |
| `break` and `continue` are inside a loop; only `loop` has a value (`ops.loop`) | P0212 |
| runtime code has no operator of the logic (`logic.eq`) | P0213 |
| a `match` has an arm for every value | P0214 |
| every part of a `Copy` type is `Copy` (`types.class.copy`) | P0215 |
| a type with a linear part declares `!Discard` or implements `Drop`, not both (`types.class.discard.fields`) | P0216 |
| no type contains `&` or `&mut` (`values.modes.syntax`) | P0217 |
| no type alias is defined in terms of itself | P0218 |
| two own methods of a type do not share a name, and a call does not mean two methods (`mod.method.clash`) | P0219 |
| only a place is assigned, borrowed, or named by `let x = &..` (`values.place`) | P0220 |

A function whose declaration has a syntax error in it is not checked: its
tree may be the parser's guess.

## Not checked yet

- Methods of the standard types, of the primitive types and of generic
  parameters' bounds, and the signatures of interface methods called
  through a default body: they are not declared to this stage.
- Whether an interface's methods are callable where the call is
  (`mod.method.outside`): a method of an interface implemented in another
  module is called as if it were imported.
- Bodies of nested functions, closures, `logic fn`s, and bodies elided as
  `{ .. }`; contracts, proofs and every other piece of logical code.
- Whether a generic parameter's bounds give the operators and methods
  used on it: on a value of a generic type, everything is accepted.
- Exhaustiveness below the top level of a pattern.
- That an interface's implementation matches the interface.

## Messages

A mismatch names both types, and points at what made the expected one
expected: the parameter, the field, the annotation, the result, the first
branch or arm, the first `break`, the other operand. Where a declaration
is in another file, its line is shown. Between integer types the message
says whether `as` can abort, and a literal's suffix is offered to be
changed. A wrong mode at a call offers the mode of the parameter. A local
that cannot be changed through says how to make it changeable, by what
declared it: a `let`, a parameter, `self`, an alias, a `match` on a
borrow.

## Choices

1. **A number nothing fixes is an error**, P0208. No type is assumed for
   it: Rust takes `i32` and `f64`.
2. **Equality** is defined on the primitive types and `Ptr`, on tuples,
   `Option` and `Result` whose parts have it, and on a type of the program
   that implements `PartialEq` or `Eq`. **Ordering** is defined on numbers
   and `char`, on tuples whose parts have it, and on a type of the program
   that implements `PartialOrd` or `Ord`. Neither is defined on arrays or
   slices until the library says so.
3. **`&`, `|` and `^` are defined on integers only**, as `ops.int.bits`
   says; not on `bool`, where Rust has them.
4. **A shift amount has the type of the value shifted.** Rust takes any
   integer.
5. **`as` converts between integer types only**, as `ops.int.convert`
   says: not between floats and integers, nor from `bool` or `char`.
6. **Unary `-` on an unsigned type is an error**, a literal's included:
   `-1u32`.
7. **`let x;` with no value may be assigned once without `mut`.** The
   specification has no such form; one litmus program uses it. Whether it
   is assigned twice is for the stage that follows moves.
8. **A struct is built without its logical fields**: a proof, a
   permission or a logical value is the logic's to supply.
9. **A method with no visibility keyword is visible only in its file**, as
   any declaration with none is (`mod.vis.default`). Name resolution left
   this open (its choice 9).
10. **A call is a place when the function returns by `&` or `&mut`**, or
    when this stage does not know the function; a method call always is,
    until the methods of the standard types are declared.
11. **A named result of a logical type is a part of the result's tuple**,
    of a type this stage does not know: `-> (found: bool, i: Nat)` returns
    a pair.
12. **`isize` and `usize` are 64 bits wide** for the range of a literal.
13. **A `loop`, `while`, `for`, `if` or `match` written as a statement,
    before the last, has the value `()`**, `;` or not.
