# What type checking does

This is a description of `proverb-types`. It checks the runtime code of
each function body: what type each expression has, and whether each value
is used as its type and its mode allow. Logical code, ownership and
contracts are later stages'. The accepted choices are recorded in
[issues/type-checking-choices.md](../../../issues/type-checking-choices.md);
this document distinguishes implemented checks from later-stage gaps.

## Input and output

The input is what name resolution made. The output is a list of errors
for each file, and, with `proverb check --types`, the type found for each
local.

`cargo xtask lean-compare types` compares this stage with a second
implementation, written in Lean from the specification and the choices
below (`lean/Reference/Types.lean` and `Check.lean`,
`design/lean-references.md`). It reads the compiler's resolution of the
same trees, and the two are compared on each function's signature, the
type of each expression and each local of a body, and the errors of the
codes the reference covers. Bodies with logical code in them are not
compared yet, and are counted. CI runs it.

Signatures are read first, once: the fields and variants of each struct,
enum and union, the type of each constant and static, the parameters,
modes and result of each function, and each `impl` block. Then each body
is checked against the signatures alone, never against another body
(`mod.check`). Bodies do not depend on each other, so they are checked in
parallel, and so are the files whose signatures are read.

Block-local function signatures use the declaration index produced during
name resolution. Finding those declarations requires no additional walk of
function bodies in this stage.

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
without a suffix has the type its uses in the body give it, and is an
`i32` or an `f64` if nothing fixes one (`types.primitive`). A number
written directly under `as` takes the type it is converted to, as in Rust. The variable of a `for` over a range is an integer of the type of the
range's ends (`ops.for`); over anything else it has a type this stage
does not know, as the iterator's items do.

## What is checked

| Rule | Code |
|---|---|
| an expression has the type its place requires | P0200 |
| a call has an argument for each parameter; a variant, a value for each it holds; a type, its generic arguments | P0201 |
| an argument is written with its parameter's mode; an accessor's result is borrowed as it returns it (`values.modes.call-site`) | P0202 |
| a field or method exists on the type | P0203 |
| a field or method is used where its visibility reaches (`mod.vis.fields`) | P0204 |
| a struct is built with every declared field once, including logical fields; a struct pattern names every field or ends with `..` | P0205 |
| an operator is defined on its operands' type; a shift amount is a `u32` (`ops.int.bits`, `ops.int.convert`) | P0206, P0200 |
| an integer literal is a value of its type (`types.primitive`) | P0207 |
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

- General generic-bound method/implementation resolution and trait
  default-body dispatch remain unsupported. Concrete integer instance
  methods use their declared signatures. Deferred generic conversions
  (`truncate`, `try_from`, `narrow`) still have no checked call machinery.
- Whether a trait's methods are callable where the call is
  (`mod.method.outside`): a method of a trait implemented in another
  module is called as if it were imported.
- Bodies of nested functions, closures, `logic fn`s, and bodies elided as
  `{ .. }`; contracts, proofs and every other piece of logical code.
- Whether a generic parameter's bounds give the operators and methods
  used on it: on a value of a generic type, everything is accepted.
- Exhaustiveness below the top level of a pattern.
- That a trait's implementation matches the trait.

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

## Accepted type and numeric checks

Equality and ordering are available componentwise for tuples, arrays and
slices, with no tuple arity cap. Option/Result comparisons require their
components' comparison support even for None or a payloadless variant.
The library has explicit conditional implementations; their generic bodies
are not yet verified through core. User aggregates still require explicit
implementations, identified by the resolved standard comparison trait,
not its local spelling. Boolean and same-type pointer ordering are admitted;
this source availability check does not implement pointer address semantics.

Every struct-literal field is explicit, including logical values, proofs
and permissions. This stage checks presence, duplicates and visibility;
proof-hole solving and lawful permission transfer remain later-stage work.
Non-tail block statements without a semicolon must have unit type; a
semicolon does not establish that a linear value may be discarded.

Integer literals and cast diagnostics use `Checked.sigs.target`, including
32/64-bit size-type bounds. Source size types stay nominally distinct from
fixed-width types. Elaboration resolves them before core validation, and
core/erased artifacts retain target assumptions. Integer casts retain the
existing baseline; char-to-u32 is the one extra admitted pair. Unsigned
negation rejects even negative zero after inference settles.

Concrete integer instance and declared associated calls use the selected library declarations,
including argument modes/counts/types, visibility and result types. Removed
saturating shifts report P0203. Unknown/inference-variable receivers and
general generic conversion calls retain the unsupported boundary. Universal
place methods (`lend`, `lend_mut`) and static acquisition/release also
remain unchecked when no concrete declaration exists. These
must not be described as complete integer method elaboration.

The independent Lean comparison runs separately at both target widths and
includes P0205/P0207. It reports omitted constant/static initializer checks,
logical type-index identity, generic comparison bounds and conversion calls.
A body-only omission retains signature comparison; an explicitly unsupported
signature has its own reported skip flag. Agreement is regression evidence,
not proof of source-to-core preservation.

## Defined extern traits

`foreign` checks the conservative rule from `trust.abi`: every defined
extern, including private and unused callbacks, uses admitted by-value
inputs and results, with no generic or logical inputs, nonempty needs or
permission outputs. A by-value receiver is checked like any other input.
Unit may be a void result; pure gives propositions remain checked by later
stages. Extern type declarations are checked even when unused, recursively
from their complete fields. Arithmetic scalars qualify intrinsically;
nonempty Copy/Discard structs require explicit qualification. Enums, unions,
logical types and unadmitted representations produce P0222. Transparent
aliases retain their target's qualification. No runtime checks are inserted.
Nominal eligibility is computed once before parallel body checking; extern
alias targets are resolved once and retained for elaboration/publication.
The Lean type-checking reference compares P0221 and P0222 as well.


## Accepted name-binding integration

Type uses consume the resolver's namespace-specific declaration identities;
imports do not reconstruct them from aliases. Ordinary methods retain file
visibility by default. Trait implementations inherit the trait's
visibility and its defining file/module/package, independently of the file
containing the implementation. The independent Lean reference checks field,
constructor-pattern and method privacy as P0204.

Noncapturing block-local function signatures are collected before bodies,
keyed by declaration token rather than spelling, and passed to elaboration.
A call of a known scalar value is rejected as P0209 without retrying an
outer function. General closure, function-pointer and logical checking
retains the unsupported boundaries described above.
