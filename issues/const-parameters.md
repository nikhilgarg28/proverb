# Const parameters and constant evaluation

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0058; every declaration with a const parameter past type checking; constants that call functions
- **Rules:** `const.expr`, `const.eval`, `const.eval.code`, `const.eval.supplied`, `const.eval.bounds`, `const.eval.value`, `const.eval.order`, `const.eval.spec`, `const.use`, `const.assoc`, `const.assoc.target`, `const.compile`, `core.syntax.const.item`, `core.check.const.item`, `ops.float.exact`, `types.param.const`, `types.param.const.value`, `types.arg.const`, `types.arg.const.same`, `types.arg.const.infer`, `types.array`, `types.array.count`, `types.layout.fits`, `gen.const.once`, `gen.impl.const`, `gen.impl.coherence`, `gen.compile`, `gen.compile.const`, `mod.signature`, `mod.check`, `mod.declaration.complete`, `core.syntax.const`, `core.check.const`

## Scope

Const parameters had one sentence in the specification, and constants
could not call a function. The owner asked on 2026-12-11 for one RFC that
covers const parameters and functions callable in a constant, and that
brings both in line with the evaluator built for macros.
[RFC 0058](../design/rfcs/0058-const-parameters.md) proposes it.

## Decision

| # | Question | Options | Recommended | State |
|---|---|---|---|---|
| C1 | Which functions may a constant expression call? | (a) any function that needs no permission but `Abort`, with no marker; (b) only functions marked `const fn` | (a) | Decided (a), 2026-12-11 |
| C2 | May a type contain arithmetic on a const parameter? | (a) no: a const argument is a value or one parameter alone, and a relation is a proposition in `needs`; (b) yes, equal when provably equal; (c) yes, equal when written alike | (a) | Decided (a), 2026-12-11 |
| C3 | What may a proof know of a constant that a function computed? | (a) its value only, as if the literal were written; (b) its value and what the function's `gives` says, which trusts the evaluator | (a): no new trust, and a `trusted` lemma remains for a user who wants (b) in one place | Decided (a), 2026-12-11 |
| C4 | What types may a const parameter have? | (a) any type that is `Literal` and `Structural` and mentions no generic parameter; (b) integers, `bool` and `char` only | (a): RFC 0052 defined the two classes for this, and a list would be a special case | Decided (a), 2026-12-11 |
| C5 | When is a function the compiler cannot run found? | (a) before evaluation, over all the code the constant expression reaches; (b) when an evaluation arrives at it | (a): the verdict does not depend on inputs and arrives before the run is paid for. Its cost is `untaken-branch.reject`. A run can still stop on a false `trusted` fact, which is its own error | Decided (a), 2026-12-11 |
| C6 | How is a declaration with a const parameter compiled as a shared body? | (a) the value is passed as an argument, and no code is selected by it at compile time; (b) such declarations are always specialized | (a): one meaning under both strategies, as `gen.compile` requires | Decided (a), 2026-12-11 |
| C7 | Where is a type too large for the target rejected, when its size depends on a parameter? | (a) when the program is compiled, at the use that gives the values, through the declarations those values reach, under both strategies (`types.layout.fits`); (b) under sharing, when the shared body computes the layout, by ending the process; (c) where a body forms the type, as a proof obligation met from the types in the header or from `needs`, so that uses stay signature-only | (a): a development build must not accept what a release build rejects, and (c) applied to type parameters asks for a size fact in every generic body that holds a `(T, T)`. The cost of (a): a use's verdict depends on a record of the types that bodies it reaches form, in other packages too, so `mod.check` and `gen.compile` get an exception and RFC 0056 a new kind of dependency. The same gap exists today for type parameters | Decided (a), 2026-12-11 |
| C8 | What bounds does one evaluation have? | (a) those of macro code, per constant expression: ten million steps, 256 MiB, 512 nested calls, with bytes counted as the locals of the calls in progress; (b) other numbers, or a build option | (a) | Decided (a), 2026-12-11. The owner fixed the definition of a step on 2026-12-10. The definition of bytes is the macros thread's; its dependence on the compiler's layout of values was shown to the owner with this decision |
| C9 | If macros adopt staging, is a `comptime` parameter the same kind of binder as a const parameter? | (a) yes, with one stated difference: a function with a `comptime` parameter is always expanded and may select code by it; (b) two unrelated features | (a) | Waits for the owner's choice on macros; blocks nothing in RFC 0058 |
| C10 | Does the compiler evaluate float arithmetic? | (a) no, a float constant stays a literal; (b) yes: IEEE 754, round to nearest | (a) was recommended, until `floating-point-runtime-semantics` is decided | Decided (b) in its narrow form, 2026-12-11: `+`, `-`, `*`, `/`, negation and comparisons, exactly IEEE 754; a NaN result is a compile error; no other float operation |
| C11 | Are associated constants of traits part of this RFC? | (a) no; (b) yes, with `T::NAME` as a third form of const argument | (a) | Decided (a), 2026-12-11 |
| C12 | Do const arguments take part in finding an implementation? | (a) yes: `Tag<1>` and `Tag<2>` may have different implementations; (b) no, as RFC 0044 says: the head of an implementation gives a const position only a parameter | (a) was recommended, for `impl From<[u8; 4]> for Ipv4` | Decided (b), 2026-12-11 |
| C13 | May a constant written in a spec (RFC 0051) run a function whose body is in the implementation? | (a) no: it reaches no body written inside an implementation; (b) yes: the value of a spec's constant may depend on the implementation | (a): RFC 0051 says a module's signature is its spec, and has the same rule for `unfold!` in a spec | Decided (a), 2026-12-11 |

## Log

### 2026-12-11, RFC 0058

The owner asked for const parameters, functions callable in a constant
and uniformity with the macro evaluator in one RFC. The frame was agreed
with the macros thread through the coordinator: RFC 0058 states the rules
for code the compiler runs, and `macro.fn.code` will refer to them. The
macros thread recommended C5 (a).

The owner decided C1 (a): no `const fn`; a constant may call any function
that needs only `Abort`. The owner was told afterwards that a signature
which mentions a computed constant then waits for the bodies the constant
runs.

The owner decided C2 (a): a const argument is a value or one parameter
alone; a relation between const parameters is a proposition in `needs`.

The RFC was written as a draft on the recommended option of every other
row.

The owner decided C3 (a): a proof knows the value of a computed constant
and nothing else; the evaluator is not trusted.

The owner decided C4 (a): a const parameter may have any type that is
`Literal` and `Structural` and mentions no generic parameter.

### 2026-12-11, independent review

A fresh session reviewed the draft and found it not ready to propose:
three high findings and nine medium. The draft was revised for each.

- A shared body's layout arithmetic could wrap for a large const
  argument, and no rule bounded a type's size. `types.layout.fits` was
  added and C7 restated with a third option.
- "The evaluator is not trusted" was incomplete. `const.eval.value` now
  says the core checks the evaluated value as a constant term, and
  `const.eval` gives an evaluation that stops on a false `trusted` fact
  its own error. C5's reason was corrected to match.
- `mod.signature`, `mod.check`, `mod.declaration.complete` and
  `gen.impl.coherence` contradicted the draft and were not listed as
  revised. They are now, with text. RFC 0056 needs two more kinds of
  recorded dependency.
- `const.eval.order` now defines what a constant expression needs.
- Conflicts with RFC 0052 were removed: the type a position requires is
  unchanged, a `static` is named only to form a handle, `str` and slices
  are not const parameter types, and `types.static.form` is not widened.
  The draft's claim that `static SLOT: Slot<u32> = Slot::new(0)` becomes
  accepted was wrong and was removed.
- Const arguments choosing implementations contradicts a sentence of RFC
  0044. It is now decision C12.
- `const.eval.supplied` was split out of `const.eval.code` and lists
  `size_of`, `align_of` and `Static<T>::get`.
- A constant expression may not depend on a generic parameter through
  the code it reaches (`Self`).
- Cases that tested two things, or the wrong rule, were rewritten, and
  missing boundaries added. There were 81 after this revision.

Not resolved by the revision, and carried in the RFC: the bound on bytes
depends on the compiler's layout of erased code (C8); whether the
kernel's `size_of` of an array is the product the layout arithmetic
computes is to be checked when the core is built; a generic function that
a constant reaches is compiled twice in a development build.

### 2026-12-11, second review

A second fresh session reviewed the revision alone and found it not
ready to propose: three high findings and six medium. The draft was
revised again.

- A `static mut` may have a type that is not `Literal`, and the core
  cannot check an evaluated value of such a type, since a proof in it
  is erased. Every evaluated position now has a `Literal` type; such a
  `static mut` takes a literal form.
- `const.eval.order` did not count the value of a named constant, so
  `const A: usize = B; const B: usize = A;` had no cycle by its words.
  It now lists what is needed, item by item, including the heads of
  implementations a call might resolve to.
- `types.layout.fits` made a use's verdict depend on bodies without
  saying so. It now says what the check covers, `mod.check` and
  `gen.compile` are revised, and RFC 0056 gains a third kind of
  dependency. C7 states the cost.
- A head that writes one const parameter twice matched any two values.
  Matching now needs one value per parameter.
- The draft changed RFC 0044's measure by counting a const argument as
  one. It now counts nothing, as RFC 0044 says.
- `types.static.form` would have evaluated any call written where a
  handle is expected. Its "constant expression" keeps the forms it had;
  a const argument is added to its positions.
- A spec's constant could take its value from an implementation body,
  against RFC 0051. `const.eval.spec` forbids it; decision C13.
- An array of elements with no scalar cost no steps. Each element now
  counts one.
- `const.eval.code` excluded a `trusted` function that has a body. It
  now excludes only functions with no body.
- Cases were corrected and added. There are 98, two of which wait for
  the parser of RFC 0051.

Two reviews were run, each of one revision. The text after the second
set of fixes has not been reviewed by a fresh session.

### 2026-12-11, C6

The owner decided C6 (a): a declaration with a const parameter compiles
as a shared body that takes the value as an argument, and the value
selects no code inside the declaration.

The macros thread made two of the changes the RFC asked of it: the
evaluator and its Lean model count a step for each element of a repeated
array, and `macro.use.const` states its limits over the code an argument
reaches.

### 2026-12-11, C7

The owner decided C7 (a): a type too large for the target is rejected
when the program is compiled, at the use that gives the values, under
both strategies. The owner was shown the cost with an example: the
verdict on a call can depend on a type formed in the body of the
function called, in another package.

### 2026-12-11, C12

The owner decided C12 (b), against the recommendation: a const value
does not choose an implementation, and RFC 0044 is unchanged.
`gen.impl.const` was rewritten: in the head of an `impl` block every
const argument is a parameter of the block, written once.
`gen.impl.coherence` now ignores const arguments, the item about
implementation heads left `const.eval.order`, and `gen.compile.const`
says without exception that a const value selects no code. Cases that
chose an implementation by value were removed or turned into
rejections. There are 97.

One reading is this RFC's and not yet the owner's: the rule is applied
to `impl` blocks without a trait as well, so that two inherent blocks
for `Tag<1>` and `Tag<2>` cannot select a method by value. To confirm.

### 2026-12-11, C13

The owner decided C13 (a): a constant expression written in a spec
reaches no body written inside an implementation.

### 2026-12-11, C5

The owner decided C5 (a): a function the compiler cannot run is found
before evaluation, over all the code a constant expression reaches.

### 2026-12-11, C8

The owner decided C8 (a): one evaluation has the bounds of macro code,
ten million steps, 256 MiB and 512 nested calls, fixed, with no option
to raise them. The owner was told that the count of bytes depends on the
compiler's layout of values and can differ between compiler versions
near the limit.

### 2026-12-11, C10

The owner asked why (a) was recommended and what Rust and Zig do, and
then decided "B, narrow": the compiler evaluates `+`, `-`, `*`, `/`,
negation and comparisons on floats, exactly as IEEE 754 defines them; an
evaluation in which one of them gives a NaN is a compile error; square
root, the trigonometric functions and every other float operation are
not evaluated. The owner was told that this commits the running program
to exact IEEE 754 arithmetic for these operations, with no fused
multiply-add and no wider precision. `ops.float.exact` states it. Which
NaN an operation gives at run time stays open in
`floating-point-runtime-semantics`. There are 102 cases.

### 2026-12-11, C11

The owner decided C11 (a): associated constants of traits are left to a
later RFC.

### 2026-12-12, RFC 0060 F12

The owner decided RFC 0060's F12 (b): a constant may evaluate every float
primitive of the core that RFC 0060 lists (`%`, `sqrt`, `mul_add`,
rounding to integral, the conversions, in addition to C10's set), each
exact; a NaN result stays a compile error; nothing comes from a C
library. `const.eval.supplied` was widened to match. There are 104
cases.

### 2026-12-12, RFC 0060 review

Two corrections passed on from RFC 0060's review. The NaN error of
`const.eval.supplied` no longer covers negation and `from_bits`, which
give known bits (the case `float-nan-from-bits.accept` and std's `NAN`
needed that). `ops.float.exact` no longer says floats are opaque in the
logic, which RFC 0060's exact model (its F1) made false; it defers to
`types.float.model`. The evaluator computes floats on bits, never with
the host's arithmetic.

### 2026-12-12, constants end to end

The owner asked (in the resolution and type checking thread, through the
coordinator) for `const` items and constants such as `usize::MAX` to be
built as part of this RFC, as a vertical slice. Added: `const.assoc`
(constants in an inherent `impl` block with no generic parameters),
`const.assoc.target` (`std`'s bounds of `usize` and `isize` follow the
target; `std` writes them as 64-bit literals today), `const.compile`, and
the core's constant declaration (`core.syntax.const.item`,
`core.check.const.item`). The build order gains a first step, constants
with today's initializer forms, which does not wait for the evaluator.
There are 112 cases.

Choices made here and not yet the owner's: constants only in an `impl`
block with no generic parameters, and none in traits (C11 already
decided the second).

