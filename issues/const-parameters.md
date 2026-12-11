# Const parameters and constant evaluation

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0058; every declaration with a const parameter past type checking; constants that call functions
- **Rules:** `const.expr`, `const.eval`, `const.eval.code`, `const.eval.bounds`, `const.eval.value`, `const.eval.order`, `types.param.const`, `types.param.const.value`, `types.arg.const`, `types.arg.const.same`, `types.arg.const.infer`, `types.array`, `types.array.count`, `gen.const.once`, `gen.impl.const`, `gen.compile.const`, `core.syntax.const`, `core.check.const`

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
| C5 | When is a function the compiler cannot run found? | (a) before evaluation, over all the code the constant expression reaches; (b) when an evaluation arrives at it | (a): the verdict does not depend on inputs, and a stuck run is then a compiler defect. Its cost is `untaken-branch.reject` | Open |
| C6 | How is a declaration with a const parameter compiled as a shared body? | (a) the value is passed as an argument, and no code is selected by it at compile time; (b) such declarations are always specialized | (a): one meaning under both strategies, as `gen.compile` requires | Open |
| C7 | Where is an instance whose layout is too large for the target rejected? | (a) when the program is compiled, at the concrete use that leads to it, under both strategies; (b) under sharing, when the shared body computes the layout, by ending the process | (a): a development build must not accept what a release build rejects. The same question exists today for type parameters | Open |
| C8 | What bounds does one evaluation have? | (a) those of macro code, per constant expression: ten million steps, 256 MiB, 512 nested calls, with bytes counted as the locals of the calls in progress; (b) other numbers, or a build option | (a) | Open. The owner fixed the definition of a step on 2026-12-10; the definition of bytes is the macros thread's and is not yet confirmed |
| C9 | If macros adopt staging, is a `comptime` parameter the same kind of binder as a const parameter? | (a) yes, with one stated difference: a function with a `comptime` parameter is always expanded and may select code by it; (b) two unrelated features | (a) | Waits for the owner's choice on macros; blocks nothing in RFC 0058 |
| C10 | Does the compiler evaluate float arithmetic? | (a) no, a float constant stays a literal; (b) yes | (a), until `floating-point-runtime-semantics` is decided | Open |
| C11 | Are associated constants of traits part of this RFC? | (a) no; (b) yes, with `T::NAME` as a third form of const argument | (a) | Open |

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
