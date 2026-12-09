# RFC 0043: The power operator `**`

- **Status:** draft
- **Issue:** issues/power-operator.md
- **Supersedes:** none

## Summary

The logic gains a power operator: `a ** b` on `Nat`, total, with
`a ** 0 = 1`. It binds tighter than `*` and groups to the right. It is an
operator of the logic only. Two touching `*` between operands read as
`**`, as two touching `&` read as `&&`; before an operand each `*` stays
a dereference, so `**r` and `a * *b` keep their meaning and `a**b` gains
one.

The core's proof kernel gets `Nat.pow` as a primitive, and the shift
obligations of `core.check.prim` are stated with it instead of the
prelude's `pow2`. std's `pow2`, `shl` and `shr` become ordinary logic
fns with bodies (`2 ** n`, `a * 2 ** n`, `a / 2 ** n`) and stop being
language items.

The owner decided on 2026-12-09 that the logic has a power operator
(20:52Z) and that it is spelled `**`, with `^` staying exclusive or
(21:40Z, P1 and P2 on [power-operator](../../issues/power-operator.md)).
P3 to P5 are recommendations.

Accepting this RFC authorizes the proposed chapter 43, the revision of
`ops.precedence`, `syntax.lex.marks` and the shift paragraph of
`core.check.prim` given there, and the
ten package examples in `litmus-packages/logic-power/`. Nothing has run
yet: the parser reads `a**b` as `a * (*b)` today. `Nat.pow` is already in
both proof kernels on the build branch, where `cargo xtask diff-proof`
finds no disagreement between them.

## Motivation

Contracts about integer widths need powers of two:

```
fn wrapping_add(self, b: u32) -> (r: u32)
    gives(@(r === (self + b) % pow2(32)))
```

Today `pow2` is a std logic fn with no body, bound by a language item to
a definition in the kernel's prelude, and so are `shl` and `shr`. The
owner asked that library fns have kernel-checked bodies, not bindings to
the prelude. A body for `pow2` needs either recursion on `Nat` (slow to
unfold for `pow2(64)`, and a structural recursion the proof search would
have to see through) or a power operator the kernel computes. The
operator is also what users reach for: `x < 2 ** 32` says what it means.

## Design

The rules are in
[spec/43-proposed-power.md](../../spec/43-proposed-power.md).

```
logic fn pow2(n: Nat) -> Nat { 2 ** n }
logic fn shl(a: Nat, n: Nat) -> Nat { a * 2 ** n }

fn check() {
    prove!(2 ** 10 === 1024);
    prove!(2 ** 3 ** 2 === 512);   // 2 ** (3 ** 2)
    prove!(2 * 3 ** 2 === 18);     // 2 * (3 ** 2)
}
```

**Meaning.** `a ** b` is the power of two naturals. `a ** 0` is `1`, also
for `a = 0`, and `a ** (n + 1)` is `a ** n * a`. These are Lean's
`Nat.pow` equations; the kernel unfolds by them when the exponent is a
successor and computes when both operands are numerals.

**Types.** Both operands are `Nat`, as is the result. Not `Int`: a
negative base is not needed by any contract we have, and `Int ** Nat`
can be added later without changing `Nat ** Nat`. Where logical code
reads a runtime integer at its model for `+` and `*`, it does for `**`
too; this RFC adds no new reading.

**Runtime code.** `**` is an operator of the logic (P0213, as `===`).
Runtime integers keep their methods; a runtime power, with its overflow
behaviour, is a separate proposal if wanted.

**Precedence.** `**` binds tighter than `*`, `/` and `%`, and looser than
prefix operators and `as`. It groups to the right, as in mathematics
and Python: `2 ** 3 ** 2` is `2 ** 9`. Because
prefix `-` binds tighter, `-2 ** 2` is `(-2) ** 2`, an `Int` base, and
so an error rather than a silent `-4` or `4`.

**Lexing.** The lexer already reads `*` as one token (and `*=` as one).
The parser joins two touching `*` into `**` where a binary operator can
stand, the way it joins `&` `&` into `&&` and `<` `<` into `<<`
(`syntax.lex.marks`). Where an operand is expected each `*` is a
dereference. So:

| Source | Today | With this RFC |
|---|---|---|
| `**r` | deref of deref | the same |
| `a * *b` | `a` times `*b` | the same |
| `a**b` | `a` times `*b` | `a` to the power `b` |
| `a ** *b` | an error | `a` to the power `*b` |
| `a **= b` | an error | an error (no `**=`) |

The only program whose meaning changes is one that writes a product with
a dereference and no space, `a**b`. In runtime code that becomes an
error (P0213, with a help that suggests `a * *b`), never a different
value. In logical code `*b` on a reference is rare and its product
becomes a power; the formatter writes `a * *b`, and no program in the
repository writes `a**b`.

**Kernel and std.** `Nat.pow` joins the kernel's `Nat` primitives. The
shift obligations of `core.check.prim` are stated with `Nat.pow 2 n`,
and the prelude's `pow2` definition is removed once std no longer binds
to it. std's `pow2`, `shl` and `shr` get the bodies above; their
`Lang` marks and the `pow2`, `shl` and `shr` rows of the language item
table go. `shl` and `shr` stay in the prelude as the kernel's own
definitions of `Int.shl` and `Int.shr`, which no library fn binds to.

## Rules

| Rule | Examples |
|---|---|
| `logic.ops.pow` | `litmus-packages/logic-power/computes.accept.json`, `litmus-packages/logic-power/logic-fn-body.accept.json`, `litmus-packages/logic-power/on-int.reject.json`, `litmus-packages/logic-power/runtime.reject.json` |
| `ops.precedence` | `litmus-packages/logic-power/groups-right.accept.json`, `litmus-packages/logic-power/groups-right-not-left.reject.json`, `litmus-packages/logic-power/negated-base.reject.json` |
| `syntax.lex.marks` | `litmus-packages/logic-power/spaced-stars-multiply.accept.json`, `litmus-packages/logic-power/prefix-stars-dereference.accept.json`, `litmus-packages/logic-power/touching-stars-are-power.reject.json` |

The revision of `core.check.prim` changes how the core spells `2^n` in a
shift's obligation, not which programs it accepts, so it adds no source
example. Its examples are the chapter 13 corpus programs of
`lean/Proverb/CoreSpec/KernelLitmus.lean` named "a proved shift owing
a * 2^n < 2^8" (accepted) and "a proved signed shift owing the range of
i16" (rejected), whose exported forms in `litmus-chapter13/` already use
`Nat.pow` on the build branch.

## Interactions

| Area | Effect |
|---|---|
| Types and interfaces | A new logical operator on `Nat` (P0206 on other types) |
| Contracts, logic and proofs | Contracts can write `2 ** n`; the kernel computes it; search's `compute` step proves closed power facts |
| Ownership and permissions | None |
| Erasure and runtime behavior | None: logic only, erased |
| Modules, compilation and caching | None |
| C interoperability | None |
| Diagnostics | P0213 covers `**`, and its help for `a**b` suggests `a * *b`; P0206 says `**` is defined on `Nat`. The P0213 page gains `**` in the build PR, when its example can run |
| Trust model and Lean model | `Nat.pow` is a kernel primitive in the Rust kernel and in the Lean kernel, which is Lean's own; the differential proof test covers it |

## Alternatives

- **`^` for power.** Rejected by the owner: `^` is exclusive or in
  runtime and logical code, and std uses it in logic.
- **`pow(a, b)` as a logic fn, no operator.** No syntax change, but a
  library fn needs a body, and a recursive body unfolds one step at a
  time; a kernel primitive behind a fn name is the prelude binding the
  owner asked to remove.
- **A `**` token in the lexer.** The same meaning, but `**r` would need
  splitting back into two dereferences; joining at the parser is how
  `&&` already works.
- **Left grouping, or no grouping.** Left grouping is a surprise to
  anyone who knows the notation; making `a ** b ** c` an error costs
  little but disagrees with mathematics for no gain.

## Prior art

Python, Fortran, Ruby and JavaScript spell power `**` and group it to the
right. Python binds it tighter than a unary minus on its left
(`-2 ** 2 == -4`); JavaScript makes `-2 ** 2` a syntax error. We bind the
prefix tighter and let the types reject an `Int` base. Rust has no power
operator; Lean writes `^` (`HPow`), which we cannot. Dafny has none.

## Unresolved questions

P3 to P5 on [power-operator](../../issues/power-operator.md) are
recommendations awaiting the owner. None blocks building the decided
part (Nat ** Nat, spelled `**`).

Build order, each a vertical slice: parser joins `**` (Lean grammar
model first); typer types `LogicOp::Pow` on `Nat` with P0206 and P0213;
elaboration lowers it to `Nat.pow`; std switches `pow2`, `shl` and `shr`
to bodies and drops their marks; the prelude's `pow2` is removed and the
chapter 13 corpus re-exported. Verification: these package examples as
pipeline tests, `cargo xtask diff-proof`, `lean-compare`, and the
chapter 13 corpus.
