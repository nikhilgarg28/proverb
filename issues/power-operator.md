# Power operator

- **Kind:** decision
- **Status:** open
- **Blocks:** RFC 0043; `**` in the parser, type checking and elaboration; bodies for std `pow2`, `shl` and `shr`
- **Rules:** `logic.ops.pow`, `ops.precedence`, `syntax.lex.marks`, `core.check.prim`

## Scope

The logic has no power operator. std's `pow2`, `shl` and `shr` are logic
fns with no body, bound by language items to the kernel prelude's
definitions, which the owner asked to replace with kernel-checked bodies.
[RFC 0043](../design/rfcs/0043-power-operator.md) adds `a ** b` on `Nat`.

## Decision

| # | Question | Options | Recommended |
|---|---|---|---|
| P1 | Does the logic get a power operator? | (a) yes; (b) no, a `pow` logic fn | (a) |
| P2 | How is it spelled? | (a) `**`, `^` stays exclusive or; (b) `^`, exclusive or moves to a method | (a) |
| P3 | Which operand types? | (a) `Nat ** Nat -> Nat` only; (b) also `Int ** Nat -> Int` | (a) |
| P4 | Precedence and grouping | (a) tighter than `*` and looser than prefix operators and `as`, grouping right; (b) the same but tighter than prefix `-` on its left, as Python | (a) |
| P5 | How is `**` read against `a * *b`? | (a) two touching `*` between operands are `**`, as `&&`; before an operand each `*` is a dereference; (b) a `**` token in the lexer, split back in prefix position | (a) |

## Log

### 2026-12-09

The owner decided P1 (a) at 20:52Z ("we should build ^ operator") and P2
(a) at 21:40Z ("Power is ** (keep ^ as xor)"), on `Nat ** Nat -> Nat`.
Raised with RFC 0043, which recommends (a) for P3 to P5.
