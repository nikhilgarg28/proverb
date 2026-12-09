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
| P1 | Does the logic get a power operator? | (a) yes; (b) no, a `pow` logic fn | (a), decided |
| P2 | How is it spelled? | (a) `**`, `^` stays exclusive or; (b) `^`, exclusive or moves to a method | (a), decided |
| P3 | Which operand types? | (a) `Nat ** Nat -> Nat` only; (b) also `Int ** Nat -> Int` | (a) |
| P4 | Precedence and grouping | (a) tighter than `*` and looser than prefix operators and `as`, grouping right; (b) the same but tighter than prefix `-` on its left, as Python | (a) |
| P5 | How is `**` read against `a * *b`? | (a) two touching `*` between operands are `**`, as `&&`; before an operand each `*` is a dereference; (b) a `**` token in the lexer, split back in prefix position | (a) |

## Log

### 2026-12-09

The owner decided P1 (a) at 20:52Z ("we should build ^ operator") and P2
(a) at 21:40Z ("Power is ** (keep ^ as xor)"), on `Nat ** Nat -> Nat`.
Raised with RFC 0043, which recommends (a) for P3 to P5.

### 2026-12-09, review

A fresh review found: the lexing table's "today" column was wrong for
`a ** *b`, and `a ** b`, `a***b` change meaning too (table and prose
fixed); `Nat - Nat` is an `Int`, so `2 ** (n - 1)` and signed bases are
refused (stated, with spellings and examples); a negated literal could be
fixed to `Nat` by the operand (now stated not to be, with an example);
the kernel half of the shift revision was built ahead of acceptance
(held back on the build branch); P0206's text is "not defined for", and
a right operand is P0200 (examples fixed); the precedence example used
`==`; the `&&x` sentence was a new claim (dropped); "where an operator
can stand" is now "directly after a complete operand"; the parser needs
new binding powers and P0213's page needs the rule (build notes). The
RFC is now proposed.
