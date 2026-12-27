# Validate integer widths at Core admission

- **Kind:** soundness
- **Status:** closed
- **Closed by:** validating written types and checking constant annotations before their values in both Core checkers
- **Rules:** `core.syntax.types`, `core.check.literal`, `types.primitive`

## Reproducer

Submit a complete Core program with pointer width 64, no other declarations,
and a parameterless `main` returning the unsigned integer constant 0.
Give the return type and literal exactly the same `int(width, false, size)`
annotation. Compare the following cases.

| Width | Size | Value | Expected | Lean Program.check | Rust proverb check --core |
|---|---|---|---|---|---|
| 8 | false | 0 | accept | accept | accept |
| 8 | false | 256 | reject | core.check.literal | core.check.literal |
| 7 | false | 0 | reject | accept | rejected later by runtime IR validation |
| 32 | true | 0 | reject | accept | accept |
| 64 | true | 0 | accept | accept | accept |

## Impact

The [integer literal decision](core-literal-width.md#decision) requires Core
to validate the declared type independently of the value. Direct Core
input can misstate the width of a target-sized integer. A
successful Core check alone does not establish the integer type invariant
that subsequent stages expect. These examples do not establish that
source elaboration emits such a program or that compiled code misbehaves.

The Lean `ConstOk` judgment and `constTy` both check range relative to
the supplied width. Agreement on that check cannot establish admissibility
of the width. The annotation also needs validation against the target.
Cover direct Core input in both implementations, including equal but
malformed annotations on the result and the literal. Exercise both target
widths and signednesses. Keep a control with a valid type but invalid value.

## Log

### 2026-12-27, rule derivation spike

Reproduced on the 64-bit target at `6537054ed` using
`Proverb.CoreSpec.Kernel.Program.check` and `proverb check --core`.

### 2026-12-27, Core admission

The declaration and body type walk now checks integer widths, including
nested types. Operands and static constants also validate their annotations
against the effective pointer width before computing the representable
range. Direct tests exercise matching malformed annotations, operand-only
errors, nested declarations and valid controls for both signednesses on
32-bit and 64-bit targets. The original table records the behavior before
the fix.
