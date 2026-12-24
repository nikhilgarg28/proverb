# A struct's field names capture the arguments given to it

- **Kind:** soundness
- **Status:** closed
- **Closed by:** PR #508, 2026-12-24, with the recommendation below
- **Blocks:** sound records whose later fields mention earlier ones
- **Rules:** `core.syntax.decls`, `core.check.construct`

## Question

A field's type may mention an earlier field, and Core writes that mention as
a variable with the field's name. The type's arguments are put in for its
parameters without renaming, so an argument that mentions a name spelled like
an earlier field is then taken for the field. This is accepted, though
nothing relates `a` to 5:

```
pub struct R<n: Nat> { a: Nat, p: @(a === n), v: u32 }

fn wr<a: Nat>(r: &mut R<a>) { r = R { a: 5, p: _, v: 1u32 }; }
```

With the parameter of `wr` renamed `c`, the proof is not found (P0312), as it
should be. The Lean Core model has the same rule as the compiler
(`StructDecl.fieldsAt`), so the differential tests agree with each other.

RFC 0077 closes the same hole for function signatures by renaming the
binders. I recommend that a field's mention of an earlier field be a name
that no local can have, in Lean first, since a field's own name is part of
the type and cannot be renamed.

## Log

### 2026-12-23, thread "Build using blocks and Lend end to end"

Found while fixing the capture in signatures. It is also on `main` before
that change.

### 2026-12-24, thread "Build using blocks and Lend end to end"

Fixed in Lean and Rust by PR #508. Outside its struct or tuple, a field's
type calls an earlier field by a reserved name, put in together with the
type's arguments. Core refuses a program that binds such a name. The program
above is now rejected (P0312). The Lean kernel cases `fieldNameCases` cover
struct fields and tuple components, accepted and rejected.
