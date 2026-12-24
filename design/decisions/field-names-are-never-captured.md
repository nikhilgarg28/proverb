# Agent, on Nikhil's deferral: a struct's argument is never taken for one of its fields; outside its struct, a field's type calls an earlier field by a name no local can have

- **Aliases:** —
- **Date (UTC):** 2026-12-23
- **Rules or area:** `core.syntax.decls`, `core.check.construct`
- **Source:** thread "Build using blocks and Lend end to end"; Nikhil asked for the fix on 2026-12-23 07:34Z. The options were: a reserved name for the earlier field, put in together with the arguments (chosen); renaming the field, as signatures do with their binders, which cannot work because a field's own name is part of the type; bound variables without names in struct declarations, a larger change to Core's syntax.
- **Serves:** soundness of records whose later fields mention earlier ones
- **Recorded in:** issues/struct-field-names-capture-arguments.md
- **Audit:** the Lean kernel cases `fieldNameCases`
