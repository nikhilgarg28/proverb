# Fewer written types on templates

- **Kind:** design
- **Status:** later
- **Rules:** `macro.template`

## Scope

Today the parser reads a template's kind (expression, statements, type,
items) from a type written next to it: the macro's result type or a
typed `let` (`macro.template`). A template anywhere else is rejected, so
an author often names a template only to give it a type:

```proverb
macro fn nth(a: Expr<[u32; 4]>, i: u32) -> Result<Expr<u32>, Error> {
    let code: Expr<u32> = `$a[$(i)]`;
    Ok(code)
}
```

The owner wants this typing load reduced, possibly by inferring the kind
in a later stage. The design must answer:

- Where the kind is decided. The pipeline parses, then resolves names,
  then type checks, and the kind decides both how a template parses and
  which namespace its names are looked up in. Inferring it from types
  means keeping the template as tokens until type checking and parsing
  and resolving it there: a second parser and resolver inside the type
  checker, each with its Lean model.
- What it costs in compile time, measured, against the rule of B1.
- How errors in a template are reported when it is parsed late.
- Cheaper steps short of full inference, such as "an expression unless a
  written type says otherwise", and what each leaves written.

## Log

### 2026-12-11, thread "Redesign and build macros"
Offered "an expression unless a written type says otherwise" and full
inference in the type checker. The owner kept the rule of B1 for now and
asked for this issue, to come back to inference in a later stage.
