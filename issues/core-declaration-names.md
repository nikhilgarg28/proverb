# What may each part of a core declaration name?

- **Kind:** decision
- **Status:** open
- **Blocks:** acceptance of RFC 0254
- **Rules:** `core.syntax.functions`, `core.syntax.decls`

Chapter 13 says which names the types in `gives` may use, and says nothing
about the other parts of a signature or about other declarations. Both core
checkers accepted names that nothing declares, and such a program could prove
`false`.

## Options

1. Each part names only what its declaration introduces before it
   ([RFC 0254](../design/rfcs/0254-core-declaration-names.md)). Recommended.
2. Leave the text as it is. The checkers would then refuse programs by a rule
   that the specification doesn't state.

## Log

- 2027-01-01: found in the review of pull request 1326 for signatures, and in
  the review of pull request 1349 for structs, enums and implementations.
